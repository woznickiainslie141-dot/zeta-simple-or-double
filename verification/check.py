"""Rebuild the finite certificate. Standard library only, Python 3.10+.

All signs, dimensions, entries, congruences, pivots and scores use exact
arithmetic. Analytic estimates and any Lean replay are separate checks.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json

import boxes
import gram
import mixed
import probes
import ordinary


def layout(d):
    idx = [0,1,3,4,5,7,8,9,10,11]
    sizes = {0:0,1:5,3:5,4:5,5:5, **{7+i:1+i for i in range(10)}}
    words = [[i,j] for i in sizes for j in sizes if j <= i and sizes[i]+sizes[j] <= 10]
    full = [[a+1,i,0] for i in sizes for a in range(10-sizes[i])]
    prefixes = full + [[s,i,1] for i in idx for s in range(5,11)]
    assert d['idx'] == idx and len(words) == 70 and words == d['word']
    assert prefixes == d['prefix'] and len(full) == 75 and len(prefixes) == 135
    assert len(set(map(tuple,d['detectors']))) == 22
    assert list(map(tuple,d['detectors'])) == gram.ROWS
    assert Q(d['claim']) == Q(979,1000)


def read(d, name, n, m=None):
    T = d[name]
    rows = T['rows']
    assert type(T['den']) == int and T['den'] > 0
    assert len(rows) == n and all(type(v) == int for r in rows for v in r)
    if m is not None:
        assert all(len(r) == m for r in rows)
        return rows
    assert all(len(r) == n-i for i,r in enumerate(rows))
    return [[rows[min(i,j)][abs(i-j)] for j in range(n)] for i in range(n)]


def positive_definite(a):
    """Fraction-free symmetric elimination. The successive pivots are
    the leading principal determinants, so Sylvester's criterion applies.
    """
    n = len(a)
    b = [row[:] for row in a]
    last = 1
    for k in range(n):
        pivot = b[k][k]
        if pivot <= 0:
            raise ValueError(('nonpositive leading principal determinant',k+1))
        for i in range(k+1,n):
            for j in range(i,n):
                x, r = divmod(pivot*b[i][j]-b[k][i]*b[k][j], last)
                assert not r
                b[i][j] = x
        last = pivot


def mul(A,B):
    assert len(A[0]) == len(B)
    cols = list(zip(*B))
    return [[sum(a*b for a,b in zip(row,col)) for col in cols] for row in A]


def pair(A,B):
    assert len(A) == len(B) and all(len(r) == len(s) for r,s in zip(A,B))
    return sum(a*b for r,s in zip(A,B) for a,b in zip(r,s))


def solve(H,B):
    """Return U and v with H U = v B for integer H,B. Verify by multiplication."""
    n, m = len(H), len(B[0])
    A = [h+b for h,b in zip(H,B)]
    last = 1
    for k in range(n):
        pivot = A[k][k]
        assert pivot > 0
        for i in range(n):
            if i == k:
                continue
            for j in range(k+1,n+m):
                x,r = divmod(pivot*A[i][j]-A[i][k]*A[k][j], last)
                assert not r
                A[i][j] = x
        last = pivot
    U = [row[n:] for row in A]
    assert mul(H,U) == [[last*x for x in row] for row in B]
    return U,last


def windows(d, A):
    """Check the auxiliary prefix representation and scalar absorption.
    Only Lfull, Lp and Lm enter the box calculation.
    """
    lam = Q(d['lam'])
    assert lam > 0
    L = A['L']
    for i in range(75):
        for j in range(75):
            assert (Q(A['Lfull'][i][j], d['Lfull']['den']) ==
                    Q(L[i][j],d['L']['den']) + (lam/2 if i < 10 and j < 10 else 0))
    full = d['prefix'][:75]
    half = [(a,i,c) for a,i,c in full if a <= 5 and i in d['idx']]
    assert len(half) == 50
    scale = 2*lcm(*(d[t]['den'] for t in ['Lfull','Lp','Lm','U_loc2']))
    U = [[0]*135 for _ in range(135)]

    def change(s,i,c):
        yield d['prefix'].index([s,i,c]), 1
        if s > 1:
            yield d['prefix'].index([s-1,i,c]), -1

    for t, rows, sig in [('Lfull',full,0),('Lp',half,1),('Lm',half,-1)]:
        weights = []
        for s,i,c in rows:
            v = list(change(s,i,c))
            if sig:
                v.extend((n,sig*x) for n,x in change(11-s,i,1))
            weights.append(v)
        fac = scale//(d[t]['den']*(2 if sig else 1))
        for i,v in enumerate(weights):
            for j,w in enumerate(weights):
                a = A[t][i][j]*fac
                for p,x in v:
                    for q,y in w:
                        U[p][q] += x*y*a
    assert U == [[x*(scale//d['U_loc2']['den']) for x in r] for r in read(d,'U_loc2',135)]
    print('Scalar absorption and both reflected prefix transformations verified.')


def scores(d,A):
    X = read(d,'fit',22,70)
    B = read(d,'B',22,70)
    H = A['H']
    Z = A['Z']
    hd,bd,xd,zd = [d[t]['den'] for t in ('H','B','fit','Z')]
    C = Q(pair(read(d,'Omega',70),read(d,'O',70)),d['Omega']['den']*d['O']['den'])
    # Compute <X Z, 2B-H X>, using integer numerators throughout.
    XZ = mul(X,Z)
    G = (Q(2*pair(XZ,B), xd*zd*bd)
         - Q(pair(XZ,mul(H,X)), xd**2*zd*hd))
    fitted = G-C
    assert fitted == Q(d['fitScore'])
    submitted = json.loads(Path(__file__).with_name('score.json').read_bytes())
    assert submitted == {'numerator': str(fitted.numerator), 'denominator': str(fitted.denominator)}
    print('PASS   Exact candidate matches the fitted rational score')
    assert fitted > Q(d['claim']) + Q(7,10**6)
    U,v = solve(H,B)
    # The inverse expression is a diagnostic, independent of the fitted bound.
    optimal = Q(pair(mul(U,Z),B)*hd, v*bd**2*zd)-C
    assert optimal == Q(d['score']) and optimal >= fitted
    for k, value in [('Rounded fit',fitted),('Exact inverse',optimal)]:
        print(f'{k} >= {int(value)}.{int(value*10**15)%10**15:015d}')
    print('PASS   Finite score > 979/1000 + 7/1000000')
    return fitted,optimal


def main():
    if not __debug__:
        raise RuntimeError('Run without the -O option.')
    d = json.loads((Path(__file__).resolve().parents[1]/'Finite979.json').read_bytes())
    layout(d)
    ordinary.verify(d)
    mixed.verify(d)
    probes.verify(d)
    gram.verify(d)
    sizes = dict(H=22,Z=70,Zbad=70,R0=55,R2=55,I0=45,I2=45,L=75,Lfull=75,Lp=50,Lm=50)
    A = {name: read(d,name,n) for name,n in sizes.items()}
    for name,a in A.items():
        positive_definite(a)
        print(f'{name} positive definite ({len(a)} exact pivots).')
    windows(d,A)
    boxes.verify(d)
    scores(d,A)


if __name__ == '__main__':
    main()
