"""Independent exact ordinary word Gram calculation.

Each of the four entries of a 2 by 2 contingency table records the number
of primes common to two letters. We integrate monomials over the resulting
four-interval polytope, allowing point masses for empty groups.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial as fac
from pathlib import Path
import json

from mixed import letter


@cache
def kernel(i):
    d, pieces = letter(abs(i))
    if i >= 0:
        return d, [(Q(h,10), (Q(c), Q(m))) for h,c,m in pieces]
    if d == 0:
        raise ValueError('Cannot lower a constant.')
    # One excess prime y has measure y dy. The transformed kernel
    # is integral_0^(h-u) y (c+m(u+y)) dy.
    ans = []
    for k,c,m in pieces:
        h = Q(k, 10)
        v = (h**2*Q(c,2) + m*h**3/3,
             -c*h-m*h**2/2, Q(c, 2), Q(m, 6))
        ans.append((h, v))
    return d-1, ans


@cache
def monomials(A, B, C, D):
    """Expand A(a+b) B(c+d) C(a+c) D(b+d)."""
    ps = {(0,0,0,0): Q(1)}
    for P, i, j in [(A,0,1), (B,2,3), (C,0,2), (D,1,3)]:
        q = defaultdict(Q)
        for m, x in enumerate(P):
            if not x:
                continue
            for u in range(m+1):
                y = x*comb(m, u)
                for t,c in ps.items():
                    r = list(t)
                    r[i] += u
                    r[j] += m-u
                    q[tuple(r)] += c*y
        ps = q
    return tuple((k,w) for k,w in ps.items() if w)


def beta(a, b):
    return Q(fac(a-1)*fac(b-1),fac(a+b-1))


def cut(h, p, varying):
    """(h-b)^p or h^p. p=0 is the atomic case."""
    return [comb(p,i)*(-1)**i*h**(p-i) for i in range(p+1 if varying else 1)]


@cache
def region(caps, exps):
    # Input p>0 stands for x^(p-1) dx, p=0 for the atom at zero.
    hl, hr, hu, hv = caps
    a,b,c,d = exps
    if c:
        if a and b and d:
            # The only letters that can be met by two nonempty groups
            # all have the same cutoff. On c<=b integrate c, a and d
            # up to b, hl-b and hl-b. Interchange b,c for the other half.
            if len(set(caps)) != 1:
                raise ValueError('Incompatible supports')
            return hl**(a+b+c+d)*beta(b+c, a+d+1)*(Q(1,c)+Q(1,b))/(a*d)
        if not a:
            return region((hr,hl,hu,hv),(c,d,a,b))
        if not b:
            return region((hu,hv,hl,hr),(a,c,b,d))
        return region((hl,hr,hv,hu),(b,a,d,c))
    if not b:
        return (min(hl,hu)**a/(a or 1))*(min(hr,hv)**d/(d or 1))
    # c is absent. At fixed b, integrate a to min(hl-b,hu) and
    # d to min(hv-b,hr); the two changes of formula give all breakpoints.
    top = min(hl,hv)
    nodes = sorted({0, top, *(x for x in (hl-hu,hv-hr) if 0 < x < top)})
    z = Q(0)
    for x,y in zip(nodes,nodes[1:]):
        left = cut(hl,a,True) if x >= hl-hu else cut(hu,a,False)
        right = cut(hv,d,True) if x >= hv-hr else cut(hr,d,False)
        for i,L in enumerate(left):
            for j,R in enumerate(right):
                p = b+i+j
                z += L*R*(y**p-x**p)/p
    return z/((a or 1)*(d or 1))


@cache
def matching(letters, counts):
    den = 1
    for n in counts:
        if n:
            den *= fac(n)*fac(2*n-1)
    ans = Q(0)
    for pieces in product(*(kernel(i)[1] for i in letters)):
        caps, polys = zip(*pieces)
        for multi, coeff in monomials(*polys):
            if any(n == 0 and m for n,m in zip(counts,multi)):
                continue
            exps = tuple(2*n+m for n,m in zip(counts,multi))
            ans += coeff*region(caps, exps)
    return ans/den


@cache
def entry(i,j,k,l):
    a,b,c,d = [kernel(v)[0] for v in (i,j,k,l)]
    if a+b < c+d:
        return entry(k,l,i,j)
    if a+b > c+d+1:
        return Q(0)
    if a+b == c+d+1:
        return -(entry(-i,j,k,l) if a else Q(0))-(entry(i,-j,k,l) if b else Q(0))
    return sum((matching((i,j,k,l), (t,a-t,c-t,b-c+t))
                for t in range(max(0,c-b), min(a,c)+1)), Q(0))


def verify(data):
    words = data['word']
    if len(words) != 70:
        raise ValueError('Expected 70 words')
    for x,left in enumerate(words):
        for y,right in enumerate(words):
            v = entry(*left,*right)
            n = data['O']['rows'][min(x,y)][abs(x-y)]
            if v != Q(n,data['O']['den']):
                raise ValueError((x,y,v,Q(n,data['O']['den'])))
    print('O verified exactly, 4900 entries.')


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('file', nargs='?', type=Path,
                   default=Path(__file__).resolve().parents[1] / 'Finite979.json')
    verify(json.loads(p.parse_args().file.read_text(encoding='utf-8')))
