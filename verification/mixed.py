"""Independent exact calculation of the 22 by 70 mixed table.

Only Python's standard library is required. Uses the prime-divisor table
before combining different numbers of extra primes. The three convolution
factors are the two word letters and the extra primes.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial as fac
from pathlib import Path
import json


def letter(i):
    """Return degree and triples (endpoint in tenths, intercept, slope).
    Each triple gives an affine function restricted to [0,endpoint/10].
    """
    if i == 0:
        return 0, [(5, 1, 0)]
    if i in (1, 3, 4, 5):
        return {1: 1, 3: 2, 4: 2, 5: 3}[i], [
            (5, int(i in (3, 5)), {1: 1, 3: 0, 4: Q(1, 2), 5: 0}[i])]
    if 7 <= i <= 16:
        d = i - 7
        return 1, [(k, Q(w*k, 10), -w) for k, w in
                   ((d-1, 1), (d, -2), (d+1, 1)) if k > 0]
    raise ValueError(i)


def moment(n, r):
    """Mean of sum of r-th powers when n coordinates sum to 1.
    r=0 requests the empty weighting factor 1.
    """
    if not r:
        return Q(1)
    return Q(fac(n)*fac(r), fac(n+r-1)) if n else Q(0)


@cache
def project(i, p, t, r):
    """Signed subset projection of letter i.

    If x and y are the selected and complementary sums, weight by y^p,
    one t-th power sum on the complement and one r-th on the selected set.
    Return c times the translated density (x-k/10)^(n-1)_+/(n-1)!,
    n=0 denoting a unit atom. Endpoints at 1/2 or higher can be dropped
    because every taper is zero there.
    """
    d, pieces = letter(i)
    out = defaultdict(Q)
    for a in range(d+1):
        b = d-a
        if not b and (p or t):
            continue
        common = Q((-1)**a, fac(a)*fac(b))*moment(a, r)*moment(b, t)
        if not common:
            continue
        q = b+p+t
        if b:
            common *= Q(fac(q-1), fac(b-1))
        if a:
            common /= fac(a-1)
        common /= fac(q)
        for k, c, m in pieces:
            h = Q(k, 10)
            # Integrating y gives (h-x)^q * (C + D*x) / q!.
            C, D = c + m*h*Q(q, q+1), Q(m, q+1)
            if not a:
                out[0, 0] += common*h**q*C
                continue
            for z in range(q+1):
                base = common*comb(q, z)*(-1)**z*h**(q-z)
                for j, coeff in ((a-1+r+z, C), (a+r+z, D)):
                    out[0, j+1] += fac(j)*base*coeff
                    if k < 5:
                        for g in range(j+1):
                            out[k, g+1] -= fac(g)*base*coeff*comb(j, g)*h**(j-g)
    return tuple((k, n, w) for (k, n), w in sorted(out.items()) if w)


# A term (c,p,t,l) denotes c*u^p*(sum over unselected x_i^t)*v^l,
# with t=0 denoting the unit. j counts the extra prime divisors of H.
backward = {
    (1, 0): [(Q(1, 2), 0, 0, 0), (-1, 1, 0, 0), (-Q(1, 2), 2, 0, 0)],
    (1, 1): [(1, 0, 0, 0), (-1, 1, 0, 0), (-Q(1, 2), 0, 0, 1)],
    (1, 2): [(1, 0, 0, 0)],
    (2, 0): [(1, 2, 0, 0), (Q(1, 3), 3, 0, 0), (-Q(1, 3), 0, 0, 0)],
    (2, 1): [(1, 2, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 1), (-Q(1, 3), 0, 0, 2)],
    (2, 2): [(1, 0, 0, 1), (-2, 0, 0, 0)],
    (2, 3): [(-2, 0, 0, 0)],
}
forward = {
    1: [(1, 2, 0, 0), (-1, 0, 2, 0)],
    2: [(-1, 3, 0, 0), (2, 1, 2, 0), (-1, 0, 3, 0)],
}


def split(r, n):
    if not r:
        yield (0,)*n
    else:
        for a in range(n):
            yield tuple(r if i == a else 0 for i in range(n))


@cache
def power_table(left, right, order, r):
    out = defaultdict(Q)
    for j in range(order+2):
        for c, p, t, l in backward[order, j] + ([] if j else forward[order]):
            for r1, r2, r3 in split(r, 3):
                if r3 and not j:
                    continue
                extra = (moment(j, r3)*Q(fac(j-1+l+r3), fac(j-1)*fac(j))
                         if j else Q(1))
                for t1, t2 in split(t, 2):
                    for g in range(p+1):
                        scale = c*comb(p, g)*extra
                        for x, a, u in project(left, g, t1, r1):
                            for y, b, v in project(right, p-g, t2, r2):
                                if x+y < 5:
                                    out[x+y, a+b+j+l+r3] += scale*u*v
    return tuple((k, n, w) for (k, n), w in sorted(out.items()) if w)


def entry(det, word):
    order, m, r = det
    powers = power_table(*word, order, r)
    return sum((w*2**m*fac(m)*Q(5-k, 10)**(m+n)/fac(m+n)
                for k, n, w in powers), Q(0))


def verify(data):
    B = data['B']
    if len(data['detectors']) != 22 or len(data['word']) != 70:
        raise ValueError("Unexpected certificate dimensions")
    for d, det in enumerate(data['detectors']):
        for a, word in enumerate(data['word']):
            expected = Q(B['rows'][d][a], B['den'])
            result = entry(det, word)
            if expected != result:
                raise ValueError((d, a, det, word, expected, result))
    print('B verified exactly, 1050 first-order and 490 second-order entries.')


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", type=Path,
                   default=Path(__file__).resolve().parents[1] / "Finite979.json")
    verify(json.loads(p.parse_args().file.read_text(encoding="utf-8")))
