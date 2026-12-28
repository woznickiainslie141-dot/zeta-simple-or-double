"""Independent exact 22 x 22 detector Gram via divided differences and beta integrals.
No jet arithmetic, floating point, or imports from the research package in the calculation.
The input is the ordered list of triples (order, taper power, mark).
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial as fac, prod

ROWS = (
    [(1,m,0) for m in range(1,7)]
    + [(1,m,r) for m in range(1,4) for r in (2,3,4)]
    + [(2,m,r) for m,r in ((1,0),(3,0),(4,0),(5,0),(1,2),(1,4),(2,2))]
)

def choose(n, k):
    return comb(n,k) if n >= 0 else (-1)**k*comb(k-n-1,k)

@cache
def beta(m, n, k, l, u, theta=Q(1,2)):
    """Invert z^(1-k) w^(1-l) (z+w)^(-1-u) against endpoint tapers m,n."""
    a, b = m+k-1, n+l-1
    return theta**(k+l+u-1)*Q(fac(m)*fac(n)*fac(a+b), fac(a)*fac(b)*fac(a+b+u+1))

def tags(r, s):
    """Emit (left power, right power, common power, scalar)."""
    left = [(0,0,1)] if not r else [(0,r,fac(r-1)), (r,0,-fac(r-1))]
    right = [(0,0,1)] if not s else [(0,s,fac(s-1)), (s,0,fac(s-1))]
    for (xi,u,a), (eta,v,b) in product(left,right):
        yield xi,eta,u+v,a*b
    if r and s:
        yield 0,0,r+s,fac(r+s-1)

@cache
def right_factor(eta, c, h):
    """Coefficient at nodes^c x^h of the product on the w side."""
    def elementary(omit=None):
        return prod(choose(1-eta if j == omit else 1, v)
                    for j,v in enumerate(c))
    if not eta:
        return (-1)**sum(c)*elementary()
    return (-1)**sum(c)*(
        (len(c)-2+comb(eta+h,h))*elementary()
        - sum(elementary(j) for j in range(len(c))))

@cache
def packet_coeffs(i,j,r,s,d):
    """d=0 gives J, d=1 gives the derivative of the right-edge packet I.
    For nodes E=(-a,b[,-t]), the divided difference of x^(d+k+h+q)
    is h_{k+h+q-1}(E). Every admissible monomial has coefficient one.
    """
    target = (i,j) if not d else (i,j,1)
    sign = (-1)**(i+d) * fac(i)*fac(j)
    result = {}
    for xi,eta,u,mult in tags(r,s):
        for c in product(*(range(t+1) for t in target)):
            for p in range(j-c[1]+1):
                N = sum(target)-sum(c)-p+1
                for h in range(N+1):
                    R = right_factor(eta,c,h)
                    if not R:
                        continue
                    for k in range(N-h+1):
                        q = N-h-k
                        a = choose(1-xi,k)
                        if not a:
                            continue
                        term = (k+xi, h+sum(c)+eta, u)
                        scalar = sign*mult*(-1)**p*R*a
                        result[term] = result.get(term,0)+Q(scalar,fac(p)*fac(q))
    return {term:a for term,a in result.items() if a}

def packet(row,col,d):
    i,m,r = row
    j,n,s = col
    coeff = packet_coeffs(i,j,r,s,d)
    return sum(a*beta(m,n,*term) for term,a in coeff.items())

def gram(rows):
    H = []
    for row in rows:
        H.append([packet(row,col,0)+packet(row,col,1)+packet(col,row,1)
                  for col in rows])
    assert H == list(map(list,zip(*H)))
    return H


def verify(data):
    if ROWS != list(map(tuple, data['detectors'])):
        raise ValueError("Unexpected detector list")
    H = gram(ROWS)
    T = data['H']
    for i, row in enumerate(H):
        for j, v in enumerate(row):
            w = Q(T['rows'][min(i,j)][abs(j-i)], T['den'])
            if v != w:
                raise ValueError((i,j,v,w))
    print('H verified exactly, 484 entries.')
