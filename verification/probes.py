"""Hand-sized probes of the second derivative mixed kernel.

Use the combined formula, before any spline convolution. The domains here
are a simplex or a square. No table evaluation code from mixed.py is used.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
import json
from math import factorial as fact, prod
from pathlib import Path

HALF = Q(1, 2)


def simplex(n, selected, e):
    """Integral of x^n (1 - 2 sum_selected x)^e on sum(x) <= 1/2."""
    length = len(n) + sum(n)
    outside = sum(v + 1 for i, v in enumerate(n) if i not in selected)
    return (HALF**length * prod(map(fact, n)) *
            Q(fact(outside + e), fact(outside) * fact(length + e)))


def square(n, selected, e):
    """The positive part of the taper cuts off a triangle for two selections."""
    if len(selected) == 2:
        return simplex(n, selected, e)
    return prod(HALF**(v + 1) *
                (Q(fact(v) * fact(e), fact(v + 1 + e)) if i in selected else Q(1, v + 1))
                for i, v in enumerate(n))


def words():
    # A monomial is a coefficient followed by its vector of exponents.
    yield [0, 0], simplex, [(1, ())]
    yield [1, 0], simplex, [(1, (1,))]
    yield [1, 1], square, [(1, (1, 1))]
    yield [3, 0], simplex, [(Q(1, 2), (0, 0))]
    yield [4, 0], simplex, [(Q(1, 4), (1, 0)), (Q(1, 4), (0, 1))]
    yield [5, 0], simplex, [(Q(1, 6), (0, 0, 0))]


def row(m, r, domain, kernel, omit_forward=False):
    d = len(kernel[0][1])
    total = Q(0)
    for pattern in product([False, True], repeat=d):
        sel = tuple(i for i in range(d) if pattern[i])
        other = tuple(i for i in range(d) if not pattern[i])

        def integrate(e, slots):
            powers = tuple(slots.count(i) for i in range(d))
            return sum(c * domain(tuple(a + b for a, b in zip(n, powers)), sel, e)
                       for c, n in kernel)

        def I(j, slots=()):
            # Integral against the tail moment I_j of the taper.
            c = HALF**(j + 1) * Q(fact(j) * fact(m), fact(j + m + 1))
            return c * integrate(m + j + 1, slots)

        def base(slots):
            # Mark on the selected primes, or the unmarked part.
            t = -integrate(m, slots) / 3 - I(0, slots)
            for i, j in product(other, repeat=2):
                p = slots + (i, j)
                t += integrate(m, p) + I(0, p)
            # The zero-extra-prime row before adding the forward prime sum.
            for i, j, k in product(other, repeat=3):
                t += integrate(m, slots + (i, j, k)) / 3
            if not omit_forward:
                # -sum_{i outside} x_i (sum_{j outside, j != i} x_j)^2
                for i in other:
                    rest = [j for j in other if i != j]
                    for j, k in product(rest, repeat=2):
                        t -= integrate(m, slots + (i, j, k))
            return t

        if r == 0:
            v = base(())
        else:
            v = sum(base((i,) * r) for i in sel) - I(r)
            v += sum(I(r, (i, j)) for i, j in product(other, repeat=2))
            v += Q(r - 1, r + 1) * I(r + 1) - Q(r - 1, 3 * (r + 2)) * I(r + 2)
        total += (-1)**len(sel) * v
    return total


def verify(data):
    checks = 0
    for index in range(15, 22):
        order, m, r = data["detectors"][index]
        if order != 2:
            raise ValueError("unexpected detector order")
        for word, domain, kernel in words():
            a = data["word"].index(word)
            expected = Q(data["B"]["rows"][index][a], data["B"]["den"])
            actual = row(m, r, domain, kernel)
            if actual != expected:
                raise ValueError((index + 1, word, actual, expected))
            checks += 1
            # Exact change caused by dropping the forward prime sum.
            change = row(m, r, domain, kernel, True) - actual
            if word == [1, 1]:
                predicted = Q(0) if r else Q(1, 768)
            elif word == [5, 0]:
                one = HALF**(r + 6) * Q(fact(r) * fact(m + 5), 60 * fact(r + m + 6))
                predicted = (Q(0) if r else HALF**6 / 240) - one
            elif word == [3, 0]:
                predicted = Q(0) if r else HALF**5 / 60
            elif word == [4, 0]:
                predicted = Q(0) if r else HALF**6 / 144
            else:
                predicted = Q(0)
            if change != predicted:
                raise ValueError(("forward term", m, r, word, change, predicted))
    print(f"Verified {checks} simplex and square probes and each forward-term correction.")


if __name__ == "__main__":
    verify(json.loads((Path(__file__).resolve().parents[1] / "Finite979.json").read_bytes()))
