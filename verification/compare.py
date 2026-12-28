"""Compare row subspaces, holding all pointwise certificates fixed."""
from pathlib import Path
from fractions import Fraction as Q
import json
from check import read, solve, pair, mul


def optimum(data, selected):
    """Diagnostic fit restricted to selected rows. All arithmetic is exact."""
    h = read(data, "H", 22)
    z = read(data, "Z", 70)
    b = read(data, "B", 22, 70)
    hs = [[h[i][j] for j in selected] for i in selected]
    bs = [b[i] for i in selected]
    u, v = solve(hs, bs)
    gain = Q(pair(mul(u, z), bs)*data["H"]["den"],
             v*data["B"]["den"]**2*data["Z"]["den"])
    cost = Q(pair(read(data, "Omega", 70), read(data, "O", 70)),
             data["Omega"]["den"]*data["O"]["den"])
    return gain-cost


def printed(x):
    n = x.numerator*10**12//x.denominator
    sign = "-" if n < 0 else ""
    return f"{sign}{abs(n)//10**12}.{abs(n)%10**12:012d}"



def search(data):
    """Downward search. A subset below target prunes all its subsets."""
    threshold = Q(979, 1000)
    n = 22
    best = {}
    values = {}
    covered = 0

    def visit(rows, first=0):
        nonlocal covered
        assert all(i in rows for i in range(first, n)) and rows not in values
        score = optimum(data, rows)
        values[rows] = score
        if score < threshold:
            # Higher numbered rows are still free to remove. Every further
            # fit embeds in this one by extension with zero rows.
            covered += 1 << (n-first)
            return
        covered += 1
        size = len(rows)
        if size not in best or score > best[size][0]:
            best[size] = (score, rows)
        for i in rows:
            if i >= first:
                visit(tuple(j for j in rows if i != j), i+1)

    visit(tuple(range(n)))
    assert covered == 1 << n
    return best, values


def simplified(data, rows, den):
    """Fit H_S X = B_S, then round and evaluate the actual rational X."""
    h = read(data, "H", 22)
    z = read(data, "Z", 70)
    b = read(data, "B", 22, 70)
    hs = [[h[i][j] for j in rows] for i in rows]
    bs = [b[i] for i in rows]
    hd, zd, bd = [data[t]["den"] for t in ("H", "Z", "B")]
    u, v = solve(hs, bs)
    x = [[round(Q(y*den*hd, v*bd)) for y in line] for line in u]
    xz = mul(x, z)
    gain = (Q(2*pair(xz, bs), den*zd*bd)
            - Q(pair(xz, mul(hs, x)), den**2*zd*hd))
    cost = Q(pair(read(data, "Omega", 70), read(data, "O", 70)),
             data["Omega"]["den"]*data["O"]["den"])
    return x, gain-cost


def subsets(data):
    """Fix the pointwise forms. Subsets of a failing set fail by inclusion."""
    from check import positive_definite
    positive_definite(read(data, "H", 22))
    positive_definite(read(data, "Z", 70))
    best, values = search(data)
    assert min(best) == 19 and best[22][0] == Q(data["score"])
    print(f"Exactly evaluated {len(values)} subspaces. Minimum passing size is {min(best)}.")
    for k, (value, rows) in sorted(best.items()):
        skipped = [i+1 for i in range(22) if i not in rows]
        print(f"Best {k}: {printed(100*value)}% omitting {skipped}")
    must = []
    for i in range(22):
        less = tuple(j for j in range(22) if j != i)
        if values[less] < Q(979, 1000):
            must.append(i+1)
    assert must == [1, 2, 3, 4, 16, 17, 18, 19, 20, 21, 22]
    print("Required rows", must)
    val, rows = best[19]
    assert tuple(i+1 for i in range(22) if i not in rows) == (5, 11, 15)
    x, lower = simplified(data, rows, 10**7)
    assert Q(979, 1000) < lower <= val
    print(f"19 rows with denominator 10^7: {printed(100*lower)}%")
    print(f"Exact 19-row fitted score {lower}")


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="enumerate the passing row subsets for the fixed pointwise certificate")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    data = json.loads((Path(__file__).resolve().parents[1]/"Finite979.json").read_bytes())
    groups = [
        ("15 first derivatives", list(range(15))),
        ("Add unmarked second derivatives", list(range(19))),
        ("All 22 detectors", list(range(22))),
    ]
    values = []
    for name, selected in groups:
        values.append(optimum(data, selected))
        print(f"{name:40s} {printed(100*values[-1])}%")
    full = Q(data["score"])
    fit = Q(data["fitScore"])
    assert values[0] <= values[1] <= values[2] == full and full >= fit
    print(f"{'Fixed rational fit':40s} {printed(100*fit)}%")
    print("Marginal gains in percentage points, in this order")
    for (name, _), a, b in zip(groups[1:], values, values[1:]):
        print(f"{name:40s} {printed(100*(b-a))}")
    print("The row comparisons use the same Z, Omega and words. No reoptimization of those matrices.")
    if args.search:
        subsets(data)


if __name__ == "__main__":
    main()
