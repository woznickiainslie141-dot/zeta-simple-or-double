# Verification record

**Cheng Huang · Joint derivative test for simple and double zeros**

The conditional statement is [Joint979.under_RH](../proof/Solution.lean). It takes the Riemann hypothesis explicitly. At every sufficiently large height, with an arbitrarily small positive loss, it bounds the occurrence count of simple and double zeros in both $(T,2T]$ and $(0,T]$. The two [comparison template](https://github.com/josusanmartin/riemann/blob/995423b49b3dea304f5521df01cafdd94151cbca/challenge/templates/Low.Candidate.lean) statements use exactly those windows.

## Exact value

The fraction in [score.json](../verification/score.json) is the attained value for the stored rational fit, reduced to lowest terms. It equals `fitScore` in [Finite979.json](../Finite979.json).

~~~
197330982474706958729601533343606977031629800518221358809689
/
201562366658238881722503186528337920000000000000000000000000
~~~

* The displayed percentage truncated to ten decimal places is **97.9007072333%**.
* The [comparison record](../verification/reference.json) is the exact fraction of K. M. Knausgård on 27 December 2026. The difference is approximately **0.11911955 percentage points**.
* The initial search threshold was 97.9%. The slightly larger inverse-based value in the `score` field of the data file is a separate diagnostic.

## Project identity

| Item | Result |
|---|---|
| Entry | [Solution.lean](../proof/Solution.lean) |
| Source files | 145 with 251 direct import relations within the project |
| Total source bytes | 9,096,508 |
| Largest file | [OTable.lean](../proof/Raw979/OTable.lean), 1,427,851 bytes |
| Source-only ZIP | 9,113,786 bytes, stored without compression |

The [inventory](../verification/sources.json) records the size and SHA-256 digest of every module. The ZIP rebuilt on Windows and on Linux has SHA-256

~~~
3e6802cd9bc7005e49230e2b49370874e1fa9e9cac1ad2cb8b772537e60aa4f6
~~~

The pinned project reader accepted the ZIP. Every extracted file matched the inventory. Lean's dependency reader agreed with the standalone scanner on all 145 dependency sets. The [Low90 decoder](../tools/LOW90.md) also recovered the ten retained upstream bodies and checked each against the original public source.

## Mathematical checks

| Scope | Independent calculation |
|---|---|
| Ordinary matrix | 4,900 entries |
| Mixed matrix | 1,050 first-derivative and 490 second-derivative entries |
| Sign checks | 42 direct integrations, each repeated with the forward term removed |
| Gram matrix | 484 entries, including both orientations of the cross terms |
| Positivity | 11 positive definite matrices using fraction-free elimination |
| Polynomial equalities | Both identities have zero residual on all 4,900 ordered monomials |
| Fit | Exact agreement with the submitted fraction and strict improvement over 0.979007 |

The [subspace search](../verification/compare.py) is a separate finite calculation. It checks a minimal row count with the pointwise certificate and the words fixed. The formal proof uses the 22-row fit and takes no result from this search as a premise.

## Lean

The conditional theorem compiled in Lean 4.35.0. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. See [the reproduction procedure](Replay.md) for the separate comparison of the linked challenge declarations.
