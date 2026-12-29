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
* The [comparison record](../verification/reference.json) is the exact fraction of [Sofia de la Cerda's entry](https://www.riemannzeta.fun/submissions/low-moment-227-v2) on 29 December 2026. The difference is approximately **0.11427362 percentage points**.
* The initial search threshold was 97.9%. The slightly larger inverse-based value in the `score` field of the data file is a separate diagnostic.

## Project identity

| Item | Result |
|---|---|
| Entry | [Solution.lean](../proof/Solution.lean) |
| Source files | 135 with 232 direct import relations within the project |
| Total source bytes | 9,083,943 |
| Largest file | [OTable.lean](../proof/Raw979/OTable.lean), 1,427,851 bytes |
| Source-only ZIP | 9,100,067 bytes, stored without compression |

The [inventory](../verification/sources.json) records the size and SHA-256 digest of every module. Running `python3 -B verification/package.py --zip Project.zip` with a fresh output path reproduces the submitted ZIP. Its SHA-256 is

~~~
6f21d4baba64f1a1911fb531d74025bcb8f785a180f7490d7898e0687503d018
~~~

The pinned project reader accepted the ZIP. Every extracted file matched the inventory. Lean's dependency reader agreed with the standalone scanner on all 135 dependency sets. The [Low90 decoder](../tools/LOW90.md) also recovered the ten retained upstream bodies and checked each against the original public source.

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

The revised proof of `Joint979.under_RH` compiled with Lean 4.35.0 on Linux. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The conditional theorem has no input for a conjectural mixed moment. [MixedFinal](../proof/MixedFinal.lean) proves the implication from the arithmetic limit, and [MertensLimit](../proof/Identity979/MertensLimit.lean) supplies the proof of that limit.

The local build reused unchanged modules from the [first version](https://github.com/woznickiainslie141-dot/zeta-simple-or-double/tree/0cdac590bb6bb4bb9d73953439d690982ef5a158). We regenerated the comparison specification, compiled the new matrix checks and all downstream modules, and linked against the compact RH implementation.

The [replay guide](Replay.md) distinguishes the RH interface used for compilation from the linked implementation. The site's reference template contains three placeholders for comparison. The candidate imports none of them.

## Gram matrix replay

[HChecks.lean](../proof/Raw979/HChecks.lean) replaces eleven files. The other 134 sources are byte-for-byte identical. The lemma `gramC_eq` justifies a change in evaluation order so the kernel can share calculations with identical natural number arguments. Each of 28 groups uses `decide +kernel`. Both orientations are checked, covering each ordered pair exactly once.

The challenge matcher compared `Gram979.EndpointQ.points_checked` across versions and checked its axiom dependencies. Both kernels accepted both exports of this theorem. Local elapsed times below cover that theorem and its dependencies alone. Machine load varied across runs.

| Local measurement | First version | Batched version |
|---|---:|---:|
| Declarations | 3,217 | 2,319 |
| nanoda 0.4.32, four threads, isolated rerun | 103.712 s | 26.903 s |
| Lean 4.35.0, default kernel | 506.547 s | 139.180 s |

## Challenge status

The first submission reached the three-hour time limit. The [challenge](https://www.riemannzeta.fun/challenges/simple-or-double) admitted `huang-joint-derivatives-22x70-replay-v2` on 29 December 2026. Full independent verification is pending.
