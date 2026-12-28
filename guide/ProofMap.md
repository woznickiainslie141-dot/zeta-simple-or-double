# How to audit the Lean argument

Start with [Solution.lean](../proof/Solution.lean). The statement `Joint979.under_RH` keeps the hypothesis explicit. The two leaderboard declarations apply it to the implementation of RH supplied by the compact challenge runtime. The application and the proof under RH are separate checks.

## From the result back to the inputs

| Step | What to check | Source |
|---|---|---|
| Counting | An arbitrary positive error is allowed in both windows. Double zeros count twice. | [Conclusion](../proof/Identity979/Conclusion.lean), [Reduction](../proof/Finite979/Reduction.lean) |
| Proof assembly | The endpoint equalities, Gram limit and mixed estimates all enter the same comparison. | [Close](../proof/Identity979/Close.lean) |
| Quadratic fit | The projection uses the stored rational fit. The inequality holds for any fit. | [Pointwise](../proof/Finite979/Pointwise.lean), [ScoreExact](../proof/Finite979/ScoreExact.lean) |
| Pointwise constraints | Two polynomial identities apply on opposite multiplicity classes. The second is used only on the higher multiplicities. | [Point](../proof/Identity979/Point.lean), [Window](../proof/Identity979/Window.lean), [Words](../proof/Identity979/Words.lean) |
| Both derivative orders | Check the first-derivative sign on marked rows, and the absence of that sign on the second-derivative rows. | [Detectors](../proof/Finite979/Detectors.lean), [Normalize](../proof/Finite979/Normalize.lean), [Second](../proof/Identity979/Second.lean) |
| Ordinary and first-order endpoints | The lifts let us reuse the proved upstream integrals in the new 70-word basis. | [Lift](../proof/Identity979/Lift.lean), [EndpointPair](../proof/Finite979/EndpointPair.lean), [FirstEndpoint](../proof/Finite979/FirstEndpoint.lean) |
| Second-order endpoints | For each of the seven rows, a proof of equality to the integral precedes the exact table calculation. | [IntegralEval](../proof/Identity979/IntegralEval.lean), [SecondFast](../proof/Identity979/SecondFast.lean), [SecondTable](../proof/Identity979/SecondTable.lean) |
| Analytic Gram limit | The shifted main terms are ordered. Both orientations are needed. | [GramFinal](../proof/GramFinal.lean), [Gram proof guide](Gram.md) |
| Gram endpoint | The height limit precedes the approach to the endpoint. The four-shift contour extraction is done with exact coefficients. | [HContinuous](../proof/Finite979/HContinuous.lean), [HEndpoint](../proof/Finite979/HEndpoint.lean), [endpoint guide in Chinese](GramEndpoint.zh-CN.md) |

## The second mixed moment

The two interfaces are predicates in [MixedSpec](../proof/MixedSpec.lean). In particular, a definition of an estimate does not assert that it holds. Follow these two implications.

1. [MixedFinal](../proof/MixedFinal.lean) gives the implication from the arithmetic limit to the second-derivative mixed limit. The [mixed proof guide](Mixed.md) follows the truncation, explicit formula, both prime directions and estimates for the character sums. It also explains the separate treatment of a word of degree zero.
2. [MertensLimit](../proof/Identity979/MertensLimit.lean) proves the arithmetic limit. The finite change of variables is in [MertensFinite](../proof/Identity979/MertensFinite.lean). The pushforward from the extra prime coordinates to their sum is in [MertensPush](../proof/Identity979/MertensPush.lean). To audit signs and factorials, compare the rows in [MixedTable](../proof/MixedTable.lean) with the density calculation in MertensLimit.

[MomentTransfer](../proof/Identity979/MomentTransfer.lean) handles repeated primes, products of letters and the resulting polynomials. Its use of a diagonal detector bound is justified by the Gram limit. [SecondMean](../proof/Identity979/SecondMean.lean) specializes this implication to the seven tapers. [SecondContinuous](../proof/Identity979/SecondContinuous.lean) handles continuity of the limiting functional. The moment theorem only needs lengths strictly inside their ranges.

## Source provenance

Five modules under [Low90](../proof/Low90) supply the analytic chapters of the public Knausgård proof. The [decoder and evidence](../tools/LOW90.md) recover all ten embedded source fragments for inspection. The evidence includes a diff for the changes to declaration transport when breaking that proof into modules. The extraction explains the origin of the code. Checking its mathematical output is the task of the Lean kernel and the independent replay.

The other source files are ordinary Lean text, including tables of integers. None of the Python calculations are a proof premise. The optional subspace comparisons in [compare.py](../verification/compare.py) are separate from the 22-row theorem.
