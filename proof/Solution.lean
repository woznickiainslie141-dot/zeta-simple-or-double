/- Joint first- and second-derivative test for zeros of multiplicity at most two.
   SPDX-License-Identifier: Apache-2.0 -/
import ChallengeDeps.CandidateSpec
import Zeta23.Statement
import Identity979.Close
import MixedFinal

noncomputable section

theorem Joint979.under_RH (hRH : RiemannHypothesis) : Joint979.Claim Joint979.κ :=
  Joint979.of_mixed hRH Mixed979.xu_mixed₂ le_rfl

theorem candidate_strict_improvement : currentRecordKappa < candidateKappa := by
  norm_num [currentRecordKappa, candidateKappa]

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T) := by
  exact (Joint979.under_RH _root_.riemannHypothesis).1

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T := by
  exact (Joint979.under_RH _root_.riemannHypothesis).2

end
#print axioms Joint979.under_RH
