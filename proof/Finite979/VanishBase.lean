import Zeta23.Final
import Mathlib.Analysis.Analytic.Order

namespace Gram979

/-- All derivatives strictly below the zero multiplicity vanish. -/
theorem zeta_iterated_eq_zero {s : ℂ} {m : ℕ} (hm : m < Zeta23.zeroMult s) :
    iteratedDeriv m riemannZeta s = 0 := by
  change m < (analyticOrderAt riemannZeta s).toNat at hm
  by_cases ha : AnalyticAt ℂ riemannZeta s
  · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp
      (ENat.natCast_toNat_le_self _) m hm
  · have hz : analyticOrderAt riemannZeta s = 0 := analyticOrderAt_eq_zero.mpr (.inl ha)
    rw [hz] at hm
    exact (Nat.not_lt_zero _ hm).elim

end Gram979
