import Raw979.HCast
import Raw979.HChecks
import Finite979.Positive
import Finite979.Detectors

namespace Gram979.Endpoint
open EndpointQ
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem order_eq (i : Fin 22) : (ord i).n = orderAt i.val := by
  unfold ord orderAt
  split <;> rfl

/-- All 484 ordered endpoint values with the exact rational table denominator.
    No symmetry assumption on the formula is needed. -/
theorem hGram_eq (i j : Fin 22) :
    Gram979.hGram (ord i).n (ord j).n (power i) (power j) (mark i) (mark j) =
      Finite979.H.real 22 i j := by
  have h := points_checked i.val i.isLt j.val j.isLt
  unfold point at h
  rw [order_eq, order_eq, ← cast_gram, ← gramFast_eq]
  change ((gramFast (orderAt i.val) (orderAt j.val) (powerAt i.val) (powerAt j.val)
      (markAt i.val) (markAt j.val) : ℚ) : ℝ) =
    (Finite979.H.numer i.val j.val : ℝ) / (Finite979.H.den : ℝ)
  rw [h, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

end Gram979.Endpoint

#print axioms Gram979.Endpoint.hGram_eq
