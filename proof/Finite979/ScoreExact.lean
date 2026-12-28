import Finite979.Score

namespace Finite979

/-- Exact rational value for the rounded fit, with the same detector order as the JSON file. -/
theorem score_exact :
    score (Z.real 70) (Omega.real 70) (O.real 70) (H.real 22) (B.real 22 70) (fit.real 22 70) =
    197330982474706958729601533343606977031629800518221358809689 /
    201562366658238881722503186528337920000000000000000000000000 := by
  unfold score
  rw [gain_eq Z H B fit residualColumns (by decide +kernel) (by decide +kernel)
        (by decide +kernel) residual_checked, cost_eq, gain_checked, cost_checked]
  rw [show Z.den = 4722366482869645213696 by rfl, show H.den = 15175996932096000 by rfl,
      show B.den = 9807557760000000000000000 by rfl, show fit.den = 1000000000 by rfl,
      show Omega.den = 9444732965739290427392 by rfl, show O.den = 7472424960000000000000 by rfl]
  norm_num

theorem score_margin :
    (979 : ℝ) / 1000 + 7 / 1000000 <
    score (Z.real 70) (Omega.real 70) (O.real 70) (H.real 22) (B.real 22 70) (fit.real 22 70) := by
  rw [score_exact]
  norm_num

end Finite979
