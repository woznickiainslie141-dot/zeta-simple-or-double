import Finite979.ScoreProof
import Finite979.ScoreChecks
import Finite979.Tables

namespace Finite979

theorem score_gt :
    (979 : ℝ) / 1000 <
    (∑ a, ∑ d, Z.real 70 a d *
      ∑ i, fit.real 22 70 i a * (2 * B.real 22 70 i d - ∑ j, H.real 22 i j * fit.real 22 70 j d)) -
    ∑ a, ∑ d, Omega.real 70 a d * O.real 70 a d := by
  rw [gain_eq Z H B fit residualColumns (by decide +kernel) (by decide +kernel)
        (by decide +kernel) residual_checked, cost_eq, gain_checked, cost_checked]
  rw [show Z.den = 4722366482869645213696 by rfl, show H.den = 15175996932096000 by rfl,
      show B.den = 9807557760000000000000000 by rfl, show fit.den = 1000000000 by rfl,
      show Omega.den = 9444732965739290427392 by rfl, show O.den = 7472424960000000000000 by rfl]
  norm_num

theorem score_value_gt : (979 : ℝ) / 1000 < score (Z.real 70) (Omega.real 70)
    (O.real 70) (H.real 22) (B.real 22 70) (fit.real 22 70) := score_gt

end Finite979
