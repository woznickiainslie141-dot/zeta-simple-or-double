/-
SPDX-License-Identifier: Apache-2.0
Elementary powers for the smoothed truncation at X = T^(3/2).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Mixed979
set_option maxHeartbeats 400000

theorem dp_power_bound {T X : ℝ} (hT : 1 ≤ T) (he : X = T ^ (3/2 : ℝ)) :
    (2*X) ^ (1/8 : ℝ) * (4 * Real.sqrt X * Real.log (2*X)) ≤ 192*T := by
  have hT0 : 0 < T := by linarith
  have hX : 0 < X := by rw [he]; positivity
  have hY : 0 < 2*X := by positivity
  have hs : Real.sqrt X ≤ (2*X) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl : Real.log (2*X) ≤ 24 * (2*X) ^ (1/24 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY (1/24))
    rw [Real.log_rpow hY] at h
    linarith only [h]
  have he' : X ^ (2/3 : ℝ) = T := by
    rw [he, ← Real.rpow_mul hT0.le]
    norm_num
  have h2 : (2:ℝ) ^ (2/3:ℝ) ≤ 2 := by
    calc
      _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  calc
    _ ≤ (2*X) ^ (1/8 : ℝ) * (4 * Real.sqrt X * (24 * (2*X) ^ (1/24 : ℝ))) := by
      gcongr
    _ ≤ (2*X) ^ (1/8 : ℝ) * (4 * (2*X) ^ (1/2 : ℝ) * (24 * (2*X) ^ (1/24 : ℝ))) := by
      gcongr
    _ = 96 * ((2*X) ^ (1/8 : ℝ) * (2*X) ^ (1/2 : ℝ) * (2*X) ^ (1/24 : ℝ)) := by ring
    _ = 96 * (2*X) ^ (2/3 : ℝ) := by
      rw [← Real.rpow_add hY, ← Real.rpow_add hY]
      norm_num
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX.le, he']
      linarith only [mul_le_mul_of_nonneg_right h2 hT0.le]

theorem rpow_neg_three_eighths {m X a : ℝ} (hm : 1 ≤ m) (hmX : m ≤ 2*X)
    (ha : 3/8 ≤ a) :
    m ^ (-a) ≤ (2*X) ^ (1/8 : ℝ) / Real.sqrt m := by
  have hm0 : 0 < m := by linarith only [hm]
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hm0.le]
  calc
    _ ≤ m ^ ((1/8:ℝ) + -(1/2)) :=
      Real.rpow_le_rpow_of_exponent_le hm (by linarith only [ha])
    _ = m ^ (1/8:ℝ) * m ^ (-(1/2):ℝ) := Real.rpow_add hm0 _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le hmX (by norm_num))
      (Real.rpow_nonneg hm0.le _)

theorem convert_weight_bound {T E P t : ℝ} (hT : 1 ≤ T) (hE : 0 ≤ E)
    (ht : |t| ≤ T^(5/4:ℝ)) :
    32*(E/T^24)*(1+|t|)^6 + (65536*(P*T) + 4096 + 32*(192*T))/(1+|t|)^5 ≤
      2048*E/T^8 + ((65536*P + 10240)*T)/(1+|t|)^5 := by
  have hT0 : 0 < T := by linarith
  have ht' : |t| ≤ T^2 := by
    rw [← Real.rpow_natCast]
    exact ht.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
  have hu : 1+|t| ≤ 2*T^2 := by
    linarith only [ht',one_le_pow₀ hT (n:=2)]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (by linarith only [hT]) (by positivity))
  calc
    _ ≤ 32*(E/T^24)*(2*T^2)^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 6) (by positivity)
    _ = 2048*E / T^12 := by field_simp; ring
    _ ≤ 2048*E / T^8 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ hT (by norm_num)

end Mixed979
end
