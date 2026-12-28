import Low90.Third

namespace Finite979.Cert
noncomputable section
open Distinct67
set_option maxHeartbeats 1000000

def tent (x : ℝ) := max 0 (1 - |x|)

theorem tent_even (x : ℝ) : tent (-x) = tent x := by simp [tent]

theorem refine_pos {x : ℝ} (hx : 0 ≤ x) :
    2 * tent (x/2) = tent (x+1) + 2 * tent x + tent (x-1) := by
  have h : tent (x+1) = 0 := by
    rw [tent, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  rw [h, zero_add]
  unfold tent
  rw [abs_of_nonneg (by linarith : 0 ≤ x/2), abs_of_nonneg hx]
  rcases le_total x 1 with h|h
  · rw [abs_of_nonpos (by linarith : x-1 ≤ 0), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [abs_of_nonneg (by linarith : 0 ≤ x-1), max_eq_left (by linarith : 1-x ≤ 0)]
  rcases le_total x 2 with h'|h'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem tent_split (x : ℝ) :
    2 * tent (x/2) = tent (x+1) + 2 * tent x + tent (x-1) := by
  rcases le_total 0 x with h|h
  · exact refine_pos h
  have hx := refine_pos (neg_nonneg.mpr h)
  rw [neg_div, show -x+1=-(x-1) by ring, show -x-1=-(x+1) by ring,
      tent_even, tent_even, tent_even, tent_even] at hx
  linarith

theorem zero_hat (n m : ℕ) {x : ℝ} (hx : x ≤ 0) : hat n m x = 0 := by
  unfold hat
  by_cases h : m = 0
  · simp [h, hx.not_gt]
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h₂ : (n : ℝ)*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  rw [ite_eq_right h, max_eq_left (by linarith [neg_le_abs ((n : ℝ)*x-m)])]

theorem hat_tent {n : ℕ} (hn : 0 < n) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    hat n m x = tent (n*x-(m : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tent hat
  by_cases h : m = 0
  · rw [ite_eq_left h, h, Nat.cast_zero, sub_zero, abs_of_pos (mul_pos hn' hx)]
    by_cases h' : x ≤ 1/n
    · rw [ite_eq_left ⟨hx,h'⟩, max_eq_right (by linarith [(le_div_iff₀' hn').mp h'])]
    rw [ite_eq_right (fun h0 => h' h0.2), max_eq_left (by linarith [(div_lt_iff₀' hn').mp (not_le.mp h')])]
  rw [ite_eq_right h]

theorem hat_split (m : ℕ) (x : ℝ) :
    2 * hat 10 m x = (if m=0 then 0 else hat 20 (2*m-1) x) +
      2 * hat 20 (2*m) x + hat 20 (2*m+1) x := by
  rcases le_or_gt x 0 with hx|hx
  · simp [zero_hat _ _ hx]
  simp only [hat_tent (by decide : 0 < 10) _ hx, hat_tent (by decide : 0 < 20) _ hx]
  have he := tent_split (20*x-2*(m:ℝ))
  rw [show (20*x-2*(m:ℝ))/2=10*x-m by ring,
    show 20*x-2*(m:ℝ)-1=20*x-(2*(m:ℝ)+1) by ring] at he
  by_cases hm : m=0
  · subst m
    norm_num at he ⊢
    rw [show tent (20*x+1) = 0 by rw [tent, abs_of_pos (by linarith), max_eq_left (by linarith)]] at he
    linarith
  rw [ite_eq_right hm, Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  rw [show 20*x-(2*(m:ℝ)-1) = 20*x-2*m+1 by ring]
  exact he

theorem raw_nine (x : ℝ) :
    hat 20 9 x =
    10 * onHalf (fun _ => 1) x - 20 * onHalf (fun u => u) x -
      (10 * hat 20 0 x + 9 * hat 20 1 x + 8 * hat 20 2 x + 7 * hat 20 3 x +
       6 * hat 20 4 x + 5 * hat 20 5 x + 4 * hat 20 6 x + 3 * hat 20 7 x +
       2 * hat 20 8 x) := by
  rcases le_or_gt x 0 with hx|hx
  · simp [onHalf, hx.not_gt, zero_hat _ _ hx]
  rcases le_or_gt x (1/2) with hh|hh
  · have h := WPA.interp_half (n := 20) (by decide) (by decide) hx hh
    norm_num [Finset.sum_range_succ] at h
    simp only [onHalf, hx, hh, and_self, ↓reduceIte]
    linarith only [h]
  have he (i : ℕ) (hi : i ≤ 9) : hat 20 i x = 0 := by
    have hi' : (i : ℝ) ≤ 9 := by exact_mod_cast hi
    rw [hat_tent (by decide : 0 < 20) _ hx, tent]
    push_cast
    apply max_eq_left
    linarith [le_abs_self ((20 : ℝ)*x-(i:ℝ))]
  simp only [onHalf, hh.not_ge, and_false, ↓reduceIte, he 0 (by decide), he 1 (by decide), he 2 (by decide),
    he 3 (by decide), he 4 (by decide), he 5 (by decide), he 6 (by decide),
    he 7 (by decide), he 8 (by decide), he 9 (by decide)]
  <;> ring

end
end Finite979.Cert
