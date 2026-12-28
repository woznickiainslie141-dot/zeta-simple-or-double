/- Parts of this file adapt the proof of Distinct67.witness_expand_aux
   and associated lemmas by Kristian Muri Knausgård (STVA217).
   See NOTICE for the source and license. SPDX-License-Identifier: Apache-2.0 -/
import Low90.Core
import Identity979.Boxes

namespace Finite979.Cert
noncomputable section
open Distinct67 MeasureTheory
open scoped Matrix
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def start (a : Fin 10) : ℝ := -1/2 + (a.val : ℝ)/10

def windows (a : Fin 10) : Window where
  g := Set.indicator (Set.Icc (start a) (start a + 1/10)) (1 : ℝ → ℂ)
  supp z hz := by
    rw [Set.indicator_apply_ne_zero] at hz
    obtain ⟨⟨hl,hr⟩,-⟩ := hz
    have h0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have h9 : (a.val : ℝ) ≤ 9 := by exact_mod_cast (show a.val ≤ 9 by omega)
    rw [abs_le]
    unfold start at *
    constructor <;> linarith
  bv := WPA.bv_indicator_Icc _ _
  meas := measurable_const.indicator measurableSet_Icc

theorem cvec_box (a : Fin 10) : cvec windows a = 1/10 := by
  change (∫ x, Set.indicator (Set.Icc (start a) (start a + 1/10)) (fun _ => (1 : ℂ)) x) = _
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, Complex.real_smul,
    mul_one, add_sub_cancel_left]
  norm_num

theorem phi_shape (a b : Fin 10) (t : ℝ) :
    phiW windows 1 a b t = ((max 0 (1/10 - |start a - start b - t|) : ℝ) : ℂ) := by
  let A := start a
  let B := start b
  have hf : (fun x => (windows a).g x * star ((windows b).g (x-t))) =
      Set.indicator (Set.Icc (max A (B+t)) (min (A+1/10) (B+1/10+t))) (fun _ => (1:ℂ)) := by
    funext x
    have hg : star ((windows b).g (x-t)) =
        Set.indicator (Set.Icc (B+t) (B+1/10+t)) (1 : ℝ → ℂ) x := by
      change star (Set.indicator (Set.Icc B (B+1/10)) (1 : ℝ → ℂ) (x-t)) = _
      have he : x-t ∈ Set.Icc B (B+1/10) ↔ x ∈ Set.Icc (B+t) (B+1/10+t) := by
        simp only [Set.mem_Icc]
        constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
      by_cases hx : x-t ∈ Set.Icc B (B+1/10)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mp hx)]
        simp
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt he.mpr hx), star_zero]
    rw [hg]
    change Set.indicator (Set.Icc A (A+1/10)) (1 : ℝ → ℂ) x * _ = _
    rw [← Pi.mul_apply (Set.indicator _ 1) (Set.indicator _ 1) x,
      ← Set.inter_indicator_one, Set.Icc_inter_Icc]
    rfl
  simp only [phiW, inv_one, div_one, Complex.ofReal_one, one_mul, hf]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, Complex.real_smul, mul_one]
  change ((max _ _ : ℝ) : ℂ) = ((max 0 (1/10 - |A-B-t|) : ℝ) : ℂ)
  rw [max_comm _ 0]
  by_cases h : A ≤ B+t
  · rw [max_eq_right h, min_eq_left (by linarith only [h]), abs_of_nonpos (by linarith only [h])]
    congr 2
    ring
  · rw [max_eq_left (le_of_not_ge h), min_eq_right (by linarith only [h]), abs_of_nonneg (by linarith only [h])]
    congr 2
    ring

theorem phi_diag (a b : Fin 10) :
    (∫ x, (windows a).g x * star ((windows b).g x)) = if a = b then (1:ℂ)/10 else 0 := by
  have ht := phi_shape a b 0
  simp only [phiW, inv_one, div_one, sub_zero, Complex.ofReal_one, one_mul] at ht
  rw [ht]
  by_cases h : a=b
  · subst b; norm_num
  · rw [ite_eq_right h, max_eq_left, Complex.ofReal_zero]
    unfold start
    rcases lt_or_gt_of_ne h with hl|hl
    · have hh : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith [neg_le_abs (-1/2 + (a.val : ℝ)/10 - (-1/2 + (b.val : ℝ)/10))]
    · have hh : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith [le_abs_self (-1/2 + (a.val : ℝ)/10 - (-1/2 + (b.val : ℝ)/10))]

theorem hat_unified (m : ℕ) {u : ℝ} (hu : 0 < u) :
    hat 10 m u = max 0 (1 - |10*u-(m : ℝ)|) := by
  unfold hat
  by_cases h : m=0
  · subst m
    norm_num [abs_of_pos hu,hu]
    split <;> rename_i h
    · rw [max_eq_right (by linarith)]
    · rw [max_eq_left (by linarith)]
  · norm_num [h]

theorem phi_entry (a b : Fin 10) {u : ℝ} (hu : 0 < u) :
    phiW windows 1 a b u =
      if b.val ≤ a.val then ((hat 10 (a.val-b.val) u : ℝ) : ℂ) / 10 else 0 := by
  rw [phi_shape]
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_left h, hat_unified _ hu, Nat.cast_sub h]
    have hd : (0:ℝ) < 10 := by norm_num
    have he : 1/10 - |start a - start b - u| =
        (1 - |10*u-((a.val : ℝ)-b.val)|) / 10 := by
      have hh : start a - start b - u = -(10*u-((a.val : ℝ)-b.val)) / 10 := by
        unfold start
        ring
      rw [hh, abs_div, abs_neg, abs_of_pos hd]
      ring
    rw [he, ← zero_div (10 : ℝ), max_div_div_right hd.le]
    push_cast
    ring
  · rw [ite_eq_right h, max_eq_left, Complex.ofReal_zero]
    have hh : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.lt_of_not_ge h
    have hn := neg_le_abs (start a - start b - u)
    unfold start at *
    linarith

/- Extend each hat to the common summation range, retaining exact equality
   at the upper endpoint. -/
theorem hat_full {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (s : ℂ) {m : ℕ} (hm : m < 10) :
    (hatLetter 10 m).eval ψ T s =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((ArithmeticFunction.vonMangoldt n *
        (ψ⁻¹ * hat 10 m (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
  have hm' : (m : ℝ) + 1 ≤ 10 := by exact_mod_cast hm
  have hfrac : ψ * (((m : ℝ) + 1) / 10) ≤ ψ := by nlinarith
  simp only [hatLetter, Letter.eval]
  push_cast
  refine Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac) fun n hn hn' => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hlt := WPA.lt_un_of_not_mem hT hn1 hn'
  have hu : ((m : ℝ) + 1) / 10 < un T n / ψ := by rw [lt_div_iff₀ hψ]; linarith
  have hz : hat 10 m (un T n / ψ) = 0 := by
    have hp : 0 < un T n / ψ := lt_trans (by positivity) hu
    rw [hat_unified _ hp, abs_of_pos (by linarith), max_eq_left (by linarith)]
  simp [hz]

theorem J_box {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (s : ℂ) (a b : Fin 10) :
    Jwin windows ψ T a b s =
      if b.val ≤ a.val then (hatLetter 10 (a.val-b.val)).eval ψ T s / 10 else 0 := by
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_left h, hat_full hψ hT s (by omega), Finset.sum_div, Jwin]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
    · simp [hΛ]
    have hu : 0 < un T n / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    rw [WPA.phiW_scale, phi_entry a b hu, ite_eq_left h]
    push_cast
    ring
  · rw [ite_eq_right h, Jwin]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
    · simp [hΛ]
    have hu : 0 < un T n / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    rw [WPA.phiW_scale, phi_entry a b hu, ite_eq_right h]
    ring

theorem q_entry {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (s : ℂ) (z : ℕ → ℂ)
    (h : ∀ k < 10, z (7+k) = (hatLetter 10 k).eval ψ T s / 10) (a b : Fin 10) :
    -Qwin windows ψ T a b s - star (Qwin windows ψ T b a s)
       - (3 : ℂ) * (cvec windows a * star (cvec windows b)) =
      boxKernel z a.val b.val := by
  simp only [Qwin, J_box hψ hT, phi_diag, cvec_box, boxKernel,
    h (a.val-b.val) (by omega), h (b.val-a.val) (by omega)]
  rcases lt_trichotomy a.val b.val with ht|ht|ht
  · have hn : a ≠ b := by omega
    simp [ht.ne, ht.ne.symm, hn, hn.symm, ht.le, ht.not_ge, Complex.star_def]
    <;> ring
  · obtain rfl := Fin.ext ht
    simp [Complex.star_def]
    <;> ring
  · have hn : a ≠ b := by omega
    simp [ht.ne, ht.ne.symm, hn, hn.symm, ht.le, ht.not_ge, Complex.star_def]
    <;> ring

theorem q_form {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (s : ℂ) (z : ℕ → ℂ)
    (h : ∀ k < 10, z (7+k) = (hatLetter 10 k).eval ψ T s / 10) :
    locFormQ windows ψ T 3 localMat (xx z) s = Q z := by
  rw [← boxMat_eq, locFormQ, dotForm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show ((3:ℕ):ℂ)=3 by norm_num, q_entry hψ hT s z h]
  rfl

end
end Finite979.Cert
