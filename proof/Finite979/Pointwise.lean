/-
Two-class projection inequality over a finite complex vector space.
The proofs of the complex PSD lemmas up to and including psd_completed_square
are extracted from Kristian Muri Knausgård's STVA217, 25 December 2026,
section Src_Distinct67_WPE_Pointwise, with the namespace changed.
https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
-/
import Finite979.ScoreProof
import Mathlib.Basic.Complex.BigOperators

namespace Finite979.Projection
open scoped BigOperators Matrix
noncomputable section

theorem re_star_mul (x y : ℂ) : (star x * y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]
theorem re_mul_star (x y : ℂ) : (x * star y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.star_def, Complex.mul_re]
theorem re_star_mul_comm (x y : ℂ) : (star x * y).re = (x * star y).re := by
  rw [re_star_mul, re_mul_star]
theorem star_ofReal_mul (r : ℝ) (z : ℂ) : star ((r : ℂ) * z) = (r : ℂ) * star z := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
theorem psd_re_form_nonneg {N : Type*} [Fintype N] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef) (d : N → ℂ) :
    0 ≤ ∑ a, ∑ b, Z a b * (star (d a) * d b).re := by
  have h1 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).re)
  have h2 := hZ.dotProduct_mulVec_nonneg (fun a => (d a).im)
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1 h2
  have : ∑ a, ∑ b, Z a b * (star (d a) * d b).re =
      ∑ a, ∑ b, (d a).re * (Z a b * (d b).re) + ∑ a, ∑ b, (d a).im * (Z a b * (d b).im) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [re_star_mul]; ring
  rw [this]
  exact add_nonneg h1 h2
theorem psd_completed_square {N K : Type*} [Fintype N] [Fintype K] {Z : Matrix N N ℝ} (hZ : Z.PosSemidef)
    (v : N → ℂ) (a : K → ℂ) (B : Matrix K N ℝ) :
    2 * (∑ x, ∑ y, Z x y * ∑ i, B i x * (a i * star (v y)).re) -
        ∑ x, ∑ y, Z x y * ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re ≤
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re := by
  set w : N → ℂ := fun x => ∑ i, (B i x : ℂ) * a i with hw
  have hsym : ∀ x y, Z x y = Z y x := fun x y => by
    have := hZ.isHermitian.apply y x
    simpa using this
  have h0 := psd_re_form_nonneg hZ (fun x => v x - w x)
  have e1 : ∀ x y, (star (v x - w x) * (v y - w y)).re =
      (star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re + (star (w x) * w y).re := by
    intro x y
    simp only [star_sub, sub_mul, mul_sub, Complex.sub_re]
    ring
  have e2 : ∀ x y, (star (w x) * v y).re = ∑ i, B i x * (a i * star (v y)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_ofReal_mul, mul_assoc, Complex.re_ofReal_mul, re_star_mul_comm]
  have e3 : ∀ x y, (star (v x) * w y).re = (star (w y) * v x).re := by
    intro x y
    rw [re_star_mul, re_star_mul]; ring
  have e4 : ∀ x y, (star (w x) * w y).re = ∑ i, ∑ l, B i x * B l y * (a i * star (a l)).re := by
    intro x y
    simp only [hw, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_ofReal_mul]
    have : (B i x : ℂ) * star (a i) * ((B l y : ℂ) * a l) =
        ((B i x * B l y : ℝ) : ℂ) * (star (a i) * a l) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, re_star_mul_comm]
  simp only [e1] at h0
  have hswap : ∑ x, ∑ y, Z x y * (star (v x) * w y).re = ∑ x, ∑ y, Z x y * (star (w x) * v y).re := by
    simp only [e3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym]
  have hexp : ∑ x, ∑ y, Z x y * ((star (v x) * v y).re - (star (v x) * w y).re - (star (w x) * v y).re +
      (star (w x) * w y).re) =
      ∑ x, ∑ y, Z x y * (star (v x) * v y).re - ∑ x, ∑ y, Z x y * (star (v x) * w y).re -
        ∑ x, ∑ y, Z x y * (star (w x) * v y).re + ∑ x, ∑ y, Z x y * (star (w x) * w y).re := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hswap] at h0
  simp only [e2, e4] at h0
  linarith

variable {n k : ℕ}

def form (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) : ℝ :=
  ∑ a, ∑ b, A a b * (star (v a) * v b).re

def sampleGram {p q : ℕ} (x : Fin p → ℂ) (y : Fin q → ℂ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => (x i * star (y j)).re

variable (Z : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin k) (Fin n) ℝ)

theorem projection_le (hZ : Z.PosSemidef) (v : Fin n → ℂ) (f : Fin k → ℂ) :
    (∑ a, ∑ b, Z a b * ∑ i, X i a *
      (2 * (f i * star (v b)).re - ∑ j, (f i * star (f j)).re * X j b)) ≤
       form Z v := by
  refine le_trans (le_of_eq ?_) (psd_completed_square hZ v f X)
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ (fun a b : ℝ => a - b) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The score predicts a contribution only from the good class. -/
theorem sample_le (Ω : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (f : Fin k → ℂ)
    (q : ℝ) (m : ℕ) (hZ : Z.PosSemidef)
    (hf : 3 ≤ m → ∀ i, f i = 0)
    (hg : m ≤ 2 → form Z v - form Ω v ≤ 1)
    (hb : 3 ≤ m → 0 ≤ form Ω v - q) :
    score Z Ω (sampleGram v v) (sampleGram f f) (sampleGram f v) X +
      (if m ≤ 2 then 0 else q) ≤ if m ≤ 2 then 1 else 0 := by
  have heq : (∑ a, ∑ b, Ω a b * (v a * star (v b)).re) =
      form Ω v := by simp only [form, re_star_mul_comm]
  simp only [score, sampleGram, Matrix.of_apply, heq]
  by_cases hm : m ≤ 2
  · rw [ite_eq_left hm, ite_eq_left hm, add_zero]
    exact (sub_le_sub (projection_le Z X hZ v f) le_rfl).trans (hg hm)
  · have h3 : 3 ≤ m := by omega
    simp only [ite_eq_right hm, hf h3, zero_mul, Complex.zero_re, mul_zero, Finset.sum_const_zero,
      sub_zero]
    linarith only [hb h3]

end
end Finite979.Projection
