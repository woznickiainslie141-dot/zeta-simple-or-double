/- Exact truncation of products of exponentials under a bounded linear functional.
   Truncation follows from annihilation of monomials, not a numerical bound. -/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Ring

namespace Gram979.Residue
noncomputable section
open NormedSpace

theorem range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def coeff (u : ℝ) (p : ℕ) : ℝ := u^p / p.factorial

theorem exp_single (L : A →L[ℝ] ℝ) (D X : A) (u : ℝ)
    (h : ∀ p : ℕ, 7 ≤ p → L (D * X^p) = 0) :
    L (D * exp (u • X)) =
      ∑ p ∈ Finset.range 7, coeff u p * L (D * X^p) := by
  have hs := L.hasSum ((exp_series_hasSum_exp' (𝕂 := ℝ) (u • X)).mul_left D)
  simp only [smul_pow, mul_smul_comm, map_smul, smul_eq_mul] at hs
  have hf : HasSum (fun p => coeff u p * L (D * X^p))
      (∑ p ∈ Finset.range 7, coeff u p * L (D * X^p)) :=
    hasSum_sum_of_ne_finset_zero fun p hp => by
      rw [h p (Nat.le_of_not_gt (mt Finset.mem_range.mpr hp)), mul_zero]
  exact (hs.congr_fun (g := fun p => coeff u p * L (D * X^p)) fun p => by unfold coeff; ring).unique hf

theorem exp_zero (L : A →L[ℝ] ℝ) (D X : A) (u : ℝ)
    (h : ∀ p : ℕ, L (D * X^p) = 0) :
    L (D * exp (u • X)) = 0 := by
  rw [exp_single _ _ _ _ (fun p _ => h p)]
  simp [h]

theorem exp_two (L : A →L[ℝ] ℝ) (D X Y : A) (u v : ℝ)
    (h : ∀ p q : ℕ, 7 ≤ p ∨ 7 ≤ q → L (D * X^p * Y^q) = 0) :
    L (D * exp (u • X) * exp (v • Y)) =
      ∑ p ∈ Finset.range 7, coeff u p *
        ∑ q ∈ Finset.range 7, coeff v q * L (D * X^p * Y^q) := by
  rw [mul_right_comm, exp_single]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_right_comm D, exp_single L (D * X^p) Y v (fun q hq => h p q (.inr hq))]
  · intro p hp
    rw [mul_right_comm]
    exact exp_zero _ _ _ _ fun q => h p q (.inl hp)

theorem exp_three (L : A →L[ℝ] ℝ) (D X Y Z : A) (u v w : ℝ)
    (h : ∀ p q r : ℕ, 7 ≤ p ∨ 7 ≤ q ∨ 7 ≤ r → L (D * X^p * Y^q * Z^r) = 0) :
    L (D * exp (u • X) * exp (v • Y) * exp (w • Z)) =
      ∑ p ∈ Finset.range 7, coeff u p *
        ∑ q ∈ Finset.range 7, coeff v q *
          ∑ r ∈ Finset.range 7, coeff w r * L (D * X^p * Y^q * Z^r) := by
  rw [mul_right_comm D, mul_right_comm (D * exp (v • Y)), exp_single]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_right_comm (D * exp (v • Y)), mul_right_comm D,
      exp_two L (D * X^p) Y Z v w (fun q r hqr => h p q r (.inr hqr))]
  · intro p hp
    rw [mul_right_comm (D * exp (v • Y)), mul_right_comm D]
    apply exp_zero
    intro r
    rw [mul_right_comm (D * X^p)]
    apply exp_zero
    intro q
    rw [mul_right_comm (D * X^p)]
    exact h p q r (.inl hp)

end
end Gram979.Residue
