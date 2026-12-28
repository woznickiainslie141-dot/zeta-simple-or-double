/- Pullback of a real quadratic form. The four-sum interchange and
   congruence argument adapt Distinct67.WPE.Reduce, Kristian Muri Knausgård,
   STVA217, 25 December 2026. See NOTICE for source and license.
   SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Finite979.Cert
noncomputable section
open scoped Matrix
variable {α β : Type} [Fintype α] [Fintype β]

def dotForm (A : Matrix α α ℝ) (B : α → α → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

def pull (A : Matrix α α ℝ) (E : Matrix α β ℝ) := Eᵀ * A * E

theorem pull_psd {A : Matrix α α ℝ} (h : A.PosSemidef) (E : Matrix α β ℝ) :
    (pull A E).PosSemidef := by
  have hE := h.conjTranspose_mul_mul_same E
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hE

theorem dotForm_add (A B : Matrix α α ℝ) (F : α → α → ℝ) :
    dotForm (A+B) F = dotForm A F + dotForm B F := by
  simp only [dotForm, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotForm_smul (c : ℝ) (A : Matrix α α ℝ) (F : α → α → ℝ) :
    dotForm (c • A) F = c * dotForm A F := by
  simp only [dotForm, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dotForm_pull (A : Matrix α α ℝ) (E : Matrix α β ℝ) (F : β → β → ℝ) :
    dotForm (pull A E) F =
    dotForm A (fun i j => ∑ p, ∑ q, E i p * (E j q * F p q)) := by
  have he : ∀ p q, pull A E p q = ∑ i, ∑ j, E i p * A i j * E j q := by
    intro p q
    simp only [pull, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [dotForm, he, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  ring

variable [DecidableEq β]

def pick (u : α → β) : Matrix α β ℝ :=
  Matrix.of fun i p => if p = u i then 1 else 0

theorem pick_sum (u : α → β) (i : α) (f : β → ℝ) :
    (∑ p, pick u i p * f p) = f (u i) := by
  simp [pick, ite_mul]

def double (u v : α → β) (s : ℝ) : Matrix α β ℝ := pick u + s • pick v

theorem double_sum (u v : α → β) (s : ℝ) (i : α) (f : β → ℝ) :
    (∑ p, double u v s i p * f p) = f (u i) + s * f (v i) := by
  simp only [double, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [pick_sum, pick_sum]

theorem pick_pull (A : Matrix α α ℝ) (u : α → β) (F : β → β → ℝ) :
    dotForm (pull A (pick u)) F = dotForm A (fun i j => F (u i) (u j)) := by
  rw [dotForm_pull]
  congr 1
  funext i j
  simp only [← Finset.mul_sum, pick_sum]

theorem double_pull (A : Matrix α α ℝ) (u v : α → β) (s : ℝ)
    (F : β → β → ℝ) :
    dotForm (pull A (double u v s)) F =
      dotForm A (fun i j => F (u i) (u j) + s * F (u i) (v j) +
          s * (F (v i) (u j) + s * F (v i) (v j))) := by
  rw [dotForm_pull]
  congr 1
  funext i j
  simp only [← Finset.mul_sum, double_sum]

end
end Finite979.Cert
