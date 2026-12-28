/-
Positive definiteness by an integer Gram approximation with an exact error bound.
No floating-point calculation, linear algebra package or numerical factorisation
is in the trusted proof. The checker accepts rectangular, zero-padded factors.
-/
import Finite979.RawProof
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Finite979
noncomputable section
open Matrix
open scoped BigOperators

def Table.real (T : Table) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (T.numer i.val j.val : ℝ) / (T.den : ℝ)

/-- Adapter in contexts that determine the dimension. -/
abbrev Table.mat (T : Table) {n : ℕ} : Matrix (Fin n) (Fin n) ℝ := T.real n

theorem dot_eq_sum {k : ℕ} {x y : List ℤ} (hx : x.length ≤ k) :
    (dot x y : ℝ) =
      ∑ a : Fin k, (x.getD a.val 0 : ℝ) * (y.getD a.val 0 : ℝ) := by
  induction k generalizing x y with
  | zero =>
    cases x with
    | nil => simp [dot]
    | cons _ _ => simp at hx
  | succ k ih =>
    cases x with
    | nil => simp [dot]
    | cons a x =>
      cases y with
      | nil => simp [dot]
      | cons b y =>
        change ((a * b + dot x y : ℤ) : ℝ) = _
        rw [Fin.sum_univ_succ, Int.cast_add, Int.cast_mul, ih (Nat.le_of_succ_le_succ hx)]
        rfl

theorem dot_gram_psd {n : ℕ} (rows : Fin n → List ℤ) :
    (Matrix.of fun i j => (dot (rows i) (rows j) : ℝ)).PosSemidef := by
  let k := ∑ i, (rows i).length
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => ((rows i).getD a.val 0 : ℝ)
  have h : ∀ i, (rows i).length ≤ k := fun i =>
    Finset.single_le_sum (f := fun j => (rows j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have eq : (Matrix.of fun i j => (dot (rows i) (rows j) : ℝ)) = B * Bᴴ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, B]
    exact dot_eq_sum (h i)
  rw [eq]
  exact Matrix.posSemidef_self_mul_conjTranspose B

private theorem entry_lower {z e : ℝ} (h : |z| ≤ e) (x y : ℝ) :
    - (e / 2 * (x * x + y * y)) ≤ x * (z * y) := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have h₂ := mul_nonneg ((abs_nonneg z).trans h) (sq_nonneg (|x| - |y|))
  have h₃ := neg_abs_le (x * (z * y))
  rw [sub_sq, sq_abs, sq_abs] at h₂
  simp only [abs_mul] at h₃
  linarith

theorem residual_lower {n : ℕ} {e : ℝ} (E : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, |E i j| ≤ e) (x : Fin n → ℝ) :
    - (n * e * ∑ i, x i * x i) ≤ ∑ i, ∑ j, x i * (E i j * x j) := by
  calc
    _ = ∑ i, ∑ j, - (e / 2 * (x i * x i + x j * x j)) := by
      simp only [mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => entry_lower (h i j) _ _

/-- The analytic part of the test. An exact Gram representation of a nearby
matrix suffices when the residual is bounded by the diagonal margin. -/
theorem posDef_of_approximation {n : ℕ} {s e : ℝ} {A G : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hG : G.PosSemidef) (he : 0 ≤ e) (hse : n * e < s)
    (hb : ∀ i j, |s * (A i j - if i = j then 1 else 0) - G i j| ≤ e) :
    A.PosDef := by
  let E : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => s * (A i j - if i = j then 1 else 0) - G i j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA ?_
  intro x hx
  have h₁ := residual_lower E hb x
  have h₂ := hG.dotProduct_mulVec_nonneg x
  have h₃ : 0 < (s - n * e) * (∑ i, x i * x i) := by
    apply mul_pos (sub_pos.mpr hse)
    simpa only [dotProduct, star_trivial] using (Matrix.dotProduct_star_self_pos_iff.mpr hx)
  have heq : s * (∑ i, ∑ j, x i * (A i j * x j)) =
      (∑ i, ∑ j, x i * (G i j * x j)) +
      (∑ i, ∑ j, x i * (E i j * x j)) + s * (∑ i, x i * x i) := by
    have hdiag : s * (∑ i, x i * x i) =
        ∑ i, ∑ j, if i = j then s * (x i * x i) else 0 := by simp [Finset.mul_sum]
    rw [hdiag]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp only [E, Matrix.of_apply, ite_true]
      ring
    · simp only [E, Matrix.of_apply, ite_eq_right h]
      ring
  have hs : 0 < s := (mul_nonneg (Nat.cast_nonneg _) he).trans_lt hse
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h₂ ⊢
  exact pos_of_mul_pos_right (by linarith only [h₁, h₂, h₃, heq] : 0 < s * _) hs.le

theorem posDef_of_check {T : Table} {n s e : ℕ} {xs : List (List ℤ)}
    (h : check T n s e xs = true) : (T.real n).PosDef := by
  obtain ⟨hd, hs, hb⟩ := check_correct h
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (T.numer i.val j.val : ℝ)
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Table.numer,
      min_comm j.val i.val, max_comm j.val i.val]
  have hpos : A.PosDef := by
    apply posDef_of_approximation (s := (s : ℝ)) hA (dot_gram_psd fun i => xs.getD i.val [])
      (Nat.cast_nonneg e) (by exact_mod_cast hs)
    intro i j
    have hij := Nat.cast_le (α := ℝ) |>.mpr (hb i j)
    simpa only [A, Matrix.of_apply, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using hij
  have hden : 0 < (T.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hEq : T.real n = (T.den : ℝ)⁻¹ • A := by
    ext i j
    simp [Table.real, A, div_eq_mul_inv, mul_comm]
  rw [hEq]
  exact hpos.smul (inv_pos.mpr hden)

end
end Finite979
