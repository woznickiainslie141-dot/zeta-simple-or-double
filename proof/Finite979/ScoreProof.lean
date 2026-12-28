/-
A certificate for the completed-square score. The fixed rational fit is
checked directly. No use is made of an inverse matrix or a solver.
-/
import Finite979.Positive
import Finite979.ScoreRaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Finite979
noncomputable section

theorem atD_eq {α : Type} (x : α) (xs : List α) (i : ℕ) : atD x xs i = xs.getD i x := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem sym_eq (t : Table) (i j : ℕ) : sym t i j = t.numer i j := by
  simp only [sym, atD_eq]
  rfl

theorem isAll_of_true {f : ℕ → Bool} {n : ℕ} (h : isAll f n = true)
    (i : Fin n) : f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change (isAll f n && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hi : i.val = n
    · rw [hi]
      exact h.2
    · exact ih h.1 ⟨i.val, by omega⟩

theorem sumN_real (f : ℕ → ℤ) (n : ℕ) :
    (sumN f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero =>
    change ((0 : ℤ) : ℝ) = _
    simp
  | succ n ih =>
    change ((sumN f n + f n : ℤ) : ℝ) = _
    rw [Int.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

def Rect.real (T : Rect) (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (T.numer i.val j.val : ℝ) / (T.den : ℝ)

def score {n k : ℕ} (z w o : Matrix (Fin n) (Fin n) ℝ) (h : Matrix (Fin k) (Fin k) ℝ)
    (b x : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  (∑ a, ∑ d, z a d * ∑ i, x i a * (2 * b i d - ∑ j, h i j * x j d)) -
    ∑ a, ∑ d, w a d * o a d

private theorem sum_div_real {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ℝ) :
    (∑ i, a i) / b = ∑ i, a i / b := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
theorem cost_eq (n : ℕ) (w o : Table) :
    (∑ a, ∑ d, w.real n a d * o.real n a d) =
      (sumPart (costRow n w o) 0 n : ℝ) / ((w.den : ℝ) * o.den) := by
  simp only [sumPart, Nat.add_zero, costRow, sumN_real, ← sum_div_real, Int.cast_mul,
    sym_eq, Table.real, Matrix.of_apply, div_mul_div_comm]

theorem residual_eq {n k : ℕ} (h : Table) (b x : Rect)
    (hh : h.den ≠ 0) (hx : x.den ≠ 0) (hb : b.den ≠ 0)
    (i : Fin k) (d : Fin n) :
    2 * b.real k n i d - (∑ j, h.real k i j * x.real k n j d) =
      ((residual k h b x i.val d.val : ℤ) : ℝ) / ((h.den : ℝ) * x.den * b.den) := by
  have hh' : (h.den : ℝ) ≠ 0 := by exact_mod_cast hh
  have hx' : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [Table.real, Rect.real, Matrix.of_apply, div_mul_div_comm, ← sum_div_real,
    residual, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
    sumN_real, sym_eq]
  field_simp
  ring

theorem gain_eq {n k : ℕ} (z h : Table) (b x : Rect) (r : List (List ℤ))
    (hh : h.den ≠ 0) (hx : x.den ≠ 0) (hb : b.den ≠ 0)
    (hr : allPart (checkColumn k h b x r) 0 n = true) :
    (∑ a, ∑ d, z.real n a d *
       ∑ i, x.real k n i a * (2 * b.real k n i d - ∑ j, h.real k i j * x.real k n j d)) =
       (sumPart (gainRow n z x r) 0 n : ℝ) /
        ((z.den : ℝ) * (x.den * ((h.den : ℝ) * x.den * b.den))) := by
  have hc : ∀ a : Fin n, (x.cols.getD a.val []).length ≤ k ∧
      ∀ i : Fin k, (r.getD a.val []).getD i.val 0 = residual k h b x i.val a.val := by
    intro a
    have hcol : checkColumn k h b x r a.val = true :=
      isAll_of_true (f := checkColumn k h b x r) hr a
    simp only [checkColumn, Bool.and_eq_true, Nat.ble_eq, atD_eq] at hcol
    exact ⟨hcol.1, fun i => eq_of_beq (isAll_of_true hcol.2 i)⟩
  simp only [sumPart, Nat.add_zero, gainRow, sumN_real, sum_div_real, Int.cast_mul, sym_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← div_mul_div_comm, atD_eq, atD_eq, dot_eq_sum (hc a).1]
  refine congrArg (fun t => z.real n a d * t) ?_
  rw [sum_div_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hc d).2 i, ← div_mul_div_comm, residual_eq h b x hh hx hb]
  simp only [Rect.real, Matrix.of_apply, Rect.numer, atD_eq]

end
end Finite979
