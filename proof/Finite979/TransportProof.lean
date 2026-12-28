/-
Exact transport from the published 227-column raw table.  The public O
lookup is upper-triangular, so both arguments are sorted before lookup.
-/
import Finite979.TransportRaw
import Finite979.ScoreProof
import Raw979.Values

namespace Finite979.Transport
open Distinct67.WPF
noncomputable section

def linear (r : Row) (f : ℕ → ℝ) : ℝ :=
  (r.map fun p => (p.1 : ℝ) / 400 * f p.2).sum

@[simp] theorem linear_nil (f : ℕ → ℝ) : linear [] f = 0 := by simp [linear]

theorem linear_cons (p : ℤ × ℕ) (r : Row) (f : ℕ → ℝ) :
    linear (p :: r) f = (p.1 : ℝ) / 400 * f p.2 + linear r f := by
  simp [linear]

theorem linear_zero (r : Row) : linear r (fun _ => 0) = 0 := by
  induction r with
  | nil => exact linear_nil _
  | cons p r ih => rw [linear_cons, ih, mul_zero, zero_add]

theorem linear_add (r : Row) (f g : ℕ → ℝ) :
    linear r (fun i => f i + g i) = linear r f + linear r g := by
  induction r with
  | nil => simp
  | cons p r ih =>
    rw [linear_cons, linear_cons p r f, linear_cons p r g, ih]
    ring

theorem linear_smul (r : Row) (c : ℝ) (f : ℕ → ℝ) :
    linear r (fun i => c * f i) = c * linear r f := by
  induction r with
  | nil => simp
  | cons p r ih =>
    rw [linear_cons, linear_cons p r f, ih]
    ring

theorem linear_comm (r s : Row) (f : ℕ → ℕ → ℝ) :
    linear r (fun i => linear s (f i)) = linear s (fun j => linear r (fun i => f i j)) := by
  induction r with
  | nil => simp only [linear_nil, linear_zero]
  | cons p r ih =>
    simp only [linear_cons, ih]
    rw [linear_add, linear_smul]

private theorem fast_eq {α : Type} (d : α) (r : List α) (i : ℕ) :
    atFast d r i = atD d r i := by
  induction r generalizing i with
  | nil => rfl
  | cons p r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem force_eq (n : ℕ) (f : ℕ → ℤ) : force n f = f n := by
  cases n <;> rfl

private theorem expand_real (z : ℤ × ℕ) : (expand z : ℝ) = (z.1 : ℝ) * 2 ^ z.2 := by
  change ((z.1 * ((2 ^ z.2 : ℕ) : ℤ) : ℤ) : ℝ) = _
  simp

private theorem oVal_eq (i j : ℕ) :
    Raw.oVal (min i j) (max i j) = (oInt i j : ℝ) / oD := by
  simp only [Raw.oVal, Raw.ev, Raw.oTab, oInt, force_eq, fast_eq, atD_eq, expand_real]
  rfl

private theorem lVal_eq (t i : ℕ) : Raw.lVal t i = (lInt t i : ℝ) / lD := by
  simp only [Raw.lVal, Raw.ev, Raw.lTab, lInt, force_eq, fast_eq, atD_eq, expand_real]
  rfl

private theorem linear_div (r : Row) (f : ℕ → ℤ) (D : ℝ) :
    linear r (fun i => (f i : ℝ) / D) = (lin r f : ℝ) / (400 * D) := by
  induction r with
  | nil =>
    rw [linear_nil]
    change 0 = ((0 : ℤ) : ℝ) / _
    simp
  | cons p r ih =>
    rw [linear_cons, ih, div_mul_div_comm, ← add_div]
    change _ = ((p.1 * f p.2 + lin r f : ℤ) : ℝ) / _
    rw [Int.cast_add, Int.cast_mul]

private theorem num_eq (D d : ℕ) (n q : ℤ) (hD : D ≠ 0) (hd : d ≠ 0)
    (h : (D : ℤ) * q = (d : ℤ) * n) : (n : ℝ) / D = (q : ℝ) / d := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  apply (div_eq_div_iff hD' hd').2
  rw [mul_comm, mul_comm (q : ℝ)]
  exact_mod_cast h.symm

theorem pair_of_check (a b : Fin 70) (h : checkPair a.val b.val = true) :
    O.real 70 a b = linear (row a) (fun i => linear (row b)
      (fun j => Raw.oVal (min i j) (max i j))) := by
  simp only [Table.real, Matrix.of_apply, oVal_eq, linear_div]
  unfold checkPair at h
  have hh := eq_of_beq h
  simp only [fast_eq, sym_eq] at hh
  have hr := num_eq O.den (oD * 400 * 400) _ _
    (by decide +kernel) (by decide +kernel) hh
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    show (oD : ℝ) * 400 * 400 = 400 * (400 * oD) by ring] at hr
  exact hr

theorem tap_of_check (t : Fin 15) (a : Fin 70) (h : checkTap t.val a.val = true) :
    B.real 22 70 (Fin.castLE (by decide) t) a =
      (invScale t.val : ℝ) * linear (row a) (Raw.lVal t.val) := by
  simp only [Rect.real, Matrix.of_apply, Fin.val_castLE, row]
  rw [show Raw.lVal t.val = fun i => (lInt t.val i : ℝ) / lD from funext (lVal_eq t.val),
    linear_div, ← mul_div_assoc, ← Int.cast_mul]
  unfold checkTap at h
  have hh := eq_of_beq h
  simp only [fast_eq] at hh
  change (invScale t.val * (B.den : ℤ)) * lin (atD [] rows a.val) (lInt t.val) =
    ((lD * 400 : ℕ) : ℤ) * B.numer t.val a.val at hh
  rw [mul_comm (invScale t.val), mul_assoc] at hh
  have hr := num_eq B.den (lD * 400) _ _
    (by decide +kernel) (by decide +kernel) hh
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (lD : ℝ)] at hr
  exact hr

end
end Finite979.Transport
