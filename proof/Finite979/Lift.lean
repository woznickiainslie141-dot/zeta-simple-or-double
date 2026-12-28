/-
Algebraic transport through arbitrary real commutative algebras, in particular
complex evaluations and the algebra of kernels used in the moment identities.
-/
import Finite979.Transport
import Finite979.LiftData

namespace Finite979.Transport
open Distinct67.WPF
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def linearA (r : Row) (f : ℕ → A) : A :=
  (r.map fun p => ((p.1 : ℝ) / 400) • f p.2).sum

@[simp] theorem linearA_nil (f : ℕ → A) : linearA [] f = 0 := by simp [linearA]

theorem linearA_cons (p : ℤ × ℕ) (r : Row) (f : ℕ → A) :
    linearA (p :: r) f = ((p.1 : ℝ)/400) • f p.2 + linearA r f := by
  simp [linearA]

def letter (z : ℕ → A) (i : ℕ) : A := if i = 0 then 1 else z (i-1)

def singleEval (z : ℕ → A) (r : Row) : A :=
  (r.map fun p => ((p.1 : ℝ) / 20) • letter z p.2).sum

theorem singleEval_cons (z : ℕ → A) (p : ℤ × ℕ) (r : Row) :
    singleEval z (p :: r) = ((p.1 : ℝ)/20) • letter z p.2 + singleEval z r := by
  simp [singleEval]

private def evalTerm (z : ℕ → A) (p : Term) : A :=
  ((p.1 : ℝ) / 400) • (letter z p.2.1 * letter z p.2.2)

private def evalTerms (z : ℕ → A) (r : List Term) : A :=
  (r.map (evalTerm z)).sum

private theorem evalTerms_cons (z : ℕ → A) (p : Term) (r : List Term) :
    evalTerms z (p :: r) = evalTerm z p + evalTerms z r := by simp [evalTerms]

private theorem evalTerms_append (z : ℕ → A) (r s : List Term) :
    evalTerms z (r ++ s) = evalTerms z r + evalTerms z s := by simp [evalTerms]

private theorem evalTerms_put (z : ℕ → A) (p : Term) (r : List Term) :
    evalTerms z (put p r) = evalTerm z p + evalTerms z r := by
  induction r with
  | nil => simp [put, evalTerms]
  | cons q r ih =>
    rw [put, evalTerms_cons]
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h, evalTerms_cons, ← add_assoc]
      simp only [evalTerm, Int.cast_add, add_div, add_smul, h]
    · rw [ite_eq_right h, evalTerms_cons, ih, add_left_comm]

private theorem evalTerms_collect (z : ℕ → A) (r : List Term) :
    evalTerms z (collect r) = evalTerms z r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change evalTerms z (put p (collect r)) = _
    rw [evalTerms_put, ih, evalTerms_cons]

private theorem evalTerms_zero (z : ℕ → A) (r : List Term)
    (h : r.all (fun p => decide (p.1 = 0)) = true) : evalTerms z r = 0 := by
  induction r with
  | nil => simp [evalTerms]
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalTerms_cons, ih h.2]
    simp [evalTerm, h.1]

private theorem evalTerm_mul (z : ℕ → A) (p q : ℤ × ℕ) :
    evalTerm z (term p q) = (((p.1 : ℝ)/20) • letter z p.2) *
        (((q.1 : ℝ)/20) • letter z q.2) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (p.1 : ℝ)/20 * ((q.1 : ℝ)/20) = ((p.1 * q.1 : ℤ) : ℝ) / 400 := by
    rw [Int.cast_mul]
    ring
  rw [h]
  rcases le_total p.2 q.2 with hp | hq
  · simp only [evalTerm, term, min_eq_left hp, max_eq_right hp]
  · simp only [evalTerm, term, min_eq_right hq, max_eq_left hq, mul_comm (letter z q.2)]

private theorem evalTerms_one (z : ℕ → A) (p : ℤ × ℕ) (s : Row) :
    evalTerms z (s.map (term p)) = (((p.1 : ℝ)/20) • letter z p.2) * singleEval z s := by
  induction s with
  | nil => simp [evalTerms, singleEval]
  | cons q s ih =>
    rw [List.map_cons, evalTerms_cons, evalTerm_mul, ih, singleEval_cons, mul_add]

private theorem evalTerms_cross (z : ℕ → A) (r s : Row) :
    evalTerms z (cross r s) = singleEval z r * singleEval z s := by
  induction r with
  | nil => simp [evalTerms, cross, singleEval]
  | cons p r ih =>
    change evalTerms z (s.map (term p) ++ cross r s) = _
    rw [evalTerms_append, evalTerms_one, ih, singleEval_cons, add_mul]

omit [Algebra ℝ A] in
private theorem letter_key (z : ℕ → A) (xs : List ℕ) (h : xs.length ≤ 2) :
    letter z (key xs).1 * letter z (key xs).2 = (xs.map z).prod := by
  match xs with
  | [] => simp [letter, key]
  | [_] => simp [letter, key]
  | [_, _] => simp [letter, key]
  | _ :: _ :: _ :: _ => simp at h

private theorem evalTerms_negateRaw (z : ℕ → A) (r : Row) (h : ∀ p ∈ r, p.2 < 227) :
    evalTerms z (r.map negateRaw) = -linearA r (fun i => ((Raw.word i).map z).prod) := by
  induction r with
  | nil => simp [evalTerms]
  | cons p r ih =>
    rw [List.map_cons, evalTerms_cons, ih (fun q hq => h q (List.mem_cons_of_mem p hq)),
      linearA_cons, neg_add]
    have hs : (Raw.word p.2).length ≤ 2 := raw_short ⟨p.2, h p (by simp)⟩
    simp only [evalTerm, negateRaw, letter_key z _ hs, Int.cast_neg, neg_div, neg_smul]

/-- The product of two transported letters equals the transported 70-word
coordinate, even for the two mesh cells that use the omitted ninth hat. -/
theorem product_eq (z : ℕ → A) (a : Fin 70) :
    singleEval z (singleRow (atD (0,0) Cert.words a.val).1) *
    singleEval z (singleRow (atD (0,0) Cert.words a.val).2) =
      linearA (row a) (fun i => ((Raw.word i).map z).prod) := by
  have h := evalTerms_zero z _ (terms_zero a)
  rw [evalTerms_collect] at h
  dsimp only [terms] at h
  rw [evalTerms_append, evalTerms_cross, evalTerms_negateRaw z _ (row_bound a),
    ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

end
end Finite979.Transport

#print axioms Finite979.Transport.product_eq
