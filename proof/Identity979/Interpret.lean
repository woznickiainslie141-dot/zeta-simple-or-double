import Identity979.Sound
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Finite979.Cert
noncomputable section
set_option maxHeartbeats 1000000

def prod (z : ℕ → ℂ) (a : Row) := z a.1 * z a.2
def pair (x y : ℂ) : ℝ := (x * star y).re

theorem pair_comm (x y : ℂ) : pair x y = pair y x := by
  simp only [pair, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def eval (z : ℕ → ℂ) (x : ℕ) : ℝ :=
  pair (prod z x.unpair.1.unpair) (prod z x.unpair.2.unpair)

theorem code_eq (i j : ℕ) :
    (code i j).unpair = if i < j then (j,i) else (i,j) := by
  unfold code
  split
  · rename_i h
    have e : Nat.pair j i = j*j+j+i := by
      rw [Nat.pair, ite_eq_right (by omega)]
    rw [← e, Nat.unpair_pair]
  · rename_i h
    have e : Nat.pair i j = i*i+i+j := by rw [Nat.pair, ite_eq_right h]
    rw [← e, Nat.unpair_pair]

theorem prod_eq (z : ℕ → ℂ) (i j : ℕ) :
    prod z (code i j).unpair = z i * z j := by
  rw [code_eq]
  split
  · exact mul_comm _ _
  · rfl

theorem weight_atom (z : ℕ → ℂ) (i j k l : ℕ) (c : ℤ) :
    weight (eval z) (atom i j k l c) = (c : ℝ) * pair (z i * z j) (z k * z l) := by
  simp only [weight, eval, atom, code_eq (code i j) (code k l)]
  split <;> simp only [prod_eq]
  rw [pair_comm]

theorem realizes_word (z : ℕ → ℂ) (s : ℤ) :
    Realizes (eval z) 1 1 (word s) (fun a b => (s : ℝ) * pair (prod z a) (prod z b)) := by
  intro a b c
  simp only [Finset.sum_range_one, word, weight_atom, Nat.cast_one, prod]
  change (((s * c : ℤ) : ℝ) * _) = _
  rw [Int.cast_mul]
  ring

def part (z : ℕ → ℂ) (s : ℤ) (a : Row) : ℝ :=
  let w := z a.1 * star (z a.2)
  if s = 1 then w.re else w.im

theorem realizes_iv (z : ℕ → ℂ) {s : ℤ} (h : s = 1 ∨ s = -1) :
    Realizes (eval z) 2 2 (iv s) (fun a b => part z s a * part z s b) := by
  intro a b c
  rcases h with h | h <;> subst s <;>
    norm_num [iv, Finset.sum_range_succ, weight_atom, part, pair, Complex.star_def,
      Complex.mul_re, Complex.mul_im, show Int.mul = (· * ·) from rfl] <;> ring

def boxKernel (z : ℕ → ℂ) (a b : ℕ) : ℂ :=
  (if a = b then 7 else -3) / 100 -
  (if b ≤ a then z (7+(a-b)) else 0) -
  (if a ≤ b then star (z (7+(b-a))) else 0)

def boxTerm (z : ℕ → ℂ) (a b : Row) : ℝ :=
  (boxKernel z a.1 b.1 * z a.2 * star (z b.2)).re

def refTerm (z : ℕ → ℂ) (s : ℤ) (a b : Row) : ℝ :=
  boxTerm z a b + (s : ℝ) * pair (z a.2 * z b.2) (-3/100 - z (7+(9-a.1-b.1)))

theorem realizes_box (z : ℕ → ℂ) (hz : z 0 = 1) :
    Realizes (eval z) 3 100 box (boxTerm z) := by
  intro a b c
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · norm_num [box, Finset.sum_range_succ, weight_atom, boxTerm, boxKernel,
      show Int.mul = (· * ·) from rfl, hz, h.ne, h.le, not_le.mpr h,
      pair, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    ring
  · norm_num [box, Finset.sum_range_succ, weight_atom, boxTerm, boxKernel,
      show Int.mul = (· * ·) from rfl, hz, h, pair, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    ring
  · norm_num [box, Finset.sum_range_succ, weight_atom, boxTerm, boxKernel,
      show Int.mul = (· * ·) from rfl, hz, h.ne.symm, h.le, not_le.mpr h,
      pair, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    ring

theorem realizes_reflect (z : ℕ → ℂ) (hz : z 0 = 1) (s : ℤ) :
    Realizes (eval z) 5 100 (reflect s) (refTerm z s) := by
  intro a b c
  have h := realizes_box z hz a b c
  rw [show 5 = 3+2 from rfl, Finset.sum_range_add]
  rw [Finset.sum_congr (s₁ := Finset.range 3) rfl
    (g := fun r => weight (eval z) (box a b c r)) (by
      intro r hr
      rw [reflect, ite_eq_left (Finset.mem_range.mp hr)])]
  rw [h]
  norm_num [Finset.sum_range_succ, reflect, weight_atom, refTerm, show Int.mul = (· * ·) from rfl,
    hz, pair, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  ring

end
end Finite979.Cert
