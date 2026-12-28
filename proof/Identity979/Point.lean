import Identity979.Interpret
import Identity979.GoodCheck
import Identity979.GoodMask
import Identity979.BadCheck
import Identity979.BadMask
import Finite979.Tables
import Finite979.ScoreProof

namespace Finite979.Cert
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def v (z : ℕ → ℂ) (i : Fin 70) : ℂ := prod z (atD (0,0) words i.val)
def Q (z : ℕ → ℂ) : ℝ :=
  bilinear 75 full Lfull (boxTerm z) +
  bilinear 50 half Lp (refTerm z 1) + bilinear 50 half Lm (refTerm z (-1))

def form {n : ℕ} (T : Table) (w : Fin n → ℂ) : ℝ :=
  ∑ i, ∑ j, T.real n i j * (star (w i) * w j).re

theorem form_nonneg {n : ℕ} {T : Table} (hp : (T.real n).PosSemidef) (w : Fin n → ℂ) :
    0 ≤ form T w := by
  have h1 := hp.dotProduct_mulVec_nonneg (fun i => (w i).re)
  have h2 := hp.dotProduct_mulVec_nonneg (fun i => (w i).im)
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1 h2
  refine (add_nonneg h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem quad_nonneg {n : ℕ} {T : Table} (hp : (T.real n).PosSemidef) (inds : List Row)
    (g : Row → ℝ) : 0 ≤ bilinear n inds T (fun a b => g a * g b) := by
  have h := hp.dotProduct_mulVec_nonneg (fun i => g (atD (0,0) inds i.val))
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sym_eq T]
  simp only [Table.real, Matrix.of_apply]
  ring

theorem value_word (T : Table) (h : valid T 1 = true) (z : ℕ → ℂ) (s : ℤ) :
    value (eval z) (rows 70 words T 1 1 (word s)) =
      (unit : ℝ) * ((s : ℝ) * form T (v z)) := by
  rw [value_rows h (realizes_word z s), form, bilinear]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Table.real, Matrix.of_apply, v, pair]
  rw [sym_eq]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem value_iv {n : ℕ} (inds : List Row) (T : Table) (h : valid T 2 = true)
    (hp : (T.real n).PosSemidef) (z : ℕ → ℂ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    0 ≤ value (eval z) (rows n inds T 2 2 (iv s)) := by
  rw [value_rows h (realizes_iv z hs)]
  exact mul_nonneg (Nat.cast_nonneg _) (quad_nonneg hp inds (part z s))

theorem value_one (z : ℕ → ℂ) (hz : z 0 = 1) :
    value (eval z) one = -(unit : ℝ) := by
  rw [value, one]
  simp only [Finset.sum_range_one, weight_atom, hz, pair]
  change (((-((unit : Nat) : ℤ)) : ℤ) : ℝ) * _ = _
  simp

theorem unit_pos : 0 < (unit : ℝ) := by exact_mod_cast (by decide : 0 < unit)

theorem good_ineq (z : ℕ → ℂ) (hz : z 0 = 1) :
    form Z (v z) - form Omega (v z) ≤ 1 := by
  have he := sound (eval z) goodCovers goodOK
  have hR := value_iv words R0 (by decide +kernel) R0_posDef.posSemidef z (Or.inl rfl)
  have hI := value_iv odds I0 (by decide +kernel) I0_posDef.posSemidef z (Or.inr rfl)
  simp only [good, value_join, value_one z hz, value_word Z (by decide +kernel),
    value_word Omega (by decide +kernel), Int.cast_neg, Int.cast_one, one_mul, neg_mul] at he
  apply le_of_mul_le_mul_left _ unit_pos
  rw [mul_sub, mul_one]
  linarith only [he, hR, hI]

theorem bad_ineq (z : ℕ → ℂ) (hz : z 0 = 1) :
    0 ≤ form Omega (v z) - Q z := by
  have he := sound (eval z) badCovers badOK
  have hR := value_iv words R2 (by decide +kernel) R2_posDef.posSemidef z (Or.inl rfl)
  have hI := value_iv odds I2 (by decide +kernel) I2_posDef.posSemidef z (Or.inr rfl)
  have hZ := mul_nonneg unit_pos.le (form_nonneg Zbad_posDef.posSemidef (v z))
  simp only [bad, value_join, value_word Zbad (by decide +kernel),
    value_word Omega (by decide +kernel), Int.cast_neg, Int.cast_one, one_mul, neg_mul,
    value_rows (T := Lfull) (by decide +kernel) (realizes_box z hz),
    value_rows (T := Lp) (by decide +kernel) (realizes_reflect z hz 1),
    value_rows (T := Lm) (by decide +kernel) (realizes_reflect z hz (-1))] at he
  apply le_of_mul_le_mul_left _ unit_pos
  rw [Q, mul_zero, mul_sub, mul_add, mul_add]
  linarith only [he, hR, hI, hZ]

end
end Finite979.Cert
