import Identity979.Point
import Identity979.Embed

namespace Finite979.Cert
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/- Reflection of the last five equal-width intervals. -/
abbrev Var := Bool × Fin 17
abbrev Slot := Fin 10 × Var
def xx (z : ℕ → ℂ) (i : Var) : ℂ := if i.1 then star (z i.2.val) else z i.2.val
def slot (a : Row) : Slot :=
  (⟨a.1 % 10, by omega⟩, false, ⟨a.2 % 17, by omega⟩)
def rev (a : Row) : Slot :=
  (⟨(9-a.1) % 10, by omega⟩, true, ⟨a.2 % 17, by omega⟩)
def lrow (i : Fin 75) : Row := atD (0,0) full i.val
def hrow (i : Fin 50) : Row := atD (0,0) half i.val

theorem lrow_ok (i : Fin 75) : (lrow i).1 < 10 ∧ (lrow i).2 < 17 := by
  exact (by decide +kernel : ∀ i : Fin 75, (lrow i).1 < 10 ∧ (lrow i).2 < 17) i
theorem hrow_ok (i : Fin 50) : (hrow i).1 < 5 ∧ (hrow i).2 < 17 := by
  exact (by decide +kernel : ∀ i : Fin 50, (hrow i).1 < 5 ∧ (hrow i).2 < 17) i

def bForm (z : ℕ → ℂ) (p q : Slot) : ℝ :=
  (boxKernel z p.1.val q.1.val * xx z p.2 * star (xx z q.2)).re

theorem left_entry (z : ℕ → ℂ) {a b : Row} (ha : a.1 < 10 ∧ a.2 < 17)
    (hb : b.1 < 10 ∧ b.2 < 17) :
    bForm z (slot a) (slot b) = boxTerm z a b := by
  simp [bForm, slot, xx, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1,
    Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2, boxTerm]

theorem flip_kernel (z : ℕ → ℂ) (a b : ℕ) (ha : a < 10) (hb : b < 10) :
    boxKernel z (9-a) (9-b) = star (boxKernel z a b) := by
  have e : (9-a=9-b) ↔ a=b := by omega
  have f : (9-a≤9-b) ↔ b≤a := by omega
  have g : (9-b≤9-a) ↔ a≤b := by omega
  simp only [boxKernel, e, f, g, show 9-a-(9-b) = b-a by omega, show 9-b-(9-a) = a-b by omega]
  split_ifs <;> simp only [star_sub, star_div₀, star_neg, star_ofNat,
      star_star, star_zero] <;> ring

theorem flip_entry (z : ℕ → ℂ) {a b : Row} (ha : a.1 < 5 ∧ a.2 < 17)
    (hb : b.1 < 5 ∧ b.2 < 17) :
    bForm z (rev a) (rev b) = boxTerm z a b := by
  simp only [bForm, rev, xx, ↓reduceIte, Nat.mod_eq_of_lt (show 9-a.1 < 10 by omega),
    Nat.mod_eq_of_lt (show 9-b.1 < 10 by omega), Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2,
    flip_kernel z a.1 b.1 (by omega) (by omega), boxTerm]
  rw [← star_mul', ← star_mul', Complex.star_def, Complex.conj_re]

theorem cross_entry (z : ℕ → ℂ) {a b : Row} (ha : a.1 < 5 ∧ a.2 < 17)
    (hb : b.1 < 5 ∧ b.2 < 17) :
    bForm z (slot a) (rev b) =
    pair (z a.2 * z b.2) (-3/100 - z (7+(9-a.1-b.1))) := by
  have hlt : a.1 < 9-b.1 := by omega
  simp only [bForm, slot, rev, xx, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt (show a.1 < 10 by omega), Nat.mod_eq_of_lt (show 9-b.1 < 10 by omega),
    Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2, boxKernel, hlt.ne, hlt.le,
    hlt.not_ge, show 9-b.1-a.1 = 9-a.1-b.1 by omega, star_star, sub_zero, pair]
  simp [Complex.star_def]
  ring

theorem cross_rev (z : ℕ → ℂ) {a b : Row} (ha : a.1 < 5 ∧ a.2 < 17)
    (hb : b.1 < 5 ∧ b.2 < 17) :
    bForm z (rev a) (slot b) =
    pair (z a.2 * z b.2) (-3/100 - z (7+(9-a.1-b.1))) := by
  have hlt : b.1 < 9-a.1 := by omega
  simp only [bForm, slot, rev, xx, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt (show b.1 < 10 by omega), Nat.mod_eq_of_lt (show 9-a.1 < 10 by omega),
    Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2, boxKernel, hlt.ne.symm, hlt.le, hlt.not_ge, sub_zero]
  rw [pair_comm]
  unfold pair
  rw [star_mul', ← mul_assoc]

def halfMat (T : Table) (s : ℝ) : Matrix Slot Slot ℝ :=
  (1/2 : ℝ) • pull (T.real 50) (double (slot ∘ hrow) (rev ∘ hrow) s)

def localMat : Matrix Slot Slot ℝ :=
  pull (Lfull.real 75) (pick (slot ∘ lrow)) + halfMat Lp 1 + halfMat Lm (-1)

theorem halfMat_psd {T : Table} (h : (T.real 50).PosSemidef) (s : ℝ) :
    (halfMat T s).PosSemidef := by
  exact (pull_psd h _).smul (show (0 : ℝ) ≤ 1/2 by norm_num)

theorem localMat_psd : localMat.PosSemidef :=
  ((pull_psd Lfull_posDef.posSemidef _).add (halfMat_psd Lp_posDef.posSemidef 1)).add
    (halfMat_psd Lm_posDef.posSemidef (-1))

theorem halfMat_eq (T : Table) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℕ → ℂ) :
    dotForm (halfMat T s) (bForm z) = bilinear 50 half T (refTerm z s) := by
  rw [halfMat, dotForm_smul, double_pull, dotForm, bilinear]
  simp only [Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ha := hrow_ok i
  have hb := hrow_ok j
  rw [left_entry z ⟨by omega,ha.2⟩ ⟨by omega,hb.2⟩, flip_entry z ha hb, cross_entry z ha hb,
    cross_rev z ha hb, sym_eq]
  change 1 / 2 * (T.real 50 i j * _) = T.real 50 i j * refTerm z s (hrow i) (hrow j)
  rcases hs with hs|hs <;> subst s <;> simp only [refTerm, Int.cast_one, Int.cast_neg] <;> ring

theorem boxMat_eq (z : ℕ → ℂ) : dotForm localMat (bForm z) = Q z := by
  have hp := halfMat_eq Lp (s := 1) (Or.inl rfl) z
  have hm := halfMat_eq Lm (s := -1) (Or.inr rfl) z
  simp only [Int.cast_one, Int.cast_neg] at hp hm
  rw [localMat, dotForm_add, dotForm_add, hp, hm, pick_pull, Q]
  have e : dotForm (Lfull.real 75) (fun i j => bForm z (slot (lrow i)) (slot (lrow j))) =
      bilinear 75 full Lfull (boxTerm z) := by
    unfold dotForm bilinear
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [left_entry z (lrow_ok i) (lrow_ok j), sym_eq]
    rfl
  rw [show slot ∘ lrow = fun i => slot (lrow i) from rfl, e]

end
end Finite979.Cert
