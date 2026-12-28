/- Second derivative mixed coefficients. Modified from the exact
   evaluation scheme in Knausgård's STVA217. See NOTICE.
   SPDX-License-Identifier: Apache-2.0 -/
import Identity979.IntegralEval
noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


open private applyPcs applyPcs_cons evalPoly evalPoly_zero_of_ge applySpec from Raw979.DetG
open private evalPoly_borel_lin evalPoly_borel_pshift_lin from Raw979.DetG

def toSpecTen (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : List (ℚ × ℕ × ℚ) :=
  List.rec (motive := fun _ => List (ℚ × ℕ × ℚ)) []
    (fun x _ ih => ((x.1 : ℚ) / 10, x.2.1, sc * (x.2.2 : ℚ)) :: ih) sp
def hatTenSpec (m : ℕ) : List (ℕ × ℕ × ℤ) :=
  Nat.casesOn m [(0, 0, 1), (0, 1, -10), (1, 1, 10)] fun m' =>
    Nat.casesOn m' [(0, 1, 10), (1, 1, -20), (2, 1, 10)] fun k =>
      [(k + 1, 1, 10), (k + 2, 1, -20), (k + 3, 1, 10)]
theorem nonneg_hatTen (m : ℕ) : ∀ z ∈ hatTen m, (0 : ℚ) ≤ z.1 := by
  have h10 : (0 : ℚ) ≤ 10 := by decide +kernel
  cases m with
  | zero =>
    intro z hz; change z ∈ [(1 / 10, [1, -10])] at hz
    simp only [List.mem_singleton] at hz; subst hz; decide +kernel
  | succ m' =>
    cases m' with
    | zero =>
      intro z hz; change z ∈ [(1 / 10, [-2, 20]), (2 / 10, [2, -10])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide +kernel
    | succ k =>
      intro z hz
      change z ∈ [((((k + 2 : ℕ) : ℚ) - 1) / 10, [((k + 2 : ℕ) : ℚ) - 1, -10]),
        (((k + 2 : ℕ) : ℚ) / 10, [-2 * ((k + 2 : ℕ) : ℚ), 20]),
        ((((k + 2 : ℕ) : ℚ) + 1) / 10, [((k + 2 : ℕ) : ℚ) + 1, -10])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine div_nonneg ?_ h10
        rw [Nat.cast_succ, add_sub_cancel_right]; exact Nat.cast_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _) h10
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel)) h10
theorem hasSpec_hatTen (m : ℕ) : HasSpec (hatTen m) (toSpecTen 1 (hatTenSpec m)) := by
  intro a n F _ hF
  have hzero : ∀ (l : List (ℚ × List ℚ)), (∀ x ∈ l, (0 : ℚ) ≤ x.1) → 1 / 2 ≤ a →
      applyPcs l a n (evalPoly F) = 0 := by
    intro l hl ha
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, evalPoly_zero_of_ge F hF ha,
        evalPoly_zero_of_ge F hF (le_add_of_le_of_nonneg ha (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      simp
  unfold applySpec
  split_ifs with hlt
  · cases m with
    | zero =>
      change (evalPoly F a n (borel [1, -10]) - evalPoly F (a + 1 / 10) n (borel (pshift [1, -10] (1 / 10))) + 0) =
        1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 10) (n + 0) +
          (1 * ((-10 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 10) (n + 1) +
            (1 * ((10 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 10) (n + 1) + 0))
      rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin]
      simp; ring
    | succ m' =>
      cases m' with
      | zero =>
        change (evalPoly F a n (borel [-2, 20]) - evalPoly F (a + 1 / 10) n (borel (pshift [-2, 20] (1 / 10)))) +
          ((evalPoly F a n (borel [2, -10]) - evalPoly F (a + 2 / 10) n (borel (pshift [2, -10] (2 / 10)))) + 0) =
          1 * ((10 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 10) (n + 1) +
            (1 * ((-20 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 10) (n + 1) +
              (1 * ((10 : ℤ) : ℚ) * F (a + ((2 : ℕ) : ℚ) / 10) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        simp; ring
      | succ k =>
        change (evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) - 1, -10]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) - 1) / 10) n (borel (pshift [((k + 2 : ℕ) : ℚ) - 1, -10] ((((k + 2 : ℕ) : ℚ) - 1) / 10)))) +
          ((evalPoly F a n (borel [-2 * ((k + 2 : ℕ) : ℚ), 20]) -
            evalPoly F (a + ((k + 2 : ℕ) : ℚ) / 10) n (borel (pshift [-2 * ((k + 2 : ℕ) : ℚ), 20] (((k + 2 : ℕ) : ℚ) / 10)))) +
          ((evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) + 1, -10]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) + 1) / 10) n (borel (pshift [((k + 2 : ℕ) : ℚ) + 1, -10] ((((k + 2 : ℕ) : ℚ) + 1) / 10)))) + 0)) =
          1 * ((10 : ℤ) : ℚ) * F (a + ((k + 1 : ℕ) : ℚ) / 10) (n + 1) +
            (1 * ((-20 : ℤ) : ℚ) * F (a + ((k + 2 : ℕ) : ℚ) / 10) (n + 1) +
              (1 * ((10 : ℤ) : ℚ) * F (a + ((k + 3 : ℕ) : ℚ) / 10) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin,
          evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        have hk1 : (((k + 2 : ℕ) : ℚ) - 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
        have hk3 : (((k + 2 : ℕ) : ℚ) + 1) = ((k + 3 : ℕ) : ℚ) := by push_cast; ring
        rw [hk1, hk3]
        set x1 : ℚ := ((k + 1 : ℕ) : ℚ)
        set x2 : ℚ := ((k + 2 : ℕ) : ℚ)
        set x3 : ℚ := ((k + 3 : ℕ) : ℚ)
        have hsum : x1 + (-2 * x2) + x3 = 0 := by simp [x1, x2, x3]; ring
        have h1 : x1 + (-10) * (x1 / 10) = 0 := by ring
        have h2 : -2 * x2 + 20 * (x2 / 10) = 0 := by ring
        have h3 : x3 + (-10) * (x3 / 10) = 0 := by ring
        rw [h1, h2, h3]
        simp only [zero_mul, zero_add, add_zero, one_mul, Int.cast_ofNat, Int.cast_neg]
        calc (x1 * F a n + (-10) * F a (n + 1) - (-10) * F (a + x1 / 10) (n + 1)) +
              ((-2 * x2 * F a n + 20 * F a (n + 1) - 20 * F (a + x2 / 10) (n + 1)) +
              (x3 * F a n + (-10) * F a (n + 1) - (-10) * F (a + x3 / 10) (n + 1)))
            = (x1 + (-2 * x2) + x3) * F a n +
                (10 * F (a + x1 / 10) (n + 1) + (-20 * F (a + x2 / 10) (n + 1) + 10 * F (a + x3 / 10) (n + 1))) := by ring
          _ = _ := by rw [hsum, zero_mul, zero_add]
  · exact hzero _ (nonneg_hatTen m) (not_lt.mp hlt)

def on20 (sp : List (ℕ × ℕ × ℤ)) := sp.map fun x => (2*x.1, x.2)

theorem spec_on20 (sp : List (ℕ × ℕ × ℤ)) : toSpec 1 (on20 sp) = toSpecTen 1 sp := by
  induction sp with
  | nil => rfl
  | cons x xs ih =>
    change ((((2*x.1 : ℕ) : ℚ) / 20, x.2.1, 1 * (x.2.2 : ℚ)) :: toSpec 1 (on20 xs)) =
      (((x.1 : ℚ) / 10, x.2.1, 1 * (x.2.2 : ℚ)) :: toSpecTen 1 xs)
    rw [ih, show ((2*x.1 : ℕ) : ℚ) / 20 = (x.1 : ℚ) / 10 by push_cast; ring]

def jSpec : ℕ → List (ℕ × ℕ × ℤ)
  | 0 => [(0, 1, 1)]
  | k+1 => on20 (hatTenSpec k)

theorem j_ok (i : ℕ) :
    HasSpec (jPcs i) (toSpec (1 / ((1:ℕ):ℚ)) (jSpec i)) ∧
      (∀ z ∈ jPcs i, (0:ℚ) ≤ z.1) := by
  rw [Nat.cast_one,div_one]
  cases i with
  | zero =>
    refine ⟨hasSpec_j1, ?_⟩
    simp [jPcs]
  | succ i =>
    rw [jPcs, jSpec, spec_on20]
    exact ⟨hasSpec_hatTen i,nonneg_hatTen i⟩

def w0Z (w : ℕ) : FracZ := if w = 0 then (1,1) else fzZero

theorem w0Z_eq : ∀ w < 16, w0 w = fzToQ (w0Z w) := by decide +kernel

def baseJ (i k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a (jMoment i w)
  | _+1 => BDZ.r (w0Z w) 1 (pruneSpecZ (jSpec i))

def markJ (i c k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a fzZero
  | _+1 => BDZ.r (w0Z w) (Nat.mul 1 (pow20F c)) (mulTcSpecZ c (jSpec i))

theorem baseJ_ok {i : ℕ} (hi : i < 11) (k w : ℕ) (hw : w < 16) :
    BDZRel (bdata (.J (jPcs i)) k w) (baseJ i k w) := by
  cases k with
  | zero => exact jMoment_ok i hi w hw
  | succ _ => exact ⟨w0Z_eq w hw, hasSpec_prune (j_ok i).1, (j_ok i).2⟩

theorem markJ_ok (i c k w : ℕ) (hw : w < 16) :
    BDZRel (bdataM (.J (jPcs i)) c k w) (markJ i c k w) := by
  cases k with
  | zero => exact fzToQ_zero.symm
  | succ _ =>
    refine ⟨w0Z_eq w hw, ?_, nonneg_mulTcPcs c _ (j_ok i).2⟩
    rw [inv_scD_pow20]
    exact hasSpec_mulTc c (j_ok i).1

def bdataZ_A (d kIdx k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a ((psiRow kIdx d w).getD 0 0, psiDen)
  | k' + 1 => BDZ.r (1, 1) psiDen (monoPsiSpecZ k' 1 (psiRow kIdx (d - (k' + 1)) w))
theorem bdzRel_A {d kIdx : ℕ} (hd : d < 4) (hk : kIdx < 2) (k : ℕ) {w : ℕ} (hw : w < 16) :
    BDZRel (bdata (LD.A d (kappaOfIdx kIdx)) k w) (bdataZ_A d kIdx k w) := by
  cases k with
  | zero =>
    dsimp only [bdata, bdataZ_A, BDZRel]
    rw [psiRow_ok kIdx hk d hd w hw, peval_zero_toRatList]
    simp [fzToQ]
  | succ k' =>
    dsimp only [bdata, bdataZ_A, BDZRel]
    rw [psiRow_ok kIdx hk (d - (k' + 1)) (by omega) w hw]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · simpa only [Nat.cast_one] using hasSpec_monoPsi k' 1 psiDen (psiRow kIdx (d - (k' + 1)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num
def bdataMZ_A (d kIdx c k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a fzZero
  | k' + 1 => BDZ.r (1, 1) psiDen
      (monoPsiSpecZ (Nat.add c k') (Nat.mul (Nat.add k' 1) (factF c)) (psiRow kIdx (d - (k' + 1)) w))
theorem bdzRelM_A {d kIdx : ℕ} (_ : d < 4) (hk : kIdx < 2) (c k : ℕ) {w : ℕ} (hw : w < 16) :
    BDZRel (bdataM (LD.A d (kappaOfIdx kIdx)) c k w) (bdataMZ_A d kIdx c k w) := by
  cases k with
  | zero => exact fzToQ_zero.symm
  | succ k' =>
    dsimp only [bdataM, bdataMZ_A, BDZRel]
    rw [psiRow_ok kIdx hk (d - (k' + 1)) (by omega) w hw, ← factF_eq c]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · exact hasSpec_monoPsi (c + k') ((k' + 1) * factF c) psiDen (psiRow kIdx (d - (k' + 1)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num

structure FastLetter where
  deg : ℕ
  baseZ : ℕ → ℕ → BDZ
  markZ : ℕ → ℕ → BDZ

def FastLetter.Good (c : ℕ) (D : LD) (L : FastLetter) : Prop :=
  D.deg = L.deg ∧
  (∀ k w, w < 16 → BDZRel (bdata D k w) (L.baseZ k w)) ∧
  (∀ k w, w < 16 → BDZRel (bdataM D c k w) (L.markZ k w))

def eZ : FastLetter := ⟨0, fun _ w => BDZ.a (w0Z w), fun _ _ => BDZ.a fzZero⟩
def aZ (d i c : ℕ) : FastLetter := ⟨d, bdataZ_A d i, bdataMZ_A d i c⟩
def jZ (i c : ℕ) : FastLetter := ⟨1, baseJ i, markJ i c⟩

theorem eZ_ok (c) : FastLetter.Good c LD.E eZ :=
  ⟨rfl,fun _ w hw => w0Z_eq w hw,fun _ _ _ => fzToQ_zero.symm⟩

theorem aZ_ok (d i c) (hd : d < 4) (hi : i < 2) :
    FastLetter.Good c (LD.A d (kappaOfIdx i)) (aZ d i c) :=
  ⟨rfl,fun k _ hw => bdzRel_A hd hi k hw,fun k _ hw => bdzRelM_A hd hi c k hw⟩

theorem jZ_ok (i c) (hi : i < 11) : FastLetter.Good c (LD.J (jPcs i)) (jZ i c) :=
  ⟨rfl,baseJ_ok hi, markJ_ok i c⟩

def fast (i c : ℕ) : FastLetter :=
  if i = 0 then eZ
  else if i < 7 then
    if i = 3 then aZ 2 0 c else
    if i = 4 then aZ 2 1 c else
    if i = 5 then aZ 3 0 c else jZ 0 c
  else jZ (i-7+1) c

theorem fast_ok (i c : ℕ) (hi : i < 17) : FastLetter.Good c (letterData i) (fast i c) := by
  unfold letterData fast
  split_ifs
  · exact eZ_ok c
  · exact aZ_ok 2 0 c (by decide) (by decide)
  · exact aZ_ok 2 1 c (by decide) (by decide)
  · exact aZ_ok 3 0 c (by decide) (by decide)
  · exact jZ_ok 0 c (by decide)
  · exact jZ_ok (i-7+1) c (by omega)


end Mixed979.Calc
end
