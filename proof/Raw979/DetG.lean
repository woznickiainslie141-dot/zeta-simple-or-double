/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the one-mark and two-mark detector lemmas from chunk 28.
-/
import Raw979.DetA

section Src_MarkedMixedSpecZ
namespace Distinct67.WPF.MarkedMixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Distinct67.WPF.MD
private theorem padd_nil_l (b : List ℚ) : padd [] b = b := rfl
private theorem padd_cons_nil (x : ℚ) (a : List ℚ) : padd (x :: a) [] = x :: padd a [] := rfl
private theorem padd_cons_cons (x : ℚ) (a : List ℚ) (y : ℚ) (b : List ℚ) :
    padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
private theorem padd_nil_r : ∀ a : List ℚ, padd a [] = a
  | [] => rfl
  | x :: a => by rw [padd_cons_nil, padd_nil_r a]
private theorem pscale_nil (c : ℚ) : pscale c [] = [] := rfl
private theorem pscale_cons (c y : ℚ) (b : List ℚ) : pscale c (y :: b) = c * y :: pscale c b := rfl
private theorem pscale_one : ∀ b : List ℚ, pscale 1 b = b
  | [] => rfl
  | y :: b => by rw [pscale_cons, one_mul, pscale_one b]
private theorem pmul_nil (b : List ℚ) : pmul [] b = [] := rfl
private theorem pmul_cons (c : ℚ) (a b : List ℚ) :
    pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
private theorem sumM_cons (d x : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) :
    sumM d (x :: Q) n Mn = x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)) := rfl
private theorem add_pair_swap (a b c d : ℚ) : (a + b) + (c + d) = (a + c) + (b + d) := by ring
private theorem add_triple_swap (p1 q1 r1 p2 q2 r2 : ℚ) :
    (p1 + q1 + r1) + (p2 + q2 + r2) = (p1 + p2) + (q1 + q2) + (r1 + r2) := by ring
private theorem sub4_comm (a b c d : ℚ) : a - b - c + d = (a - c) - (b - d) := by ring
def Eq0 (n : ℕ) (d : ℚ) : ℚ := d ^ n / ((Nat.factorial n : ℕ) : ℚ)
private theorem Eq0_step (n : ℕ) (d : ℚ) : Eq0 n d * d / ((n : ℚ) + 1) = Eq0 (n + 1) d := by
  unfold Eq0
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, div_div, mul_comm ((n : ℚ) + 1) ((Nat.factorial n : ℕ) : ℚ)]
def evalE (a : ℚ) (n : ℕ) : ℚ :=
  if a < 1 / 2 then Eq0 n (1 / 2 - a) else 0
private theorem evalE_ge (a : ℚ) (n : ℕ) (ha : 1 / 2 ≤ a) : evalE a n = 0 := by
  unfold evalE; simp only [not_lt.mpr ha, ite_false]
def evalQE (a : ℚ) (n : ℕ) (Q : List ℚ) : ℚ :=
  if a < 1 / 2 then sumM (1 / 2 - a) Q n (Eq0 n (1 / 2 - a)) else 0
def sumE (m : ℕ) (a : ℚ) (q : List ℚ) : ℚ := evalQE a (m + 1) (borel q)
def oneE (m : ℕ) (ρ : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1) + ih) ρ
def convE (m : ℕ) (a : ℚ) (q1 q2 : List ℚ) : ℚ :=
  evalQE a (m + 2) (pmul (borel q1) (borel q2))
def pairE (m : ℕ) (x y : ℚ × List ℚ) : ℚ :=
  convE m 0 x.2 y.2 - convE m x.1 (pshift x.2 x.1) y.2 - convE m y.1 x.2 (pshift y.2 y.1) +
    convE m (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)
def twoE (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ρ2 + ih) ρ1
def tensE (m : ℕ) (d1 d2 : BD) : ℚ :=
  BD.casesOn (motive := fun _ => ℚ) d1
    (fun a1 =>
      if a1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a1 * a2 * Eq0 m (1 / 2))
        (fun s2 r2 => if s2 = 0 then 0 else a1 * s2 * oneE m r2)
        (fun s2 r2a r2b => if s2 = 0 then 0 else a1 * s2 * twoE m r2a r2b))
    (fun s1 r1 =>
      if s1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a2 * s1 * oneE m r1)
        (fun s2 r2 => if s2 = 0 then 0 else s1 * s2 * twoE m r1 r2)
        (fun _ _ _ => 0))
    (fun s1 r1a r1b =>
      if s1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a2 * s1 * twoE m r1a r1b)
        (fun _ _ => 0)
        (fun _ _ _ => 0))
def mulTPcs (ps : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  List.rec (motive := fun _ => List (ℚ × List ℚ)) [] (fun x _ ih => (x.1, 0 :: x.2) :: ih) ps
def mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  Nat.rec (motive := fun _ => List (ℚ × List ℚ)) ps (fun _ ih => mulTPcs ih) c
def bdataM (L : LD) (c k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L
    (BD.a 0)
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a 0) (fun _ => BD.r (w0 w) (mulTcPcs c ps)))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' =>
        let coef : ℚ := (((k' + 1) * Nat.factorial c : ℕ) : ℚ) / ((Nat.factorial (c + k') : ℕ) : ℚ)
        BD.r 1 [(1 / 2, pmul (pmono (c + k') coef) (simpPsi κ (n - (k' + 1)) w))]))
    (fun ps1 ps2 => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' => Nat.casesOn (motive := fun _ => BD) k'
        (BD.r 1 (scalePcs (momJ ps2 (wJ w)) (mulTcPcs c ps1) ++
          scalePcs (momJ ps1 (wJ w)) (mulTcPcs c ps2)))
        (fun _ => BD.a 0)))
def termXE (j : ℕ) (d10 d11 d12 d20 d21 d22 : BD) : ℚ :=
  tensE j d11 d20 + tensE j d10 d21 - (1 / 2) * tensE j d10 d20 + tensE j d12 d22
    + tensE (j + 1) d10 d20 - tensE (j + 1) d12 d20 - tensE (j + 1) d10 d22
def termGM (L1 L2 : LD) (j c k1 k2 : ℕ) : ℚ :=
  let b10 := bdata L1 k1 0; let b11 := bdata L1 k1 1; let b12 := bdata L1 k1 2
  let b20 := bdata L2 k2 0; let b21 := bdata L2 k2 1; let b22 := bdata L2 k2 2
  let m10 := bdataM L1 c k1 0; let m11 := bdataM L1 c k1 1; let m12 := bdataM L1 c k1 2
  let m20 := bdataM L2 c k2 0; let m21 := bdataM L2 c k2 1; let m22 := bdataM L2 c k2 2
  let fj : ℚ := ((Nat.factorial j : ℕ) : ℚ)
  let fcj : ℚ := ((Nat.factorial c * Nat.factorial j : ℕ) : ℚ)
  let markedPart := -(fj * (termXE j m10 m11 m12 b20 b21 b22 + termXE j b10 b11 b12 m20 m21 m22))
  let f1Part := fcj * (-tensE (c + j + 1) b10 b20 + tensE (c + j + 1) b12 b20 + tensE (c + j + 1) b10 b22)
  let g2Part := (((c : ℚ) - 1) / 2 * fcj) * tensE (c + j + 2) b10 b20
  markedPart + f1Part + g2Part
def detGM (L1 L2 : LD) (j c : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) * termGM L1 L2 j c k1 k2
def ldOf20 (kq : List ℚ) (i : ℕ) : LD :=
  if i = 28 then LD.J [(1 / 20, [1])] else ldOf kq i
def detGW (kq : List ℚ) (w : List ℕ) (j c : ℕ) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) w (detGM LD.E LD.E j c) fun a w' =>
    List.casesOn (motive := fun _ => ℚ) w' (detGM (ldOf20 kq a) LD.E j c) fun b _ =>
      detGM (ldOf20 kq a) (ldOf20 kq b) j c
def detGQ (kq : List ℚ) (a : ℚ) (j c : ℕ) : ℚ :=
  a * detGM LD.E LD.E j c + detGM (LD.J [(1, kq)]) LD.E j c
private def evalPoly (F : ℚ → ℕ → ℚ) (a : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, x :: Q => x * F a n + evalPoly F a (n + 1) Q
private theorem evalPoly_zero_of_ge (F : ℚ → ℕ → ℚ) (hF : ∀ a' n', 1 / 2 ≤ a' → F a' n' = 0)
    {a : ℚ} (ha : 1 / 2 ≤ a) : ∀ (n : ℕ) (Q : List ℚ), evalPoly F a n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, hF a n ha, mul_zero, zero_add, evalPoly_zero_of_ge F hF ha]
private theorem evalPoly_padd (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ), evalPoly F a n (padd Q1 Q2) = evalPoly F a n Q1 + evalPoly F a n Q2
  | [], Q2, n => by simp only [padd_nil_l, evalPoly, zero_add]
  | x :: Q1, [], n => by rw [padd_nil_r, evalPoly, add_zero]
  | x :: Q1, y :: Q2, n => by
    rw [padd_cons_cons, evalPoly, evalPoly, evalPoly, evalPoly_padd F a Q1 Q2 (n + 1), add_mul, add_pair_swap]
private theorem evalPoly_pscale (F : ℚ → ℕ → ℚ) (a s : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalPoly F a n (pscale s Q) = s * evalPoly F a n Q
  | [], n => by simp only [pscale_nil, evalPoly, mul_zero]
  | x :: Q, n => by
    rw [pscale_cons, evalPoly, evalPoly, evalPoly_pscale F a s Q (n + 1), mul_add, mul_assoc]
private theorem evalPoly_F_zero (a : ℚ) : ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun _ _ => 0) a n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, mul_zero, zero_add, evalPoly_F_zero a]
private theorem evalPoly_F_add (F1 F2 : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ),
      evalPoly (fun a' n' => F1 a' n' + F2 a' n') a n Q = evalPoly F1 a n Q + evalPoly F2 a n Q
  | _, [] => by simp only [evalPoly, add_zero]
  | n, x :: Q => by
    simp only [evalPoly, mul_add, evalPoly_F_add F1 F2 a (n + 1) Q]
    rw [add_pair_swap]
private theorem evalPoly_F_scale (F : ℚ → ℕ → ℚ) (s a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun a' n' => s * F a' n') a n Q = s * evalPoly F a n Q
  | _, [] => by simp only [evalPoly, mul_zero]
  | n, q :: Q => by
    simp only [evalPoly, evalPoly_F_scale F s a (n + 1) Q, mul_add]
    rw [← mul_assoc q s, mul_comm q s, mul_assoc]
private theorem evalPoly_F_shift (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun a' n' => F a' (n' + 1)) a n Q = evalPoly F a (n + 1) Q
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, evalPoly_F_shift F a (n + 1) Q]
private theorem evalPoly_pmul_r (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F a n (pmul Q1 Q2) = evalPoly (fun a' n' => evalPoly F a' n' Q1) a n Q2
  | [], Q2, n => by
    rw [pmul_nil, evalPoly]
    change 0 = evalPoly (fun _ _ => 0) a n Q2
    exact (evalPoly_F_zero a n Q2).symm
  | x :: Q1, Q2, n => by
    rw [pmul_cons, evalPoly_padd, evalPoly_pscale, evalPoly, zero_mul, zero_add,
      evalPoly_pmul_r F a Q1 Q2 (n + 1), ← evalPoly_F_shift (fun a' n' => evalPoly F a' n' Q1) a n Q2,
      ← evalPoly_F_scale F x a n Q2, ← evalPoly_F_add]
    rfl
private theorem evalQE_eq_evalPoly (a : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalQE a n Q = evalPoly evalE a n Q
  | [], n => by unfold evalQE; split_ifs <;> rfl
  | x :: Q, n => by
    unfold evalQE
    split_ifs with h
    · rw [sumM_cons, Eq0_step, evalPoly]
      have h0 : evalE a n = Eq0 n (1 / 2 - a) := by unfold evalE; simp only [h, ite_true]
      rw [h0, ← evalQE_eq_evalPoly a Q (n + 1)]
      unfold evalQE; simp only [h, ite_true]
    · rw [evalPoly_zero_of_ge evalE evalE_ge (not_lt.mp h)]
private def applyPcs (ps : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => step a n (borel x.2) - step (a + x.1) n (borel (pshift x.2 x.1)) + ih) ps
private theorem applyPcs_nil (a : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs [] a n step = 0 := rfl
private theorem applyPcs_cons (x : ℚ × List ℚ) (xs : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ)
    (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs (x :: xs) a n step =
      step a n (borel x.2) - step (a + x.1) n (borel (pshift x.2 x.1)) + applyPcs xs a n step := rfl
private def applySpecRaw (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => x.2.2 * F (a + x.1) (n + x.2.1) + ih) sp
private theorem applySpecRaw_nil (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw [] a n F = 0 := rfl
private theorem applySpecRaw_cons (x : ℚ × ℕ × ℚ) (xs : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    applySpecRaw (x :: xs) a n F = x.2.2 * F (a + x.1) (n + x.2.1) + applySpecRaw xs a n F := rfl
private def applySpec (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  if a < 1 / 2 then applySpecRaw sp a n F else 0
private theorem applySpec_ge (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (a : ℚ) (n : ℕ)
    (ha : 1 / 2 ≤ a) : applySpec sp a n F = 0 := by
  unfold applySpec; simp only [not_lt.mpr ha, ite_false]
private theorem applySpec_F_add (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F1 F2 : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => F1 a' n' + F2 a' n') =
      applySpec sp a n F1 + applySpec sp a n F2 := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, add_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, add_pair_swap]
  · rw [add_zero]
private theorem applySpec_F_scale (sp : List (ℚ × ℕ × ℚ)) (s a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => s * F a' n') = s * applySpec sp a n F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, ← mul_assoc x.2.2 s,
        mul_comm x.2.2 s, mul_assoc]
  · rw [mul_zero]
private theorem applySpec_F_shift (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => F a' (n' + 1)) = applySpec sp a (n + 1) F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => rfl
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, Nat.add_right_comm n x.2.1 1]
  · rfl
private theorem applySpec_evalPoly (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ),
      applySpec sp a n (fun a' n' => evalPoly F a' n' Q) =
        evalPoly (fun a' n' => applySpec sp a' n' F) a n Q
  | [], n => by
    simp only [evalPoly]
    unfold applySpec
    split_ifs
    · induction sp with
      | nil => rfl
      | cons x xs ih => rw [applySpecRaw_cons, mul_zero, zero_add, ih]
    · rfl
  | x :: Q, n => by
    simp only [evalPoly]
    rw [applySpec_F_add, applySpec_F_scale,
      applySpec_F_shift sp a n (fun a' n' => evalPoly F a' n' Q),
      applySpec_evalPoly sp F a Q (n + 1)]
def HasSpec (ps : List (ℚ × List ℚ)) (sp : List (ℚ × ℕ × ℚ)) : Prop :=
  ∀ (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ),
    0 ≤ a →
    (∀ a' n', 1 / 2 ≤ a' → F a' n' = 0) →
    applyPcs ps a n (evalPoly F) = applySpec sp a n F
def factF (n : ℕ) : ℕ := n.factorial
abbrev pow20F (n : ℕ) : ℕ := MD.pow20F45 n
private theorem nat_blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := MD.nat_blt_false_md h
theorem factF_eq (n : ℕ) : factF n = n.factorial := rfl
theorem pow20F_eq (n : ℕ) : pow20F n = 20 ^ n := MD.pow20F45_eq n
def toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : List (ℚ × ℕ × ℚ) :=
  List.rec (motive := fun _ => List (ℚ × ℕ × ℚ)) []
    (fun x _ ih => ((x.1 : ℚ) / 20, x.2.1, sc * (x.2.2 : ℚ)) :: ih) sp
def spMaxD (sp : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => max x.2.1 ih) sp
def pruneSpecZ : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => []
  | x :: xs => if x.1 < 10 then x :: pruneSpecZ xs else pruneSpecZ xs
def insertSpecZ (k d : ℕ) (v : ℤ) : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => [(k, d, v)]
  | x :: xs =>
    if x.1 = k ∧ x.2.1 = d then (k, d, Int.add x.2.2 v) :: xs
    else (k, d, v) :: x :: xs
def mulTSpecZ : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => []
  | x :: xs =>
    let rest := mulTSpecZ xs
    let r1 := insertSpecZ x.1 (x.2.1 + 1) (x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ))) rest
    if x.1 = 0 then r1 else insertSpecZ x.1 x.2.1 (x.2.2 * (x.1 : ℤ)) r1
def mulTcSpecZ (c : ℕ) (sp : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℤ)) (pruneSpecZ sp) (fun _ ih => mulTSpecZ ih) c
private theorem applySpecRaw_toSpec_prune (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) (ha : 0 ≤ a) (hF : ∀ a' n', 1 / 2 ≤ a' → F a' n' = 0) :
    applySpecRaw (toSpec sc (pruneSpecZ sp)) a n F = applySpecRaw (toSpec sc sp) a n F := by
  induction sp with
  | nil => rfl
  | cons x xs ih =>
    unfold pruneSpecZ
    split_ifs with hk
    · change sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc (pruneSpecZ xs)) a n F =
        sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) a n F
      rw [ih]
    · change applySpecRaw (toSpec sc (pruneSpecZ xs)) a n F =
        sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) a n F
      have hge : (1 / 2 : ℚ) ≤ a + (x.1 : ℚ) / 20 := by
        have hx10 : (10 : ℚ) ≤ (x.1 : ℚ) := by exact_mod_cast Nat.le_of_not_lt hk
        have hdiv : (1 / 2 : ℚ) ≤ (x.1 : ℚ) / 20 := by
          rw [show (1 / 2 : ℚ) = (10 : ℚ) / 20 by decide +kernel]
          exact div_le_div_of_nonneg_right hx10 (by decide +kernel)
        exact le_add_of_nonneg_of_le ha hdiv
      rw [hF _ _ hge, mul_zero, zero_add, ih]
theorem hasSpec_prune {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) : HasSpec ps (toSpec sc (pruneSpecZ sp)) := by
  intro a n F ha hF
  rw [h a n F ha hF]
  unfold applySpec
  split_ifs
  · exact (applySpecRaw_toSpec_prune sc sp a n F ha hF).symm
  · rfl
private theorem applySpecRaw_insertSpecZ (sc : ℚ) (k d : ℕ) (v : ℤ) (sp : List (ℕ × ℕ × ℤ))
    (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw (toSpec sc (insertSpecZ k d v sp)) a n F =
      sc * (v : ℚ) * F (a + (k : ℚ) / 20) (n + d) + applySpecRaw (toSpec sc sp) a n F := by
  cases sp with
  | nil => rfl
  | cons x xs =>
    dsimp only [insertSpecZ]
    split
    · next h =>
        rcases h with ⟨rfl, rfl⟩
        change sc * ((x.2.2 + v : ℤ) : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
          applySpecRaw (toSpec sc xs) a n F =
          sc * (v : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
          (sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n F)
        push_cast; ring
    · rfl
private def borelFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | i, a :: ps => a * ((Nat.factorial i : ℕ) : ℚ) :: borelFrom (i + 1) ps
private theorem borel_eq_borelFrom (p : List ℚ) : borel p = borelFrom 0 p := by
  have aux : ∀ (q : List ℚ) (i : ℕ),
      List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
        (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) q i = borelFrom i q := by
    intro q; induction q with
    | nil => intro _; rfl
    | cons a qs ih => intro i; exact congrArg (a * ((Nat.factorial i : ℕ) : ℚ) :: ·) (ih (i + 1))
  exact aux p 0
private theorem borelFrom_padd (p1 p2 : List ℚ) :
    ∀ i, borelFrom i (padd p1 p2) = padd (borelFrom i p1) (borelFrom i p2) := by
  induction p1 generalizing p2 with
  | nil => intro i; simp [padd_nil_l, borelFrom]
  | cons x xs ih =>
    intro i; cases p2 with
    | nil => rw [padd_nil_r, borelFrom, padd_nil_r]
    | cons y ys =>
      rw [padd_cons_cons, borelFrom, borelFrom, borelFrom, padd_cons_cons, ih ys (i + 1), add_mul]
private theorem borelFrom_pscale (s : ℚ) (p : List ℚ) :
    ∀ i, borelFrom i (pscale s p) = pscale s (borelFrom i p) := by
  induction p with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro i
    rw [pscale_cons, borelFrom, borelFrom, pscale_cons, ih (i + 1), mul_assoc]
private theorem evalPoly_borelFrom_shift (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) :
    ∀ (p : List ℚ) (i : ℕ),
      let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
      evalPoly G (a + b) (n + i) (borelFrom i p) =
        evalPoly F (a + b) (n + i + 1) (borelFrom (i + 1) p) +
        b * evalPoly F (a + b) (n + i) (borelFrom i p) := by
  intro p
  induction p with
  | nil => intro i; simp [borelFrom, evalPoly]
  | cons q qs ih =>
    intro i
    dsimp only [borelFrom, evalPoly]
    have hfac : ((Nat.factorial (i + 1) : ℕ) : ℚ) = ((i : ℚ) + 1) * ((Nat.factorial i : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hih := ih (i + 1)
    rw [show n + (i + 1) = n + i + 1 by omega] at hih
    rw [hih, hfac]
    have hsub : ((n + i : ℕ) : ℚ) - (n : ℚ) + 1 = (i : ℚ) + 1 := by push_cast; ring
    have hxb : (a + b) - a = b := by ring
    rw [hsub, hxb]
    ring
private theorem evalPoly_borel_mulT (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) (p : List ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    evalPoly G (a + b) n (borel p) =
      evalPoly F (a + b) n (borel (0 :: p)) + b * evalPoly F (a + b) n (borel p) := by
  have h := evalPoly_borelFrom_shift F a b n p 0
  rw [Nat.add_zero] at h
  rw [borel_eq_borelFrom p, borel_eq_borelFrom (0 :: p)]
  change evalPoly _ (a + b) n (borelFrom 0 p) =
    0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n +
      evalPoly F (a + b) (n + 1) (borelFrom 1 p) + b * evalPoly F (a + b) n (borelFrom 0 p)
  rw [zero_mul, zero_mul, zero_add]
  exact h
private theorem evalPoly_borel_padd (F : ℚ → ℕ → ℚ) (x : ℚ) (n : ℕ) (p1 p2 : List ℚ) :
    evalPoly F x n (borel (padd p1 p2)) = evalPoly F x n (borel p1) + evalPoly F x n (borel p2) := by
  rw [borel_eq_borelFrom, borel_eq_borelFrom, borel_eq_borelFrom, borelFrom_padd, evalPoly_padd]
private theorem evalPoly_borel_pscale (F : ℚ → ℕ → ℚ) (x s : ℚ) (n : ℕ) (p : List ℚ) :
    evalPoly F x n (borel (pscale s p)) = s * evalPoly F x n (borel p) := by
  rw [borel_eq_borelFrom, borel_eq_borelFrom, borelFrom_pscale, evalPoly_pscale]
private theorem evalPoly_borel_pshift_mulT (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) (p : List ℚ) :
    evalPoly F (a + b) n (borel (pshift (0 :: p) b)) =
      evalPoly F (a + b) n (borel (0 :: pshift p b)) + b * evalPoly F (a + b) n (borel (pshift p b)) := by
  set q := pshift p b
  have hsh : pshift (0 :: p) b = padd [0] (padd (pscale b q) (0 :: padd (pscale 1 q) [0])) := by
    change padd [0] (pmul [b, 1] q) = _
    rw [pmul_cons, pmul_cons, pmul_nil]
  rw [hsh, evalPoly_borel_padd, evalPoly_borel_padd, evalPoly_borel_pscale, pscale_one]
  have hz0 : evalPoly F (a + b) n (borel [0]) = 0 := by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n + 0 = 0; simp
  have htr : evalPoly F (a + b) n (borel (0 :: padd q [0])) = evalPoly F (a + b) n (borel (0 :: q)) := by
    have hp0 : padd (0 :: q) [0, 0] = 0 :: padd q [0] := by
      rw [padd_cons_cons, zero_add]
    have hz00 : evalPoly F (a + b) n (borel [0, 0]) = 0 := by
      change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n +
        (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F (a + b) (n + 1) + 0) = 0; simp
    rw [← hp0, evalPoly_borel_padd, hz00, add_zero]
  rw [hz0, zero_add, htr, add_comm]
private theorem applyPcs_mulTPcs (ps : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    applyPcs (mulTPcs ps) a n (evalPoly F) = applyPcs ps a n (evalPoly G) := by
  intro G
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    change (evalPoly F a n (borel (0 :: x.2)) - evalPoly F (a + x.1) n (borel (pshift (0 :: x.2) x.1))) +
      applyPcs (mulTPcs xs) a n (evalPoly F) =
      (evalPoly G a n (borel x.2) - evalPoly G (a + x.1) n (borel (pshift x.2 x.1))) +
      applyPcs xs a n (evalPoly G)
    rw [ih]
    have h0 := evalPoly_borel_mulT F a 0 n x.2
    rw [add_zero, zero_mul, add_zero] at h0
    have h1 := evalPoly_borel_mulT F a x.1 n (pshift x.2 x.1)
    rw [← evalPoly_borel_pshift_mulT F a x.1 n x.2] at h1
    rw [h0, h1]
private theorem applySpecRaw_mulTSpecZ (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    applySpecRaw (toSpec (sc / 20) (mulTSpecZ sp)) a n F =
      applySpecRaw (toSpec sc sp) a n G := by
  intro G
  induction sp with
  | nil => rfl
  | cons x xs ih =>
    unfold mulTSpecZ
    dsimp only
    split_ifs with hx0
    · rw [applySpecRaw_insertSpecZ, ih]
      change (sc / 20) * ((x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ)) : ℤ) : ℚ) *
          F (a + (x.1 : ℚ) / 20) (n + (x.2.1 + 1)) + applySpecRaw (toSpec sc xs) a n G =
        sc * (x.2.2 : ℚ) * G (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n G
      congr 1
      dsimp only [G]
      rw [hx0, Nat.cast_zero, zero_div, add_zero, sub_self, zero_mul, add_zero, ← Nat.add_assoc]
      push_cast; ring
    · rw [applySpecRaw_insertSpecZ, applySpecRaw_insertSpecZ, ih]
      change (sc / 20) * ((x.2.2 * (x.1 : ℤ) : ℤ) : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        ((sc / 20) * ((x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ)) : ℤ) : ℚ) *
          F (a + (x.1 : ℚ) / 20) (n + (x.2.1 + 1)) + applySpecRaw (toSpec sc xs) a n G) =
        sc * (x.2.2 : ℚ) * G (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n G
      rw [← add_assoc]
      congr 1
      dsimp only [G]
      rw [← Nat.add_assoc]
      push_cast; ring
theorem hasSpec_mulT {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) :
    HasSpec (mulTPcs ps) (toSpec (sc / 20) (mulTSpecZ sp)) := by
  intro a n F ha hF
  set G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
  have hG : ∀ a' n', 1 / 2 ≤ a' → G a' n' = 0 := fun a' n' ha' => by
    dsimp only [G]; rw [hF a' (n' + 1) ha', hF a' n' ha', mul_zero, mul_zero, add_zero]
  rw [applyPcs_mulTPcs ps a n F, h a n G ha hG]
  unfold applySpec
  split_ifs
  · exact (applySpecRaw_mulTSpecZ sc sp a n F).symm
  · rfl
theorem hasSpec_mulTc (c : ℕ) {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) :
    HasSpec (mulTcPcs c ps) (toSpec (sc / (20 : ℚ) ^ c) (mulTcSpecZ c sp)) := by
  induction c with
  | zero =>
    simpa [mulTcPcs, mulTcSpecZ] using hasSpec_prune h
  | succ c ih =>
    have h1 := hasSpec_mulT ih
    have hdiv : sc / (20 : ℚ) ^ c / 20 = sc / (20 : ℚ) ^ (c + 1) := by
      rw [div_div, pow_succ]
    rw [hdiv] at h1
    exact h1
def applySpecZRaw (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun x _ ih => Int.add (Int.mul x.2.2 (F (Nat.add k x.1) (Nat.add n x.2.1))) ih) sp
private theorem applySpecZRaw_cons (z : ℕ × ℕ × ℤ) (zs : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) :
    applySpecZRaw (z :: zs) k n F = Int.add (Int.mul z.2.2 (F (Nat.add k z.1) (Nat.add n z.2.1))) (applySpecZRaw zs k n F) := rfl
def applySpecZ (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  cond (Nat.blt k 10) (applySpecZRaw sp k n F) 0
def evalEZ (N k n : ℕ) : ℤ :=
  Distinct67.onNat n fun n => Distinct67.onNat k fun k =>
    cond (Nat.blt k 10)
      (Int.ofNat (Nat.mul (Nat.mul (Nat.pow (Nat.sub 10 k) n) (Nat.pow 20 (Nat.sub N n))) (Nat.div (factF N) (factF n))))
      0
def evalEZPair (N fN : ℕ) (a b : ℤ) (k n : ℕ) : ℤ :=
  Distinct67.onNat n fun n => Distinct67.onNat k fun k =>
    cond (Nat.blt k 10)
      (let p10 := Nat.pow (Nat.sub 10 k) n
       let p20 := Nat.pow 20 (Nat.sub (Nat.sub N n) 1)
       let f1 := Nat.div fN (factF (Nat.add n 1))
       Int.mul (Int.ofNat (Nat.mul (Nat.mul p10 p20) f1))
         (Int.add (Int.mul a (Int.ofNat (Nat.mul 20 (Nat.add n 1))))
                  (Int.mul b (Int.ofNat (Nat.sub 10 k)))))
      0
private theorem nat_blt_10_iff (k : ℕ) : (Nat.blt k 10 = true) ↔ k < 10 := by
  simp [Nat.blt_eq]
private theorem evalEZPair_eq_lin (N k n : ℕ) (a b : ℤ) (hn : n + 1 ≤ N) :
    evalEZPair N (factF N) a b k n = a * evalEZ N k n + b * evalEZ N k (n + 1) := by
  unfold evalEZPair evalEZ
  simp only [Distinct67.onNat_eq]
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    simp only [hbt, Bool.cond_true]
    rw [factF_eq N, factF_eq n, factF_eq (n + 1)]
    change ((((10 - k) ^ n * 20 ^ (N - n - 1) * (N.factorial / (n + 1).factorial) : ℕ) : ℤ)) *
        (a * ((20 * (n + 1) : ℕ) : ℤ) + b * ((10 - k : ℕ) : ℤ)) =
      a * (((((10 - k) ^ n * 20 ^ (N - n)) * (N.factorial / n.factorial) : ℕ) : ℤ)) +
      b * (((((10 - k) ^ (n + 1) * 20 ^ (N - (n + 1))) * (N.factorial / (n + 1).factorial) : ℕ) : ℤ))
    have hpow20 : 20 ^ (N - n) = 20 * 20 ^ (N - n - 1) := by
      have h1 : N - n = (N - n - 1) + 1 := by omega
      have h2 : 20 ^ ((N - n - 1) + 1) = 20 * 20 ^ (N - n - 1) := by rw [pow_succ, mul_comm]
      rw [← h1] at h2; exact h2
    have hpow10 : (10 - k) ^ (n + 1) = (10 - k) ^ n * (10 - k) := pow_succ _ _
    have hsub1 : N - (n + 1) = N - n - 1 := by omega
    have hfac : N.factorial / n.factorial = (n + 1) * (N.factorial / (n + 1).factorial) := by
      have hdvd1 : (n + 1).factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
      have hdvd0 : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (by omega)
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
      rw [Nat.mul_div_cancel' hdvd0]
      calc N.factorial = (n + 1).factorial * (N.factorial / (n + 1).factorial) := (Nat.mul_div_cancel' hdvd1).symm
        _ = (n + 1) * n.factorial * (N.factorial / (n + 1).factorial) := by rw [Nat.factorial_succ]
        _ = n.factorial * ((n + 1) * (N.factorial / (n + 1).factorial)) := by ring
    rw [hpow20, hpow10, hsub1, hfac]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  · rw [nat_blt_false hk]; simp
private theorem nat_div20_lt_half (k : ℕ) : ((k : ℚ) / 20 < 1 / 2) ↔ k < 10 := by
  have h20 : (0 : ℚ) < 20 := by decide +kernel
  have hhalf : (1 / 2 : ℚ) = (10 : ℚ) / 20 := by decide +kernel
  rw [hhalf, div_lt_div_iff_of_pos_right h20, show (10 : ℚ) = ((10 : ℕ) : ℚ) from rfl, Nat.cast_lt]
theorem evalEZ_eq (N k n : ℕ) (hn : n ≤ N) :
    (evalEZ N k n : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) = evalE ((k : ℚ) / 20) n := by
  unfold evalEZ evalE
  simp only [Distinct67.onNat_eq]
  rw [factF_eq N, factF_eq n, pow20F_eq N]
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hbt, Bool.cond_true, hkq, ite_true]
    unfold Eq0
    have hd : (1 / 2 : ℚ) - (k : ℚ) / 20 = ((10 - k : ℕ) : ℚ) / 20 := by
      rw [show (1 / 2 : ℚ) = ((10 : ℕ) : ℚ) / 20 by decide +kernel, ← sub_div, Nat.cast_sub (le_of_lt hk)]
    rw [hd, div_pow, div_div]
    have hdvd : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
    have hpow : 20 ^ n * 20 ^ (N - n) = 20 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]
    have hfac : n.factorial * (N.factorial / n.factorial) = N.factorial := Nat.mul_div_cancel' hdvd
    have hscale : ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) ≠ 0 := by
      have h1 : (20 : ℚ) ^ (N - n) ≠ 0 := pow_ne_zero _ (by decide +kernel)
      have h2 : ((N.factorial / n.factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdvd) (Nat.factorial_pos n)))
      exact mul_ne_zero h1 h2
    have hnum : ((Int.ofNat (Nat.mul (Nat.mul (Nat.pow (Nat.sub 10 k) n) (Nat.pow 20 (Nat.sub N n))) (Nat.div N.factorial n.factorial)) : ℤ) : ℚ) =
        (((10 - k : ℕ) : ℚ) ^ n) * ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      change ((((10 - k) ^ n * 20 ^ (N - n) * (N.factorial / n.factorial) : ℕ) : ℤ) : ℚ) = _
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hden : ((20 ^ N * N.factorial : ℕ) : ℚ) =
        ((20 : ℚ) ^ n * (n.factorial : ℚ)) * ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      have hdenN : 20 ^ N * N.factorial = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
        calc 20 ^ N * N.factorial
            = (20 ^ n * 20 ^ (N - n)) * (n.factorial * (N.factorial / n.factorial)) := by rw [hpow, hfac]
          _ = _ := by rw [Nat.mul_assoc, Nat.mul_left_comm (20 ^ (N - n)) n.factorial, ← Nat.mul_assoc]
      rw [hdenN, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, mul_div_mul_right _ _ hscale]
  · have hbf : Nat.blt k 10 = false := nat_blt_false hk
    have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hbf, Bool.cond_false, hkq, ite_false, Int.cast_zero, zero_div]
private theorem applySpec_toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (k n N : ℕ) (D : ℚ)
    (FZ : ℕ → ℕ → ℤ) (FQ : ℚ → ℕ → ℚ) (hn : n + spMaxD sp ≤ N)
    (hF : ∀ k' n', n' ≤ N → (FZ k' n' : ℚ) / D = FQ ((k' : ℚ) / 20) n') :
    applySpec (toSpec sc sp) ((k : ℚ) / 20) n FQ = sc * ((applySpecZ sp k n FZ : ℚ) / D) := by
  unfold applySpec applySpecZ
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hbt, Bool.cond_true, hkq, ite_true]
    induction sp with
    | nil => simp only [toSpec, applySpecRaw_nil, applySpecZRaw, Int.cast_zero, zero_div, mul_zero]
    | cons x xs ih =>
      have hdx : n + x.2.1 ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_left x.2.1 (spMaxD xs)) n) hn
      have hdxs : n + spMaxD xs ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_right x.2.1 (spMaxD xs)) n) hn
      change sc * (x.2.2 : ℚ) * FQ ((k : ℚ) / 20 + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) ((k : ℚ) / 20) n FQ =
        sc * (((x.2.2 * FZ (k + x.1) (n + x.2.1) + applySpecZRaw xs k n FZ : ℤ) : ℚ) / D)
      rw [ih hdxs, ← add_div, ← Nat.cast_add, ← hF (k + x.1) (n + x.2.1) hdx]
      push_cast; ring
  · have hbf : Nat.blt k 10 = false := nat_blt_false hk
    have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hbf, Bool.cond_false, hkq, ite_false, Int.cast_zero, zero_div, mul_zero]
def oneEZ (m : ℕ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp with
  | [] => 0
  | _ =>
    let N := m + 1 + spMaxD sp
    let num := applySpecZ sp 0 (m + 1) (evalEZ N)
    sc * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
def twoEZ (m : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ)) (sc2 : ℚ) (sp2 : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp1, sp2 with
  | [], _ => 0
  | _, [] => 0
  | _, _ =>
    let N := m + 2 + spMaxD sp1 + spMaxD sp2
    let num := applySpecZ sp1 0 (m + 2) fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)
    (sc1 * sc2) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
theorem oneE_eq_oneEZ {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m : ℕ) : oneE m ps = oneEZ m sc sp := by
  have heq : ∀ l : List (ℚ × List ℚ), oneE m l = applyPcs l 0 (m + 1) (evalPoly evalE) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change (sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1)) + oneE m xs = _
      rw [ih, applyPcs_cons, sumE, sumE, evalQE_eq_evalPoly, evalQE_eq_evalPoly, zero_add]
  rw [heq ps, h 0 (m + 1) evalE le_rfl evalE_ge]
  cases sp with
  | nil => unfold applySpec oneEZ; split_ifs <;> rfl
  | cons x xs =>
    unfold oneEZ
    have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
    rw [h0q]
    exact applySpec_toSpec sc (x :: xs) 0 (m + 1) (m + 1 + spMaxD (x :: xs)) _ _ evalE le_rfl
      (fun k' n' hn' => evalEZ_eq _ k' n' hn')
private theorem list_rec_sub {α : Type} (l : List α) (f g : α → ℚ) :
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => (f z - g z) + ih) l =
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => f z + ih) l -
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => g z + ih) l := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    change (f z - g z) + List.rec 0 (fun z _ ih => (f z - g z) + ih) zs =
      (f z + List.rec 0 (fun z _ ih => f z + ih) zs) -
      (g z + List.rec 0 (fun z _ ih => g z + ih) zs)
    rw [ih]; ring
theorem twoE_eq_twoEZ {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ} {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (m : ℕ) :
    twoE m ps1 ps2 = twoEZ m sc1 sp1 sc2 sp2 := by
  have htwo : ∀ l : List (ℚ × List ℚ), twoE m l ps2 =
      applyPcs l 0 (m + 2) (fun a1 n1 q1 =>
        applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2))) := by
    have hpair : ∀ x y : ℚ × List ℚ,
        pairE m x y =
          (evalPoly evalE 0 (m + 2) (pmul (borel x.2) (borel y.2)) -
           evalPoly evalE (0 + y.1) (m + 2) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
          (evalPoly evalE (0 + x.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
           evalPoly evalE (0 + x.1 + y.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1)))) := by
      intro x y
      unfold pairE convE
      rw [evalQE_eq_evalPoly, evalQE_eq_evalPoly, evalQE_eq_evalPoly, evalQE_eq_evalPoly,
        zero_add, zero_add]
      exact sub4_comm _ _ _ _
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih1 =>
      change List.rec 0 (fun y _ ih2 => pairE m x y + ih2) ps2 + twoE m xs ps2 = _
      rw [ih1, applyPcs_cons]
      congr 1
      have hinner : List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ps2 =
          List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 =>
            ((evalPoly evalE 0 (m + 2) (pmul (borel x.2) (borel y.2)) -
              evalPoly evalE (0 + y.1) (m + 2) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
             (evalPoly evalE (0 + x.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
              evalPoly evalE (0 + x.1 + y.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))))) + ih2) ps2 := by
        congr 1; funext y _ ih2; rw [hpair]
      rw [hinner, list_rec_sub]; rfl
  have hstep : ∀ a1 n1 q1, 0 ≤ a1 →
      applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2)) =
      evalPoly (fun a2 n2 => applySpec (toSpec sc2 sp2) a2 n2 evalE) a1 n1 q1 := by
    intro a1 n1 q1 ha1
    have hpm : (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2)) =
        evalPoly (fun a2 n2 => evalPoly evalE a2 n2 q1) := by
      funext a2 n2 q2; exact evalPoly_pmul_r evalE a2 q1 q2 n2
    rw [hpm, h2 a1 n1 (fun a2 n2 => evalPoly evalE a2 n2 q1) ha1
      (fun a' n' ha' => evalPoly_zero_of_ge evalE evalE_ge ha' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ z ∈ l, (0 : ℚ) ≤ z.1) →
      applyPcs l 0 (m + 2) (fun a1 n1 q1 =>
        applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2))) =
      applyPcs l 0 (m + 2) (evalPoly (fun a2 n2 => applySpec (toSpec sc2 sp2) a2 n2 evalE)) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep 0 (m + 2) (borel x.2) le_rfl,
        hstep (0 + x.1) (m + 2) (borel (pshift x.2 x.1)) (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [htwo ps1, houter ps1 hp1, h1 0 (m + 2) _ le_rfl (applySpec_ge (toSpec sc2 sp2) evalE)]
  cases sp1 with
  | nil => unfold applySpec twoEZ; split_ifs <;> rfl
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      have h0 : ∀ a2 n2, applySpec (toSpec sc2 []) a2 n2 evalE = 0 := fun a2 n2 => by
        unfold applySpec; split_ifs <;> rfl
      simp_rw [h0]
      unfold applySpec twoEZ
      split_ifs
      · have hz : ∀ l : List (ℕ × ℕ × ℤ), applySpecRaw (toSpec sc1 l) 0 (m + 2) (fun _ _ => 0) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons z zs ihz =>
            change sc1 * (z.2.2 : ℚ) * 0 + applySpecRaw (toSpec sc1 zs) 0 (m + 2) (fun _ _ => 0) = 0
            rw [mul_zero, zero_add, ihz]
        exact hz (x1 :: xs1)
      · rfl
    | cons x2 xs2 =>
      unfold twoEZ
      set sp1' := x1 :: xs1
      set sp2' := x2 :: xs2
      set N := m + 2 + spMaxD sp1' + spMaxD sp2'
      set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
      have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
      rw [h0q]
      have h1' : applySpec (toSpec sc1 sp1') (((0 : ℕ) : ℚ) / 20) (m + 2)
            (fun a2 n2 => applySpec (toSpec sc2 sp2') a2 n2 evalE) =
          sc2 * applySpec (toSpec sc1 sp1') (((0 : ℕ) : ℚ) / 20) (m + 2)
            (fun a2 n2 => applySpec (toSpec 1 sp2') a2 n2 evalE) := by
        have hsc2 : ∀ (sp : List (ℕ × ℕ × ℤ)) (a2 : ℚ) (n2 : ℕ),
            applySpec (toSpec sc2 sp) a2 n2 evalE = sc2 * applySpec (toSpec 1 sp) a2 n2 evalE := by
          intro sp a2 n2
          unfold applySpec
          split_ifs
          · induction sp with
            | nil => simp [toSpec, applySpecRaw]
            | cons x xs ih =>
              change sc2 * (x.2.2 : ℚ) * evalE (a2 + (x.1 : ℚ) / 20) (n2 + x.2.1) +
                applySpecRaw (toSpec sc2 xs) a2 n2 evalE =
                sc2 * (1 * (x.2.2 : ℚ) * evalE (a2 + (x.1 : ℚ) / 20) (n2 + x.2.1) +
                  applySpecRaw (toSpec 1 xs) a2 n2 evalE)
              rw [ih]; ring
          · simp
        simp_rw [hsc2 sp2']
        exact applySpec_F_scale (toSpec sc1 sp1') sc2 (((0 : ℕ) : ℚ) / 20) (m + 2) _
      rw [h1', applySpec_toSpec sc1 sp1' 0 (m + 2) (m + 2 + spMaxD sp1') D
        (fun k1 n1 => applySpecZ sp2' k1 n1 (evalEZ N))
        (fun a2 n2 => applySpec (toSpec 1 sp2') a2 n2 evalE) le_rfl
        (fun k1 n1 hn1 => by
          have := applySpec_toSpec 1 sp2' k1 n1 N D (evalEZ N) evalE (by omega)
            (fun k' n' hn' => evalEZ_eq N k' n' hn')
          rw [one_mul] at this; exact this.symm)]
      ring
def oneEZPair (m : ℕ) (a b : ℤ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp with
  | [] => 0
  | _ =>
    let N := m + 2 + spMaxD sp
    let fN := factF N
    let num := applySpecZ sp 0 (m + 1) (evalEZPair N fN a b)
    sc * ((num : ℚ) / ((pow20F N * fN : ℕ) : ℚ))
private theorem applySpecZ_lin (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (a b : ℤ) (F1 F2 : ℕ → ℕ → ℤ) :
    applySpecZ sp k n (fun k' n' => a * F1 k' n' + b * F2 k' n') =
      a * applySpecZ sp k n F1 + b * applySpecZ sp k n F2 := by
  unfold applySpecZ
  cases h : Nat.blt k 10
  · simp
  · simp only [Bool.cond_true]
    induction sp with
    | nil => simp [applySpecZRaw]
    | cons x xs ih =>
      change x.2.2 * (a * F1 (k + x.1) (n + x.2.1) + b * F2 (k + x.1) (n + x.2.1)) +
          applySpecZRaw xs k n (fun k' n' => a * F1 k' n' + b * F2 k' n') =
        a * (x.2.2 * F1 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F1) +
        b * (x.2.2 * F2 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F2)
      rw [ih]; ring
private theorem applySpecZ_congr (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) {F1 F2 : ℕ → ℕ → ℤ}
    (h : ∀ k' n', n' ≤ n + spMaxD sp → F1 k' n' = F2 k' n') :
    applySpecZ sp k n F1 = applySpecZ sp k n F2 := by
  unfold applySpecZ
  cases hb : Nat.blt k 10
  · rfl
  · simp only [Bool.cond_true]
    induction sp with
    | nil => rfl
    | cons x xs ih =>
      change x.2.2 * F1 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F1 =
        x.2.2 * F2 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F2
      have h1 : n + x.2.1 ≤ n + spMaxD (x :: xs) :=
        Nat.add_le_add_left (Nat.le_max_left x.2.1 (spMaxD xs)) n
      have h2 : ∀ k' n', n' ≤ n + spMaxD xs → F1 k' n' = F2 k' n' := fun k' n' hn' =>
        h k' n' (le_trans hn' (Nat.add_le_add_left (Nat.le_max_right x.2.1 (spMaxD xs)) n))
      rw [h (k + x.1) (n + x.2.1) h1, ih h2]
private theorem applySpecZ_evalEZ_eq_oneE {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m N : ℕ) (hN : m + 1 + spMaxD sp ≤ N) :
    sc * ((applySpecZ sp 0 (m + 1) (evalEZ N) : ℚ) / ((pow20F N * factF N : ℕ) : ℚ)) = oneE m ps := by
  rw [oneE_eq_oneEZ h m]
  have h1 := applySpec_toSpec sc sp 0 (m + 1) N ((pow20F N * factF N : ℕ) : ℚ) (evalEZ N) evalE hN
    (fun k' n' hn' => evalEZ_eq N k' n' hn')
  have h2 := applySpec_toSpec sc sp 0 (m + 1) (m + 1 + spMaxD sp)
    ((pow20F (m + 1 + spMaxD sp) * factF (m + 1 + spMaxD sp) : ℕ) : ℚ)
    (evalEZ (m + 1 + spMaxD sp)) evalE le_rfl (fun k' n' hn' => evalEZ_eq _ k' n' hn')
  rw [← h1, h2]
  cases sp with
  | nil => unfold oneEZ applySpecZ; simp [applySpecZRaw]
  | cons x xs => rfl
private theorem applySpecZ2_evalEZ_eq_twoE {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)} (h1 : HasSpec ps1 (toSpec sc1 sp1))
    (h2 : HasSpec ps2 (toSpec sc2 sp2)) (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1)
    (m N : ℕ) (hN : m + 2 + spMaxD sp1 + spMaxD sp2 ≤ N) :
    (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) : ℚ) /
      ((pow20F N * factF N : ℕ) : ℚ)) = twoE m ps1 ps2 := by
  rw [twoE_eq_twoEZ h1 h2 hp1 m]
  set N0 := m + 2 + spMaxD sp1 + spMaxD sp2
  set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
  set D0 : ℚ := ((pow20F N0 * factF N0 : ℕ) : ℚ)
  have hA : ∀ (M : ℕ) (hM : m + 2 + spMaxD sp1 + spMaxD sp2 ≤ M),
      (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ M)) : ℚ) /
        ((pow20F M * factF M : ℕ) : ℚ)) =
      sc2 * applySpec (toSpec sc1 sp1) (((0 : ℕ) : ℚ) / 20) (m + 2)
        (fun a2 n2 => applySpec (toSpec 1 sp2) a2 n2 evalE) := by
    intro M hM
    rw [applySpec_toSpec sc1 sp1 0 (m + 2) (m + 2 + spMaxD sp1) ((pow20F M * factF M : ℕ) : ℚ)
      (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ M))
      (fun a2 n2 => applySpec (toSpec 1 sp2) a2 n2 evalE) le_rfl
      (fun k1 n1 hn1 => by
        have := applySpec_toSpec 1 sp2 k1 n1 M ((pow20F M * factF M : ℕ) : ℚ) (evalEZ M) evalE (by omega)
          (fun k' n' hn' => evalEZ_eq M k' n' hn')
        rw [one_mul] at this; exact this.symm)]
    ring
  rw [hA N hN, ← hA N0 le_rfl]
  cases sp1 with
  | nil => unfold twoEZ applySpecZ; simp [applySpecZRaw]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      unfold twoEZ applySpecZ
      have h010 : Nat.blt 0 10 = true := rfl
      rw [h010, Bool.cond_true]
      have hz : ∀ l : List (ℕ × ℕ × ℤ), applySpecZRaw l 0 (m + 2) (fun k1 n1 =>
          cond (Nat.blt k1 10) (applySpecZRaw [] k1 n1 (evalEZ N0)) 0) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ihz =>
          rw [applySpecZRaw_cons, ihz]
          change Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) 0 0)) 0 = 0
          cases Nat.blt (Nat.add 0 z.1) 10 <;> simp
      rw [hz]; simp
    | cons x2 xs2 => rfl
theorem oneEZPair_eq {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m : ℕ) (a b : ℤ) :
    oneEZPair m a b sc sp = (a : ℚ) * oneE m ps + (b : ℚ) * oneE (m + 1) ps := by
  cases sp with
  | nil =>
    rw [oneE_eq_oneEZ h m, oneE_eq_oneEZ h (m + 1)]
    simp [oneEZPair, oneEZ]
  | cons x xs =>
    set N := m + 2 + spMaxD (x :: xs)
    unfold oneEZPair
    dsimp only
    have hcongr : applySpecZ (x :: xs) 0 (m + 1) (evalEZPair N (factF N) a b) =
        applySpecZ (x :: xs) 0 (m + 1) (fun k' n' => a * evalEZ N k' n' + b * evalEZ N k' (n' + 1)) :=
      applySpecZ_congr (x :: xs) 0 (m + 1) fun k' n' hn' => evalEZPair_eq_lin N k' n' a b (by omega)
    have hshift : applySpecZ (x :: xs) 0 (m + 1) (fun k' n' => evalEZ N k' (n' + 1)) =
        applySpecZ (x :: xs) 0 (m + 2) (evalEZ N) := by
      unfold applySpecZ
      have h010 : Nat.blt 0 10 = true := rfl
      rw [h010, Bool.cond_true]
      have hraw : ∀ l : List (ℕ × ℕ × ℤ),
          applySpecZRaw l 0 (m + 1) (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZRaw l 0 (m + 2) (evalEZ N) := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ih =>
          rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
          show Int.add (Int.mul z.2.2 (evalEZ N (Nat.add 0 z.1) (Nat.add (m + 1) z.2.1 + 1))) _ =
            Int.add (Int.mul z.2.2 (evalEZ N (Nat.add 0 z.1) (Nat.add (m + 2) z.2.1))) _
          rw [show Nat.add (m + 1) z.2.1 + 1 = Nat.add (m + 2) z.2.1 by change (m + 1) + z.2.1 + 1 = (m + 2) + z.2.1; omega]
      exact hraw (x :: xs)
    rw [hcongr, applySpecZ_lin, hshift]
    simp only [Int.cast_add, Int.cast_mul]
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_add,
      ← mul_assoc sc (a : ℚ), mul_comm sc (a : ℚ), mul_assoc (a : ℚ) sc,
      ← mul_assoc sc (b : ℚ), mul_comm sc (b : ℚ), mul_assoc (b : ℚ) sc,
      applySpecZ_evalEZ_eq_oneE h m N (by omega),
      applySpecZ_evalEZ_eq_oneE h (m + 1) N (by omega)]
def t11Fused (sc1 sc2 : ℚ) (sp1 sp2 sp1c sp2c : List (ℕ × ℕ × ℤ)) (j c : ℕ) : ℚ :=
  match sp1, sp2 with
  | [], _ => 0
  | _, [] => 0
  | _, _ =>
    let N := Nat.max (c + j + 4 + spMaxD sp1 + spMaxD sp2)
               (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2) (j + 3 + spMaxD sp1 + spMaxD sp2c))
    let fN := factF N
    let fjZ : ℤ := Int.ofNat (factF j)
    let fcjZ : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
    let p20c : ℤ := Int.ofNat (pow20F c)
    let F_mk := evalEZPair N fN 1 2
    let F_un := evalEZPair N fN (Int.neg (Int.mul 2 fcjZ)) (Int.mul (Int.sub (Int.ofNat c) 1) fcjZ)
    let s1 := applySpecZ sp1c 0 (j + 2) fun k1 n1 => applySpecZ sp2 k1 n1 F_mk
    let s2 := applySpecZ sp1 0 (j + 2) fun k1 n1 => applySpecZ sp2c k1 n1 F_mk
    let s3 := applySpecZ sp1 0 (c + j + 3) fun k1 n1 => applySpecZ sp2 k1 n1 F_un
    let num := Int.add (Int.neg (Int.mul fjZ (Int.add s1 s2))) (Int.mul p20c s3)
    (sc1 * sc2) * ((num : ℚ) / ((Nat.mul (Nat.mul 2 (pow20F (N + c))) fN : ℕ) : ℚ))
private theorem applySpecZ2_pair_eq {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)} (h1 : HasSpec ps1 (toSpec sc1 sp1))
    (h2 : HasSpec ps2 (toSpec sc2 sp2)) (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1)
    (m N : ℕ) (a b : ℤ) (hN : m + 3 + spMaxD sp1 + spMaxD sp2 ≤ N) :
    (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b)) : ℚ) /
      ((pow20F N * factF N : ℕ) : ℚ)) =
      (a : ℚ) * twoE m ps1 ps2 + (b : ℚ) * twoE (m + 1) ps1 ps2 := by
  have hinner : ∀ k1 n1, n1 ≤ m + 2 + spMaxD sp1 →
      applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b) =
        a * applySpecZ sp2 k1 n1 (evalEZ N) + b * applySpecZ sp2 k1 (n1 + 1) (evalEZ N) := by
    intro k1 n1 hn1
    have hc : applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b) =
        applySpecZ sp2 k1 n1 (fun k' n' => a * evalEZ N k' n' + b * evalEZ N k' (n' + 1)) :=
      applySpecZ_congr sp2 k1 n1 fun k' n' hn' => evalEZPair_eq_lin N k' n' a b (by omega)
    have hsh : applySpecZ sp2 k1 n1 (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZ sp2 k1 (n1 + 1) (evalEZ N) := by
      unfold applySpecZ
      cases Nat.blt k1 10
      · rfl
      · simp only [Bool.cond_true]
        have hraw : ∀ l : List (ℕ × ℕ × ℤ),
            applySpecZRaw l k1 n1 (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZRaw l k1 (n1 + 1) (evalEZ N) := by
          intro l; induction l with
          | nil => rfl
          | cons z zs ih =>
            rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
            show Int.add (Int.mul z.2.2 (evalEZ N (Nat.add k1 z.1) (Nat.add n1 z.2.1 + 1))) _ =
              Int.add (Int.mul z.2.2 (evalEZ N (Nat.add k1 z.1) (Nat.add (n1 + 1) z.2.1))) _
            rw [show Nat.add n1 z.2.1 + 1 = Nat.add (n1 + 1) z.2.1 by change n1 + z.2.1 + 1 = (n1 + 1) + z.2.1; omega]
        exact hraw sp2
    rw [hc, applySpecZ_lin, hsh]
  have houter : applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b)) =
      a * applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) +
      b * applySpecZ sp1 0 (m + 3) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) := by
    have hc := applySpecZ_congr sp1 0 (m + 2) hinner
    rw [hc, applySpecZ_lin]
    congr 2
    unfold applySpecZ
    have h010 : Nat.blt 0 10 = true := rfl
    rw [h010, Bool.cond_true]
    have hraw : ∀ l : List (ℕ × ℕ × ℤ),
        applySpecZRaw l 0 (m + 2) (fun k' n' => cond (Nat.blt k' 10) (applySpecZRaw sp2 k' (n' + 1) (evalEZ N)) 0) =
        applySpecZRaw l 0 (m + 3) (fun k1 n1 => cond (Nat.blt k1 10) (applySpecZRaw sp2 k1 n1 (evalEZ N)) 0) := by
      intro l; induction l with
      | nil => rfl
      | cons z zs ih =>
        rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
        show Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) (applySpecZRaw sp2 (Nat.add 0 z.1) (Nat.add (m + 2) z.2.1 + 1) (evalEZ N)) 0)) _ =
          Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) (applySpecZRaw sp2 (Nat.add 0 z.1) (Nat.add (m + 3) z.2.1) (evalEZ N)) 0)) _
        rw [show Nat.add (m + 2) z.2.1 + 1 = Nat.add (m + 3) z.2.1 by change (m + 2) + z.2.1 + 1 = (m + 3) + z.2.1; omega]
    exact hraw sp1
  rw [houter]
  simp only [Int.cast_add, Int.cast_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_add,
    ← mul_assoc (sc1 * sc2) (a : ℚ), mul_comm (sc1 * sc2) (a : ℚ), mul_assoc (a : ℚ) (sc1 * sc2),
    ← mul_assoc (sc1 * sc2) (b : ℚ), mul_comm (sc1 * sc2) (b : ℚ), mul_assoc (b : ℚ) (sc1 * sc2),
    applySpecZ2_evalEZ_eq_twoE h1 h2 hp1 m N (by omega),
    applySpecZ2_evalEZ_eq_twoE h1 h2 hp1 (m + 1) N (by omega)]
private theorem mulTcSpecZ_nil (c : ℕ) : mulTcSpecZ c [] = [] := by
  induction c with
  | zero => rfl
  | succ c' ih => change mulTSpecZ (mulTcSpecZ c' []) = []; rw [ih]; rfl
private theorem twoEZ_nil_right (m : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ)) (sc2 : ℚ) :
    twoEZ m sc1 sp1 sc2 [] = 0 := by
  cases sp1 <;> rfl
theorem t11Fused_eq {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (hp1 : HasSpec ps1 (toSpec sc1 sp1)) (hp2 : HasSpec ps2 (toSpec sc2 sp2))
    (hc1 : HasSpec (mulTcPcs c ps1) (toSpec (sc1 / (20 : ℚ) ^ c) (mulTcSpecZ c sp1)))
    (hc2 : HasSpec (mulTcPcs c ps2) (toSpec (sc2 / (20 : ℚ) ^ c) (mulTcSpecZ c sp2)))
    (hnn1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (hnn1c : ∀ z ∈ mulTcPcs c ps1, (0 : ℚ) ≤ z.1)
    (j : ℕ) :
    t11Fused sc1 sc2 sp1 sp2 (mulTcSpecZ c sp1) (mulTcSpecZ c sp2) j c =
      -(((j.factorial : ℕ) : ℚ) *
        ((1 / 2) * (twoE j (mulTcPcs c ps1) ps2 + twoE j ps1 (mulTcPcs c ps2)) +
         (twoE (j + 1) (mulTcPcs c ps1) ps2 + twoE (j + 1) ps1 (mulTcPcs c ps2)))) +
      ((c.factorial * j.factorial : ℕ) : ℚ) * (-twoE (c + j + 1) ps1 ps2) +
      (((c : ℚ) - 1) / 2 * ((c.factorial * j.factorial : ℕ) : ℚ)) * twoE (c + j + 2) ps1 ps2 := by
  cases sp1 with
  | nil =>
    rw [mulTcSpecZ_nil] at hc1
    rw [mulTcSpecZ_nil]
    rw [twoE_eq_twoEZ hc1 hp2 hnn1c j, twoE_eq_twoEZ hp1 hc2 hnn1 j,
      twoE_eq_twoEZ hc1 hp2 hnn1c (j + 1), twoE_eq_twoEZ hp1 hc2 hnn1 (j + 1),
      twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 1), twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 2)]
    simp [t11Fused, twoEZ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      rw [mulTcSpecZ_nil] at hc2
      rw [mulTcSpecZ_nil]
      rw [twoE_eq_twoEZ hc1 hp2 hnn1c j, twoE_eq_twoEZ hp1 hc2 hnn1 j,
        twoE_eq_twoEZ hc1 hp2 hnn1c (j + 1), twoE_eq_twoEZ hp1 hc2 hnn1 (j + 1),
        twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 1), twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 2),
        twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right]
      simp [t11Fused]
    | cons x2 xs2 =>
      set sp1' := x1 :: xs1
      set sp2' := x2 :: xs2
      set sp1c := mulTcSpecZ c sp1'
      set sp2c := mulTcSpecZ c sp2'
      set N := Nat.max (c + j + 4 + spMaxD sp1' + spMaxD sp2')
                 (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2') (j + 3 + spMaxD sp1' + spMaxD sp2c))
      have hN1 : j + 3 + spMaxD sp1c + spMaxD sp2' ≤ N :=
        le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN2 : j + 3 + spMaxD sp1' + spMaxD sp2c ≤ N :=
        le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hN3 : (c + j + 1) + 3 + spMaxD sp1' + spMaxD sp2' ≤ N := by
        have := Nat.le_max_left (c + j + 4 + spMaxD sp1' + spMaxD sp2')
          (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2') (j + 3 + spMaxD sp1' + spMaxD sp2c))
        omega
      have hs1 := applySpecZ2_pair_eq hc1 hp2 hnn1c j N 1 2 hN1
      have hs2 := applySpecZ2_pair_eq hp1 hc2 hnn1 j N 1 2 hN2
      have hs3 := applySpecZ2_pair_eq hp1 hp2 hnn1 (c + j + 1) N
        (Int.neg (Int.mul 2 (Int.ofNat (Nat.mul (factF c) (factF j)))))
        (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j)))) hN3
      unfold t11Fused
      dsimp only
      set S1 : ℤ := applySpecZ sp1c 0 (j + 2) (fun k1 n1 => applySpecZ sp2' k1 n1 (evalEZPair N (factF N) 1 2))
      set S2 : ℤ := applySpecZ sp1' 0 (j + 2) (fun k1 n1 => applySpecZ sp2c k1 n1 (evalEZPair N (factF N) 1 2))
      set S3 : ℤ := applySpecZ sp1' 0 (c + j + 3) (fun k1 n1 => applySpecZ sp2' k1 n1
        (evalEZPair N (factF N) (Int.neg (Int.mul 2 (Int.ofNat (Nat.mul (factF c) (factF j)))))
          (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))))))
      have hden : ((Nat.mul (Nat.mul 2 (pow20F (N + c))) (factF N) : ℕ) : ℚ) =
          2 * (20 : ℚ) ^ c * ((pow20F N * factF N : ℕ) : ℚ) := by
        change ((2 * pow20F (N + c) * factF N : ℕ) : ℚ) = _
        rw [pow20F_eq (N + c), pow20F_eq N, pow_add]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      have h20c : ((20 : ℚ) ^ c) ≠ 0 := pow_ne_zero c (by decide +kernel)
      rw [hden, pow20F_eq c]
      set Dq : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
      have hsplit : (sc1 * sc2) * (((Int.add (Int.neg (Int.mul (Int.ofNat (factF j)) (Int.add S1 S2)))
            (Int.mul (Int.ofNat (20 ^ c)) S3) : ℤ) : ℚ) / (2 * (20 : ℚ) ^ c * Dq)) =
          -(((factF j : ℕ) : ℚ) / 2) *
            (((sc1 / (20 : ℚ) ^ c * sc2) * ((S1 : ℚ) / Dq)) +
             ((sc1 * (sc2 / (20 : ℚ) ^ c)) * ((S2 : ℚ) / Dq))) +
          (1 / 2) * ((sc1 * sc2) * ((S3 : ℚ) / Dq)) := by
        have hcast : ((Int.add (Int.neg (Int.mul (Int.ofNat (factF j)) (Int.add S1 S2)))
            (Int.mul (Int.ofNat (20 ^ c)) S3) : ℤ) : ℚ) =
            -((factF j : ℕ) : ℚ) * ((S1 : ℚ) + (S2 : ℚ)) + (20 : ℚ) ^ c * (S3 : ℚ) := by
          change (((-((factF j : ℤ) * (S1 + S2)) + ((20 ^ c : ℕ) : ℤ) * S3 : ℤ)) : ℚ) = _
          simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
          simp only [Nat.cast_pow, Nat.cast_ofNat]
          ring
        rw [hcast, add_div]
        have hpart2 : (20 : ℚ) ^ c * (S3 : ℚ) / (2 * (20 : ℚ) ^ c * Dq) = (1 / 2) * ((S3 : ℚ) / Dq) := by
          rw [show 2 * (20 : ℚ) ^ c * Dq = (20 : ℚ) ^ c * (2 * Dq) by ring,
            mul_div_mul_left _ _ h20c]
          ring
        rw [hpart2]; ring
      rw [hsplit, hs1, hs2, hs3, factF_eq c, factF_eq j]
      have hc1' : ((1 : ℤ) : ℚ) = 1 := rfl
      have hc2' : ((2 : ℤ) : ℚ) = 2 := rfl
      have hc3' : ((Int.neg (Int.mul 2 (Int.ofNat (Nat.mul c.factorial j.factorial))) : ℤ) : ℚ) =
          -(2 * ((c.factorial * j.factorial : ℕ) : ℚ)) := by
        change (((-(2 * ((c.factorial * j.factorial : ℕ) : ℤ)) : ℤ)) : ℚ) = _
        simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hc4' : ((Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul c.factorial j.factorial)) : ℤ) : ℚ) =
          ((c : ℚ) - 1) * ((c.factorial * j.factorial : ℕ) : ℚ) := by
        change ((((c : ℤ) - 1) * (c.factorial * j.factorial : ℕ) : ℤ) : ℚ) = _
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [hc1', hc2', hc3', hc4']
      ring
def hatSpecZ (m : ℕ) : List (ℕ × ℕ × ℤ) :=
  Nat.casesOn m [(0, 0, 1), (0, 1, -20), (1, 1, 20)] fun m' =>
    Nat.casesOn m' [(0, 1, 20), (1, 1, -40), (2, 1, 20)] fun k =>
      [(k + 1, 1, 20), (k + 2, 1, -40), (k + 3, 1, 20)]
def c01SpecZ : List (ℕ × ℕ × ℤ) := [(0, 0, 1), (1, 0, -1)]
private theorem hasSpec_half (p : List ℚ) (sp : List (ℚ × ℕ × ℚ))
    (h : ∀ a n F, evalPoly F a n (borel p) = applySpecRaw sp a n F) :
    HasSpec [(1 / 2, p)] sp := by
  intro a n F ha hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have ha2 : (1 / 2 : ℚ) ≤ a + 1 / 2 := le_add_of_nonneg_left ha
  rw [evalPoly_zero_of_ge F hF ha2, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · exact h a n F
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel p)
theorem hasSpec_j0 : HasSpec [(1 / 2, [1])] (toSpec 1 [(0, 0, 1)]) :=
  hasSpec_half [1] _ fun a n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + 0 =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) + 0
    simp
theorem hasSpec_j1 : HasSpec [(1 / 2, [0, 1])] (toSpec 1 [(0, 1, 1)]) :=
  hasSpec_half [0, 1] _ fun a n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + (1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) + 0) =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) + 0
    simp
theorem hasSpec_j2 : HasSpec [(1 / 2, [1, 2 / 3, -4 / 3])] (toSpec (1 / 3) [(0, 0, 3), (0, 1, 2), (0, 2, -8)]) :=
  hasSpec_half [1, 2 / 3, -4 / 3] _ fun a n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
      (2 / 3 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
        (-4 / 3 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) + 0)) =
      (1 / 3) * ((3 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        ((1 / 3) * ((2 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
          ((1 / 3) * ((-8 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 2) + 0))
    have hc0 : (1 / 3 : ℚ) * ((3 : ℤ) : ℚ) = 1 := by decide +kernel
    have hc1 : (1 / 3 : ℚ) * ((2 : ℤ) : ℚ) = 2 / 3 := by decide +kernel
    have hc2 : (1 / 3 : ℚ) * ((-8 : ℤ) : ℚ) = -8 / 3 := by decide +kernel
    have hf2 : (-4 / 3 : ℚ) * ((Nat.factorial 2 : ℕ) : ℚ) = -8 / 3 := by decide +kernel
    rw [hc0, hc1, hc2, hf2]; simp
theorem hasSpec_j3 : HasSpec [(1 / 2, [0, 0, 0, 1])] (toSpec 1 [(0, 3, 6)]) :=
  hasSpec_half [0, 0, 0, 1] _ fun a n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
      (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
        (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) +
          (1 * ((Nat.factorial 3 : ℕ) : ℚ) * F a (n + 3) + 0))) =
      1 * ((6 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 3) + 0
    have h3 : (1 : ℚ) * ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by decide +kernel
    rw [h3]; simp
theorem hasSpec_c01 : HasSpec [(1 / 20, [1])] (toSpec 1 c01SpecZ) := by
  intro a n F _ hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  unfold applySpec
  split_ifs with hlt
  · have hsh : pshift [1] (1 / 20) = [1, 0] := by
      change padd [1] (pmul [1 / 20, 1] []) = [1, 0]
      simp only [pmul_cons, pmul_nil, pscale_nil, padd_nil_l, padd_cons_cons, add_zero]
    change evalPoly F a n (borel [1]) - evalPoly F (a + 1 / 20) n (borel (pshift [1] (1 / 20))) =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        (1 * ((-1 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 0) + 0)
    rw [hsh]
    change (1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + 0) -
        (1 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + 1 / 20) n +
          (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F (a + 1 / 20) (n + 1) + 0)) = _
    simp [sub_eq_add_neg]
  · have ha : 1 / 2 ≤ a := not_lt.mp hlt
    have ha2 : 1 / 2 ≤ a + 1 / 20 := le_add_of_le_of_nonneg ha (by decide +kernel)
    rw [evalPoly_zero_of_ge F hF ha, evalPoly_zero_of_ge F hF ha2, sub_zero]
private theorem evalPoly_borel_lin (F : ℚ → ℕ → ℚ) (a : ℚ) (n : ℕ) (p0 p1 : ℚ) :
    evalPoly F a n (borel [p0, p1]) = p0 * F a n + p1 * F a (n + 1) := by
  change p0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + (p1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) + 0) = _
  simp
private theorem evalPoly_borel_pshift_lin (F : ℚ → ℕ → ℚ) (a x p0 p1 : ℚ) (n : ℕ) :
    evalPoly F a n (borel (pshift [p0, p1] x)) = (p0 + p1 * x) * F a n + p1 * F a (n + 1) := by
  have hsh : pshift [p0, p1] x = [p0 + p1 * x, p1, 0] := by
    change padd [p0] (pmul [x, 1] (padd [p1] (pmul [x, 1] []))) = _
    simp only [pmul_nil, pmul_cons, pscale_nil, pscale_cons, padd_nil_l, padd_cons_nil,
      padd_cons_cons, mul_zero, zero_add, add_zero, one_mul, mul_comm x p1]
  rw [hsh]
  change (p0 + p1 * x) * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
    (p1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
      (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) + 0)) = _
  simp
theorem nonneg_hatPcs (m : ℕ) : ∀ z ∈ hatPcs m, (0 : ℚ) ≤ z.1 := by
  have h20 : (0 : ℚ) ≤ 20 := by decide +kernel
  cases m with
  | zero =>
    intro z hz; change z ∈ [(1 / 20, [1, -20])] at hz
    simp only [List.mem_singleton] at hz; subst hz; decide +kernel
  | succ m' =>
    cases m' with
    | zero =>
      intro z hz; change z ∈ [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide +kernel
    | succ k =>
      intro z hz
      change z ∈ [((((k + 2 : ℕ) : ℚ) - 1) / 20, [((k + 2 : ℕ) : ℚ) - 1, -20]),
        (((k + 2 : ℕ) : ℚ) / 20, [-2 * ((k + 2 : ℕ) : ℚ), 40]),
        ((((k + 2 : ℕ) : ℚ) + 1) / 20, [((k + 2 : ℕ) : ℚ) + 1, -20])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine div_nonneg ?_ h20
        rw [Nat.cast_succ, add_sub_cancel_right]; exact Nat.cast_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _) h20
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel)) h20
theorem hasSpec_hatPcs (m : ℕ) : HasSpec (hatPcs m) (toSpec 1 (hatSpecZ m)) := by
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
      change (evalPoly F a n (borel [1, -20]) - evalPoly F (a + 1 / 20) n (borel (pshift [1, -20] (1 / 20))) + 0) =
        1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
          (1 * ((-20 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((20 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 1) + 0))
      rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin]
      simp; ring
    | succ m' =>
      cases m' with
      | zero =>
        change (evalPoly F a n (borel [-2, 40]) - evalPoly F (a + 1 / 20) n (borel (pshift [-2, 40] (1 / 20)))) +
          ((evalPoly F a n (borel [2, -20]) - evalPoly F (a + 2 / 20) n (borel (pshift [2, -20] (2 / 20)))) + 0) =
          1 * ((20 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (a + ((2 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        simp; ring
      | succ k =>
        change (evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) - 1, -20]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) - 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) - 1, -20] ((((k + 2 : ℕ) : ℚ) - 1) / 20)))) +
          ((evalPoly F a n (borel [-2 * ((k + 2 : ℕ) : ℚ), 40]) -
            evalPoly F (a + ((k + 2 : ℕ) : ℚ) / 20) n (borel (pshift [-2 * ((k + 2 : ℕ) : ℚ), 40] (((k + 2 : ℕ) : ℚ) / 20)))) +
          ((evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) + 1, -20]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) + 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) + 1, -20] ((((k + 2 : ℕ) : ℚ) + 1) / 20)))) + 0)) =
          1 * ((20 : ℤ) : ℚ) * F (a + ((k + 1 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (a + ((k + 2 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (a + ((k + 3 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin,
          evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        have hk1 : (((k + 2 : ℕ) : ℚ) - 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
        have hk3 : (((k + 2 : ℕ) : ℚ) + 1) = ((k + 3 : ℕ) : ℚ) := by push_cast; ring
        rw [hk1, hk3]
        set x1 : ℚ := ((k + 1 : ℕ) : ℚ)
        set x2 : ℚ := ((k + 2 : ℕ) : ℚ)
        set x3 : ℚ := ((k + 3 : ℕ) : ℚ)
        have hsum : x1 + (-2 * x2) + x3 = 0 := by simp [x1, x2, x3]; ring
        have h1 : x1 + (-20) * (x1 / 20) = 0 := by ring
        have h2 : -2 * x2 + 40 * (x2 / 20) = 0 := by ring
        have h3 : x3 + (-20) * (x3 / 20) = 0 := by ring
        rw [h1, h2, h3]
        simp only [zero_mul, zero_add, add_zero, one_mul, Int.cast_ofNat, Int.cast_neg]
        calc (x1 * F a n + (-20) * F a (n + 1) - (-20) * F (a + x1 / 20) (n + 1)) +
              ((-2 * x2 * F a n + 40 * F a (n + 1) - 40 * F (a + x2 / 20) (n + 1)) +
              (x3 * F a n + (-20) * F a (n + 1) - (-20) * F (a + x3 / 20) (n + 1)))
            = (x1 + (-2 * x2) + x3) * F a n +
                (20 * F (a + x1 / 20) (n + 1) + (-40 * F (a + x2 / 20) (n + 1) + 20 * F (a + x3 / 20) (n + 1))) := by ring
          _ = _ := by rw [hsum, zero_mul, zero_add]
  · exact hzero _ (nonneg_hatPcs m) (not_lt.mp hlt)
theorem nonneg_mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) (h : ∀ z ∈ ps, (0 : ℚ) ≤ z.1) :
    ∀ z ∈ mulTcPcs c ps, (0 : ℚ) ≤ z.1 := by
  induction c with
  | zero => exact h
  | succ c ih =>
    intro z hz
    have hmap : ∀ l : List (ℚ × List ℚ), (∀ y ∈ l, (0 : ℚ) ≤ y.1) →
        ∀ y ∈ mulTPcs l, (0 : ℚ) ≤ y.1 := by
      intro l hl; induction l with
      | nil => intro y hy; simp [mulTPcs] at hy
      | cons a as ihl =>
        intro y hy
        change y ∈ (a.1, 0 :: a.2) :: mulTPcs as at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hl a (List.mem_cons_self ..)
        · exact ihl (fun w hw => hl w (List.mem_cons_of_mem a hw)) y hy
    exact hmap _ ih z hz
private theorem evalPoly_borelFrom_pmono (F : ℚ → ℕ → ℚ) (a s : ℚ) (q : List ℚ) :
    ∀ (D n i : ℕ),
      evalPoly F a n (borelFrom i (pmul (pmono D s) q)) =
        s * evalPoly F a (n + D) (borelFrom (i + D) q)
  | 0, n, i => by
    change evalPoly F a n (borelFrom i (padd (pscale s q) [0])) = _
    rw [borelFrom_padd, borelFrom_pscale, evalPoly_padd, evalPoly_pscale]
    have hz : evalPoly F a n (borelFrom i [0]) = 0 := by
      change 0 * ((Nat.factorial i : ℕ) : ℚ) * F a n + 0 = 0; simp
    rw [hz, add_zero, Nat.add_zero, Nat.add_zero]
  | D + 1, n, i => by
    change evalPoly F a n (borelFrom i (padd (pscale 0 q) (0 :: pmul (pmono D s) q))) = _
    rw [borelFrom_padd, borelFrom_pscale, evalPoly_padd, evalPoly_pscale, zero_mul, zero_add]
    change 0 * ((Nat.factorial i : ℕ) : ℚ) * F a n +
      evalPoly F a (n + 1) (borelFrom (i + 1) (pmul (pmono D s) q)) = _
    rw [zero_mul, zero_mul, zero_add, evalPoly_borelFrom_pmono F a s q D (n + 1) (i + 1),
      Nat.add_right_comm n 1 D, Nat.add_right_comm i 1 D, Nat.add_assoc n D 1, Nat.add_assoc i D 1]
private theorem evalPoly_borelFrom_toRatList (F : ℚ → ℕ → ℚ) (a : ℚ) (D M S n : ℕ) :
    ∀ (zs : List ℤ) (r : ℕ),
      ((M : ℚ) / (D.factorial : ℚ)) * evalPoly F a (n + (D + r)) (borelFrom (D + r) (toRatList S zs)) =
        applySpecRaw (toSpec (1 / (S : ℚ)) (monoPsiGo D M r zs)) a n F
  | [], _ => by simp [toRatList, borelFrom, evalPoly, monoPsiGo, toSpec, applySpecRaw]
  | z :: zs, r => by
    have hcons : toRatList S (z :: zs) = ((z : ℚ) / (S : ℚ)) :: toRatList S zs := rfl
    rw [hcons]
    dsimp only [borelFrom, evalPoly, monoPsiGo]
    rw [mul_add]
    have hsh1 : n + (D + r) + 1 = n + (D + Nat.add r 1) := by change n + (D + r) + 1 = n + (D + (r + 1)); omega
    have hsh2 : D + r + 1 = D + Nat.add r 1 := by change D + r + 1 = D + (r + 1); omega
    rw [hsh1, hsh2, evalPoly_borelFrom_toRatList F a D M S n zs (Nat.add r 1)]
    have hfac : (((D + r).factorial : ℕ) : ℚ) = (D.factorial : ℚ) * (ascP D r : ℚ) := by
      rw [← fact_mul_ascP D r, Nat.cast_mul]
    have hdf0 : (D.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D)
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, mul_zero, zero_add]
    · simp only [hz, ↓reduceIte]
      change ((M : ℚ) / (D.factorial : ℚ)) * ((z : ℚ) / (S : ℚ) * (((D + r).factorial : ℕ) : ℚ) * F a (n + (D + r))) + _ =
        (1 / (S : ℚ)) * ((Int.mul z (Int.ofNat (Nat.mul M (ascP D r))) : ℤ) : ℚ) *
          F (a + ((0 : ℕ) : ℚ) / 20) (n + Nat.add D r) + _
      congr 1
      have ha0 : a + ((0 : ℕ) : ℚ) / 20 = a := by simp
      have hn0 : Nat.add D r = D + r := rfl
      have hzcast : ((Int.mul z (Int.ofNat (Nat.mul M (ascP D r))) : ℤ) : ℚ) =
          (z : ℚ) * ((M : ℚ) * (ascP D r : ℚ)) := by
        change ((z * ((M * ascP D r : ℕ) : ℤ) : ℤ) : ℚ) = _
        push_cast; ring
      rw [ha0, hn0, hzcast, hfac]
      have hcancel : ((M : ℚ) / (D.factorial : ℚ)) * ((z : ℚ) / (S : ℚ) * ((D.factorial : ℚ) * (ascP D r : ℚ))) =
          (1 / (S : ℚ)) * ((z : ℚ) * ((M : ℚ) * (ascP D r : ℚ))) := by
        calc ((M : ℚ) / (D.factorial : ℚ)) * ((z : ℚ) / (S : ℚ) * ((D.factorial : ℚ) * (ascP D r : ℚ)))
            = (((M : ℚ) / (D.factorial : ℚ)) * (D.factorial : ℚ)) * (((z : ℚ) / (S : ℚ)) * (ascP D r : ℚ)) := by ring
          _ = (M : ℚ) * (((z : ℚ) / (S : ℚ)) * (ascP D r : ℚ)) := by rw [div_mul_cancel₀ _ hdf0]
          _ = (1 / (S : ℚ)) * ((z : ℚ) * ((M : ℚ) * (ascP D r : ℚ))) := by ring
      rw [← mul_assoc ((M : ℚ) / (D.factorial : ℚ)), hcancel]
theorem hasSpec_monoPsi (D M S : ℕ) (zs : List ℤ) :
    HasSpec [(1 / 2, pmul (pmono D ((M : ℚ) / (D.factorial : ℚ))) (toRatList S zs))]
      (toSpec (1 / (S : ℚ)) (monoPsiSpecZ D M zs)) :=
  hasSpec_half _ _ fun a n F => by
    rw [borel_eq_borelFrom, evalPoly_borelFrom_pmono, zero_add]
    simpa [monoPsiSpecZ, Nat.add_zero] using evalPoly_borelFrom_toRatList F a D M S n zs 0
theorem hasSpec_kq :
    HasSpec [(1, kq)] (toSpec (1 / ((696150000000000 : ℕ) : ℚ)) (monoPsiSpecZ 0 1 kqInts)) := by
  intro a n F ha hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have ha1 : (1 / 2 : ℚ) ≤ a + 1 := by linarith
  rw [evalPoly_zero_of_ge F hF ha1, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · rw [kq_eq_ints, borel_eq_borelFrom]
    have h0 := evalPoly_borelFrom_toRatList F a 0 1 696150000000000 n kqInts 0
    simpa [monoPsiSpecZ] using h0
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel kq)
theorem fzIsZero_iff_toQ (x : FracZ) : fzIsZero x = true ↔ fzToQ x = 0 := by
  constructor
  · exact fzToQ_of_isZero
  · intro h0
    by_cases hz : fzIsZero x = true
    · exact hz
    · obtain ⟨h1, h2⟩ := fz_ne_zero_of_not_isZero hz
      unfold fzToQ at h0
      exact absurd h0 (div_ne_zero (Int.cast_ne_zero.mpr h1) (Nat.cast_ne_zero.mpr h2))
def Eq0Z (m : ℕ) : FracZ := (1, Nat.mul (Nat.pow 2 m) (factF m))
theorem fzToQ_Eq0Z (m : ℕ) : fzToQ (Eq0Z m) = Eq0 m (1 / 2) := by
  unfold Eq0Z Eq0 fzToQ
  change (1 : ℚ) / ((2 ^ m * factF m : ℕ) : ℚ) = (1 / 2 : ℚ) ^ m / ((Nat.factorial m : ℕ) : ℚ)
  rw [factF_eq m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_div]
private def applyAt (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  Distinct67.onNat k fun k => Distinct67.onNat n fun n =>
    applySpecZ sp k n F
private theorem applyAt_eq (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) :
    applyAt sp k n F = applySpecZ sp k n F := by
  simp only [applyAt, Distinct67.onNat_eq]
def oneEZZ (m scD : ℕ) (sp : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp with
  | [] => fzZero
  | _ =>
    let N := m + 1 + spMaxD sp
    Distinct67.onNat N fun N =>
    let num := applyAt sp 0 (m + 1) (evalEZ N)
    (num, Nat.mul scD (Nat.mul (pow20F N) (factF N)))
theorem fzToQ_oneEZZ (m scD : ℕ) (sp : List (ℕ × ℕ × ℤ)) :
    fzToQ (oneEZZ m scD sp) = oneEZ m (1 / (scD : ℚ)) sp := by
  cases sp with
  | nil => simp [oneEZZ, oneEZ, fzZero, fzToQ]
  | cons x xs =>
    unfold oneEZZ oneEZ fzToQ
    simp only [Distinct67.onNat_eq, applyAt_eq]
    set N := m + 1 + spMaxD (x :: xs)
    set num := applySpecZ (x :: xs) 0 (m + 1) (evalEZ N)
    change (num : ℚ) / ((scD * (pow20F N * factF N) : ℕ) : ℚ) =
      (1 / (scD : ℚ)) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
    push_cast; ring
def twoEZZ (m scD1 : ℕ) (sp1 : List (ℕ × ℕ × ℤ)) (scD2 : ℕ) (sp2 : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp1, sp2 with
  | [], _ => fzZero
  | _, [] => fzZero
  | _, _ =>
    let N := m + 2 + spMaxD sp1 + spMaxD sp2
    Distinct67.onNat N fun N =>
    let num := applyAt sp1 0 (m + 2) fun k1 n1 => applyAt sp2 k1 n1 (evalEZ N)
    (num, Nat.mul (Nat.mul scD1 scD2) (Nat.mul (pow20F N) (factF N)))
theorem fzToQ_twoEZZ (m scD1 : ℕ) (sp1 : List (ℕ × ℕ × ℤ)) (scD2 : ℕ) (sp2 : List (ℕ × ℕ × ℤ)) :
    fzToQ (twoEZZ m scD1 sp1 scD2 sp2) = twoEZ m (1 / (scD1 : ℚ)) sp1 (1 / (scD2 : ℚ)) sp2 := by
  cases sp1 with
  | nil => simp [twoEZZ, twoEZ, fzZero, fzToQ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil => simp [twoEZZ, twoEZ, fzZero, fzToQ]
    | cons x2 xs2 =>
      unfold twoEZZ twoEZ fzToQ
      simp only [Distinct67.onNat_eq, applyAt_eq]
      set N := m + 2 + spMaxD (x1 :: xs1) + spMaxD (x2 :: xs2)
      set num := applySpecZ (x1 :: xs1) 0 (m + 2) fun k1 n1 => applySpecZ (x2 :: xs2) k1 n1 (evalEZ N)
      change (num : ℚ) / (((scD1 * scD2) * (pow20F N * factF N) : ℕ) : ℚ) =
        ((1 / (scD1 : ℚ)) * (1 / (scD2 : ℚ))) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
      push_cast; ring
def oneEZPairZ (m : ℕ) (a b : ℤ) (scD : ℕ) (sp : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp with
  | [] => fzZero
  | _ =>
    let N := m + 2 + spMaxD sp
    Distinct67.onNat N fun N =>
    let fN := factF N
    let num := applyAt sp 0 (m + 1) (evalEZPair N fN a b)
    (num, Nat.mul scD (Nat.mul (pow20F N) fN))
theorem fzToQ_oneEZPairZ {ps : List (ℚ × List ℚ)} {scD : ℕ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec (1 / (scD : ℚ)) sp)) (m : ℕ) (a b : ℤ) :
    fzToQ (oneEZPairZ m a b scD sp) = (a : ℚ) * oneE m ps + (b : ℚ) * oneE (m + 1) ps := by
  rw [← oneEZPair_eq h m a b]
  cases sp with
  | nil => simp [oneEZPairZ, oneEZPair, fzZero, fzToQ]
  | cons x xs =>
    unfold oneEZPairZ oneEZPair fzToQ
    simp only [Distinct67.onNat_eq, applyAt_eq]
    set N := m + 2 + spMaxD (x :: xs)
    set fN := factF N
    set num := applySpecZ (x :: xs) 0 (m + 1) (evalEZPair N fN a b)
    change (num : ℚ) / ((scD * (pow20F N * fN) : ℕ) : ℚ) =
      (1 / (scD : ℚ)) * ((num : ℚ) / ((pow20F N * fN : ℕ) : ℚ))
    push_cast; ring
def twoEZPairZ (m : ℕ) (a b : ℤ) (scD1 : ℕ) (sp1 : List (ℕ × ℕ × ℤ))
    (scD2 : ℕ) (sp2 : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp1, sp2 with
  | [], _ => fzZero
  | _, [] => fzZero
  | _, _ =>
    let N := m + 3 + spMaxD sp1 + spMaxD sp2
    Distinct67.onNat N fun N =>
    let fN := factF N
    let num := applyAt sp1 0 (m + 2) fun k1 n1 => applyAt sp2 k1 n1 (evalEZPair N fN a b)
    (num, Nat.mul (Nat.mul scD1 scD2) (Nat.mul (pow20F N) fN))
theorem fzToQ_twoEZPairZ {ps1 ps2 : List (ℚ × List ℚ)} {scD1 scD2 : ℕ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec (1 / (scD1 : ℚ)) sp1))
    (h2 : HasSpec ps2 (toSpec (1 / (scD2 : ℚ)) sp2))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (m : ℕ) (a b : ℤ) :
    fzToQ (twoEZPairZ m a b scD1 sp1 scD2 sp2) =
      (a : ℚ) * twoE m ps1 ps2 + (b : ℚ) * twoE (m + 1) ps1 ps2 := by
  cases sp1 with
  | nil =>
    rw [twoE_eq_twoEZ h1 h2 hp1 m, twoE_eq_twoEZ h1 h2 hp1 (m + 1)]
    simp [twoEZPairZ, twoEZ, fzZero, fzToQ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      rw [twoE_eq_twoEZ h1 h2 hp1 m, twoE_eq_twoEZ h1 h2 hp1 (m + 1),
          twoEZ_nil_right, twoEZ_nil_right]
      simp [twoEZPairZ, fzZero, fzToQ]
    | cons x2 xs2 =>
      rw [← applySpecZ2_pair_eq h1 h2 hp1 m (m + 3 + spMaxD (x1 :: xs1) + spMaxD (x2 :: xs2)) a b le_rfl]
      unfold twoEZPairZ fzToQ
      simp only [Distinct67.onNat_eq, applyAt_eq]
      set N := m + 3 + spMaxD (x1 :: xs1) + spMaxD (x2 :: xs2)
      set num := applySpecZ (x1 :: xs1) 0 (m + 2) fun k1 n1 => applySpecZ (x2 :: xs2) k1 n1 (evalEZPair N (factF N) a b)
      change (num : ℚ) / (((scD1 * scD2) * (pow20F N * factF N) : ℕ) : ℚ) =
        ((1 / (scD1 : ℚ)) * (1 / (scD2 : ℚ))) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
      push_cast; ring
def t11FusedZ (scD1 scD2 : ℕ) (sp1 sp2 sp1c sp2c : List (ℕ × ℕ × ℤ)) (j c : ℕ) : FracZ :=
  match sp1, sp2 with
  | [], _ => fzZero
  | _, [] => fzZero
  | _, _ =>
    let N := Nat.max (c + j + 4 + spMaxD sp1 + spMaxD sp2)
               (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2) (j + 3 + spMaxD sp1 + spMaxD sp2c))
    Distinct67.onNat N fun N =>
    let fN := factF N
    let fjZ : ℤ := Int.ofNat (factF j)
    let fcjZ : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
    let p20c : ℤ := Int.ofNat (pow20F c)
    let F_mk := evalEZPair N fN 1 2
    let F_un := evalEZPair N fN (Int.neg (Int.mul 2 fcjZ)) (Int.mul (Int.sub (Int.ofNat c) 1) fcjZ)
    let s1 := applyAt sp1c 0 (j + 2) fun k1 n1 => applyAt sp2 k1 n1 F_mk
    let s2 := applyAt sp1 0 (j + 2) fun k1 n1 => applyAt sp2c k1 n1 F_mk
    let s3 := applyAt sp1 0 (c + j + 3) fun k1 n1 => applyAt sp2 k1 n1 F_un
    let num := Int.add (Int.neg (Int.mul fjZ (Int.add s1 s2))) (Int.mul p20c s3)
    (num, Nat.mul (Nat.mul scD1 scD2) (Nat.mul (Nat.mul 2 (pow20F (N + c))) fN))
theorem fzToQ_t11FusedZ (scD1 scD2 : ℕ) (sp1 sp2 sp1c sp2c : List (ℕ × ℕ × ℤ)) (j c : ℕ) :
    fzToQ (t11FusedZ scD1 scD2 sp1 sp2 sp1c sp2c j c) =
      t11Fused (1 / (scD1 : ℚ)) (1 / (scD2 : ℚ)) sp1 sp2 sp1c sp2c j c := by
  cases sp1 with
  | nil => simp [t11FusedZ, t11Fused, fzZero, fzToQ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil => simp [t11FusedZ, t11Fused, fzZero, fzToQ]
    | cons x2 xs2 =>
      unfold t11FusedZ t11Fused fzToQ
      simp only [Distinct67.onNat_eq, applyAt_eq]
      set N := Nat.max (c + j + 4 + spMaxD (x1 :: xs1) + spMaxD (x2 :: xs2))
        (Nat.max (j + 3 + spMaxD sp1c + spMaxD (x2 :: xs2)) (j + 3 + spMaxD (x1 :: xs1) + spMaxD sp2c))
      change _ / (((scD1 * scD2) * ((2 * pow20F (N + c)) * factF N) : ℕ) : ℚ) =
        ((1 / (scD1 : ℚ)) * (1 / (scD2 : ℚ))) * (_ / (((2 * pow20F (N + c)) * factF N : ℕ) : ℚ))
      push_cast; ring
theorem mulTcSpecZ_prune (c : ℕ) (sp : List (ℕ × ℕ × ℤ)) :
    mulTcSpecZ c (pruneSpecZ sp) = mulTcSpecZ c sp := by
  have hpp : pruneSpecZ (pruneSpecZ sp) = pruneSpecZ sp := by
    induction sp with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.1 < 10
      · simp [pruneSpecZ, h, ih]
      · simp [pruneSpecZ, h, ih]
  induction c with
  | zero => exact hpp
  | succ c' ih => change mulTSpecZ (mulTcSpecZ c' (pruneSpecZ sp)) = mulTSpecZ (mulTcSpecZ c' sp); rw [ih]
theorem inv_scD_pow20 (scD c : ℕ) :
    (1 / ((Nat.mul scD (pow20F c) : ℕ) : ℚ)) = (1 / (scD : ℚ)) / (20 : ℚ) ^ c := by
  change (1 : ℚ) / ((scD * pow20F c : ℕ) : ℚ) = _
  rw [pow20F_eq c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]
structure JFastZ where
  m0 : FracZ
  m1 : FracZ
  m2 : FracZ
  scD : ℕ
  sp : List (ℕ × ℕ × ℤ)
structure JFastZOK (ps : List (ℚ × List ℚ)) (jf : JFastZ) : Prop where
  hm0 : fzToQ jf.m0 = momJ ps (wJ 0)
  hm1 : fzToQ jf.m1 = momJ ps (wJ 1)
  hm2 : fzToQ jf.m2 = momJ ps (wJ 2)
  hsp : HasSpec ps (toSpec (1 / (jf.scD : ℚ)) jf.sp)
  hnn : ∀ z ∈ ps, (0 : ℚ) ≤ z.1
def detGMFast0Z (j c : ℕ) : FracZ :=
  let fcj : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
  fzAdd (fzMul (Int.neg fcj, 1) (Eq0Z (c + j + 1)))
        (fzMul (Int.mul (Int.sub (Int.ofNat c) 1) fcj, 2) (Eq0Z (c + j + 2)))
def detGMFast1Z (jf : JFastZ) (j c : ℕ) : FracZ :=
  let sp := pruneSpecZ jf.sp
  let sp_c := mulTcSpecZ c jf.sp
  let scD_c := Nat.mul jf.scD (pow20F c)
  let fj : ℤ := Int.ofNat (factF j)
  let fcj : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
  let c2 : FracZ := (Int.mul (Int.sub (Int.ofNat c) 1) fcj, 2)
  let t0 := fzAdd (fzMul (fcj, 1) (fzMul (fzSub jf.m2 jf.m0) (Eq0Z (c + j + 1))))
                  (fzMul c2 (fzMul jf.m0 (Eq0Z (c + j + 2))))
  let mPart := fzMul (Int.neg fj, 2) (oneEZPairZ j 1 2 scD_c sp_c)
  let uPart := fzMul (fcj, 2) (oneEZPairZ (c + j + 1) (-2) (Int.sub (Int.ofNat c) 1) jf.scD sp)
  fzSub t0 (fzAdd mPart uPart)
def detGMFast2Z (jf1 jf2 : JFastZ) (j c : ℕ) : FracZ :=
  let sp1 := pruneSpecZ jf1.sp
  let sp2 := pruneSpecZ jf2.sp
  let sp1c := mulTcSpecZ c jf1.sp
  let sp2c := mulTcSpecZ c jf2.sp
  let scD1c := Nat.mul jf1.scD (pow20F c)
  let scD2c := Nat.mul jf2.scD (pow20F c)
  let fj : FracZ := (Int.ofNat (factF j), 1)
  let fcj : FracZ := (Int.ofNat (Nat.mul (factF c) (factF j)), 1)
  let c2 : FracZ := (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))), 2)
  let t00 :=
    fzAdd (fzMul fcj (fzMul (fzAdd (fzAdd (fzMul (fzNeg jf1.m0) jf2.m0) (fzMul jf1.m2 jf2.m0)) (fzMul jf1.m0 jf2.m2)) (Eq0Z (c + j + 1))))
          (fzMul c2 (fzMul (fzMul jf1.m0 jf2.m0) (Eq0Z (c + j + 2))))
  let t10 :=
    fzAdd (fzAdd (fzNeg (fzMul fj (fzAdd (fzMul jf2.m1 (oneEZZ j scD1c sp1c)) (fzMul (fzSub jf2.m0 jf2.m2) (oneEZZ (j + 1) scD1c sp1c)))))
                 (fzMul fcj (fzMul (fzSub jf2.m2 jf2.m0) (oneEZZ (c + j + 1) jf1.scD sp1))))
          (fzMul c2 (fzMul jf2.m0 (oneEZZ (c + j + 2) jf1.scD sp1)))
  let t01 :=
    fzAdd (fzAdd (fzNeg (fzMul fj (fzAdd (fzMul jf1.m1 (oneEZZ j scD2c sp2c)) (fzMul (fzSub jf1.m0 jf1.m2) (oneEZZ (j + 1) scD2c sp2c)))))
                 (fzMul fcj (fzMul (fzSub jf1.m2 jf1.m0) (oneEZZ (c + j + 1) jf2.scD sp2))))
          (fzMul c2 (fzMul jf1.m0 (oneEZZ (c + j + 2) jf2.scD sp2)))
  let t11 := t11FusedZ jf1.scD jf2.scD sp1 sp2 sp1c sp2c j c
  fzAdd (fzSub (fzSub t00 t10) t01) t11
private theorem sumN_0 (F : ℕ → ℚ) : sumN 0 F = 0 := rfl
private theorem sumN_succ (n : ℕ) (F : ℕ → ℚ) : sumN (n + 1) F = sumN n F + F n := rfl
private theorem w0_0 : w0 0 = 1 := rfl
private theorem w0_1 : w0 1 = 1 / 2 := rfl
private theorem w0_2 : w0 2 = 0 := rfl
private theorem bdata_E (k w : ℕ) : bdata LD.E k w = BD.a (w0 w) := rfl
private theorem bdata_J_0 (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) := rfl
private theorem bdata_J_1 (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 1 w = BD.r (w0 w) ps := rfl
private theorem bdataM_E (c k w : ℕ) : bdataM LD.E c k w = BD.a 0 := rfl
private theorem bdataM_J_0 (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 0 w = BD.a 0 := rfl
private theorem bdataM_J_1 (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 1 w = BD.r (w0 w) (mulTcPcs c ps) := rfl
private theorem tensE_aa (m : ℕ) (a1 a2 : ℚ) : tensE m (BD.a a1) (BD.a a2) = a1 * a2 * Eq0 m (1 / 2) := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ar (m : ℕ) (a1 s2 : ℚ) (r2 : List (ℚ × List ℚ)) : tensE m (BD.a a1) (BD.r s2 r2) = a1 * s2 * oneE m r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ra (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (a2 : ℚ) : tensE m (BD.r s1 r1) (BD.a a2) = a2 * s1 * oneE m r1 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_rr (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (s2 : ℚ) (r2 : List (ℚ × List ℚ)) :
    tensE m (BD.r s1 r1) (BD.r s2 r2) = s1 * s2 * twoE m r1 r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
theorem detGM_eq_detGMFast0Z (j c : ℕ) : detGM LD.E LD.E j c = fzToQ (detGMFast0Z j c) := by
  unfold detGM detGMFast0Z
  simp only [LD.deg, sumN_succ, sumN_0, Nat.choose_zero_right, Nat.choose_self,
    termGM, termXE, bdata_E, bdataM_E, tensE_aa, w0_0, w0_1, w0_2,
    fzToQ_add, fzToQ_mul, fzToQ_Eq0Z]
  unfold fzToQ
  change _ = ((-(factF c * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) * _ +
    ((((c : ℤ) - 1) * (factF c * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) * _
  rw [factF_eq c, factF_eq j]
  push_cast; ring
theorem detGM_eq_detGMFast1Z {ps : List (ℚ × List ℚ)} {jf : JFastZ}
    (h : JFastZOK ps jf) (j c : ℕ) :
    detGM (LD.J ps) LD.E j c = fzToQ (detGMFast1Z jf j c) := by
  have hp : HasSpec ps (toSpec (1 / (jf.scD : ℚ)) (pruneSpecZ jf.sp)) := hasSpec_prune h.hsp
  have hsc : HasSpec (mulTcPcs c ps) (toSpec (1 / ((Nat.mul jf.scD (pow20F c) : ℕ) : ℚ)) (mulTcSpecZ c jf.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c h.hsp
  unfold detGM detGMFast1Z
  dsimp only
  simp only [LD.deg, sumN_succ, sumN_0, Nat.choose_zero_right, Nat.choose_self,
    termGM, termXE, bdata_E, bdata_J_0, bdata_J_1,
    bdataM_E, bdataM_J_0, bdataM_J_1, tensE_aa, tensE_ra, w0_0, w0_1, w0_2,
    fzToQ_sub, fzToQ_add, fzToQ_mul, fzToQ_Eq0Z]
  rw [fzToQ_oneEZPairZ hsc j 1 2,
      fzToQ_oneEZPairZ hp (c + j + 1) (-2) (Int.sub (Int.ofNat c) 1),
      h.hm0, h.hm2]
  have hf1 : fzToQ (Int.ofNat (Nat.mul (factF c) (factF j)), 1) = ((c.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq c, factF_eq j]; push_cast; ring
  have hf2 : fzToQ (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))), 2) =
      ((c : ℚ) - 1) / 2 * ((c.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change ((((c : ℤ) - 1) * (factF c * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c, factF_eq j]; push_cast; ring
  have hf3 : fzToQ (Int.neg (Int.ofNat (factF j)), 2) = -((j.factorial : ℚ) / 2) := by
    unfold fzToQ; change ((-(factF j : ℤ) : ℤ) : ℚ) / (2 : ℕ) = _; rw [factF_eq j]; push_cast; ring
  have hf4 : fzToQ (Int.ofNat (Nat.mul (factF c) (factF j)), 2) = ((c.factorial * j.factorial : ℕ) : ℚ) / 2 := by
    unfold fzToQ; change (((factF c * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _; rw [factF_eq c, factF_eq j]; push_cast; ring
  have hcsub : ((Int.sub (Int.ofNat c) 1 : ℤ) : ℚ) = (c : ℚ) - 1 := by
    change (((c : ℤ) - 1 : ℤ) : ℚ) = _; push_cast; ring
  rw [hf1, hf2, hf3, hf4, hcsub]
  push_cast; ring
theorem detGM_eq_detGMFast2Z {ps1 ps2 : List (ℚ × List ℚ)} {jf1 jf2 : JFastZ}
    (h1 : JFastZOK ps1 jf1) (h2 : JFastZOK ps2 jf2) (j c : ℕ) :
    detGM (LD.J ps1) (LD.J ps2) j c = fzToQ (detGMFast2Z jf1 jf2 j c) := by
  have hp1 : HasSpec ps1 (toSpec (1 / (jf1.scD : ℚ)) (pruneSpecZ jf1.sp)) := hasSpec_prune h1.hsp
  have hp2 : HasSpec ps2 (toSpec (1 / (jf2.scD : ℚ)) (pruneSpecZ jf2.sp)) := hasSpec_prune h2.hsp
  have hc1q : HasSpec (mulTcPcs c ps1) (toSpec ((1 / (jf1.scD : ℚ)) / (20 : ℚ) ^ c) (mulTcSpecZ c (pruneSpecZ jf1.sp))) := by
    rw [mulTcSpecZ_prune]; exact hasSpec_mulTc c h1.hsp
  have hc2q : HasSpec (mulTcPcs c ps2) (toSpec ((1 / (jf2.scD : ℚ)) / (20 : ℚ) ^ c) (mulTcSpecZ c (pruneSpecZ jf2.sp))) := by
    rw [mulTcSpecZ_prune]; exact hasSpec_mulTc c h2.hsp
  have hc1 : HasSpec (mulTcPcs c ps1) (toSpec (1 / ((Nat.mul jf1.scD (pow20F c) : ℕ) : ℚ)) (mulTcSpecZ c jf1.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c h1.hsp
  have hc2 : HasSpec (mulTcPcs c ps2) (toSpec (1 / ((Nat.mul jf2.scD (pow20F c) : ℕ) : ℚ)) (mulTcSpecZ c jf2.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c h2.hsp
  have hnn1c : ∀ z ∈ mulTcPcs c ps1, (0 : ℚ) ≤ z.1 := nonneg_mulTcPcs c ps1 h1.hnn
  unfold detGM detGMFast2Z
  dsimp only
  simp only [LD.deg, sumN_succ, sumN_0, Nat.choose_zero_right, Nat.choose_self,
    termGM, termXE, bdata_J_0, bdata_J_1,
    bdataM_J_0, bdataM_J_1, tensE_aa, tensE_ar, tensE_ra, tensE_rr, w0_0, w0_1, w0_2,
    fzToQ_sub, fzToQ_add, fzToQ_mul, fzToQ_neg, fzToQ_Eq0Z, fzToQ_oneEZZ, fzToQ_t11FusedZ]
  rw [← mulTcSpecZ_prune c jf1.sp, ← mulTcSpecZ_prune c jf2.sp,
      t11Fused_eq hp1 hp2 hc1q hc2q h1.hnn hnn1c j,
      mulTcSpecZ_prune c jf1.sp, mulTcSpecZ_prune c jf2.sp]
  rw [← oneE_eq_oneEZ hc1 j, ← oneE_eq_oneEZ hc1 (j + 1),
      ← oneE_eq_oneEZ hp1 (c + j + 1), ← oneE_eq_oneEZ hp1 (c + j + 2),
      ← oneE_eq_oneEZ hc2 j, ← oneE_eq_oneEZ hc2 (j + 1),
      ← oneE_eq_oneEZ hp2 (c + j + 1), ← oneE_eq_oneEZ hp2 (c + j + 2),
      h1.hm0, h1.hm1, h1.hm2, h2.hm0, h2.hm1, h2.hm2]
  have hfj : fzToQ (Int.ofNat (factF j), 1) = (j.factorial : ℚ) := by
    unfold fzToQ; change ((factF j : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq j]; push_cast; ring
  have hfcj : fzToQ (Int.ofNat (Nat.mul (factF c) (factF j)), 1) = ((c.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq c, factF_eq j]; push_cast; ring
  have hc2' : fzToQ (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))), 2) =
      ((c : ℚ) - 1) / 2 * ((c.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change ((((c : ℤ) - 1) * (factF c * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c, factF_eq j]; push_cast; ring
  rw [hfj, hfcj, hc2']
  push_cast; ring
def jFastZOf (i : ℕ) : Option JFastZ :=
  if i = 0 then some ⟨momJZF 0 0, momJZF 0 1, momJZF 0 2, 1, [(0, 0, 1)]⟩
  else if i = 1 then some ⟨momJZF 1 0, momJZF 1 1, momJZF 1 2, 1, [(0, 1, 1)]⟩
  else if i = 2 then some ⟨momJZF 2 0, momJZF 2 1, momJZF 2 2, 3, [(0, 0, 3), (0, 1, 2), (0, 2, -8)]⟩
  else if i = 3 then some ⟨momJZF 3 0, momJZF 3 1, momJZF 3 2, 1, [(0, 3, 6)]⟩
  else if 8 ≤ i ∧ i < 27 then some ⟨momJZF i 0, momJZF i 1, momJZF i 2, 1, hatSpecZ (hnode (i - 8))⟩
  else if i = 27 then some ⟨momJZF 27 0, momJZF 27 1, momJZF 27 2, 696150000000000, monoPsiSpecZ 0 1 kqInts⟩
  else if i = 28 then some ⟨momJZF 28 0, momJZF 28 1, momJZF 28 2, 1, c01SpecZ⟩
  else none
private noncomputable def jFastZMomsB (i : ℕ) : Bool :=
  match ldOf20 kq i with
  | LD.J ps =>
      decide (fzToQ (momJZF i 0) = momJ ps (wJ 0)) &&
      decide (fzToQ (momJZF i 1) = momJ ps (wJ 1)) &&
      decide (fzToQ (momJZF i 2) = momJ ps (wJ 2))
  | _ => true
private theorem jFastZ_moms_chk : ∀ i < 27, jFastZMomsB i = true := by decide +kernel
private theorem jFastZ_moms_lt27 {i : ℕ} (hi : i < 27) {ps : List (ℚ × List ℚ)}
    (hld : ldOf20 kq i = LD.J ps) :
    fzToQ (momJZF i 0) = momJ ps (wJ 0) ∧
    fzToQ (momJZF i 1) = momJ ps (wJ 1) ∧
    fzToQ (momJZF i 2) = momJ ps (wJ 2) := by
  have h := jFastZ_moms_chk i hi
  unfold jFastZMomsB at h
  rw [hld] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
private theorem jFastZ_moms_28 :
    fzToQ (momJZF 28 0) = momJ [(1 / 20, [1])] (wJ 0) ∧
    fzToQ (momJZF 28 1) = momJ [(1 / 20, [1])] (wJ 1) ∧
    fzToQ (momJZF 28 2) = momJ [(1 / 20, [1])] (wJ 2) := by decide +kernel
theorem jFastZOf_sound {i : ℕ} {jf : JFastZ} (h : jFastZOf i = some jf) :
    ∃ ps, ldOf20 kq i = LD.J ps ∧ JFastZOK ps jf := by
  by_cases h0 : i = 0
  · subst h0; simp only [jFastZOf, ↓reduceIte] at h; injection h with heq; subst heq
    have hm := jFastZ_moms_lt27 (i := 0) (by decide) (ps := [(1 / 2, [1])]) rfl
    exact ⟨_, rfl, ⟨hm.1, hm.2.1, hm.2.2, by simpa using hasSpec_j0,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  by_cases h1 : i = 1
  · subst h1; simp only [jFastZOf, ↓reduceIte, Nat.one_ne_zero] at h; injection h with heq; subst heq
    have hm := jFastZ_moms_lt27 (i := 1) (by decide) (ps := [(1 / 2, [0, 1])]) rfl
    exact ⟨_, rfl, ⟨hm.1, hm.2.1, hm.2.2, by simpa using hasSpec_j1,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  by_cases h2 : i = 2
  · subst h2; simp only [jFastZOf, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h; injection h with heq; subst heq
    have hm := jFastZ_moms_lt27 (i := 2) (by decide) (ps := [(1 / 2, [1, 2 / 3, -4 / 3])]) rfl
    exact ⟨_, rfl, ⟨hm.1, hm.2.1, hm.2.2, by simpa using hasSpec_j2,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  by_cases h3 : i = 3
  · subst h3; simp only [jFastZOf, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff] at h; injection h with heq; subst heq
    have hm := jFastZ_moms_lt27 (i := 3) (by decide) (ps := [(1 / 2, [0, 0, 0, 1])]) rfl
    exact ⟨_, rfl, ⟨hm.1, hm.2.1, hm.2.2, by simpa using hasSpec_j3,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  by_cases hhat : 8 ≤ i ∧ i < 27
  · simp only [jFastZOf, h0, h1, h2, h3, hhat, ↓reduceIte] at h; injection h with heq; subst heq
    have hne28 : i ≠ 28 := by omega
    have hne47 : i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by omega
    have hld : ldOf20 kq i = LD.J (hatPcs (hnode (i - 8))) := by
      simp [ldOf20, ldOf, hne28, h0, h1, h2, h3, hne47, hhat.2]
    have hm := jFastZ_moms_lt27 hhat.2 hld
    exact ⟨_, hld, ⟨hm.1, hm.2.1, hm.2.2, by simpa using hasSpec_hatPcs (hnode (i - 8)), nonneg_hatPcs _⟩⟩
  by_cases h27 : i = 27
  · subst h27
    have h27eq : jFastZOf 27 = some ⟨momJZF 27 0, momJZF 27 1, momJZF 27 2, 696150000000000, monoPsiSpecZ 0 1 kqInts⟩ := by
      unfold jFastZOf; simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, not_lt_of_ge (le_refl 27), and_false]
    have hjf : jf = ⟨momJZF 27 0, momJZF 27 1, momJZF 27 2, 696150000000000, monoPsiSpecZ 0 1 kqInts⟩ :=
      Option.some.inj (h.symm.trans h27eq)
    rw [hjf]
    have hld : ldOf20 kq 27 = LD.J [(1, kq)] := rfl
    exact ⟨_, hld, ⟨(kq_momJ_eq (by decide)).symm, (kq_momJ_eq (by decide)).symm, (kq_momJ_eq (by decide)).symm,
      hasSpec_kq, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  by_cases h28 : i = 28
  · subst h28
    have hjf : jf = ⟨momJZF 28 0, momJZF 28 1, momJZF 28 2, 1, c01SpecZ⟩ :=
      Option.some.inj h.symm
    rw [hjf]
    exact ⟨_, rfl, ⟨jFastZ_moms_28.1, jFastZ_moms_28.2.1, jFastZ_moms_28.2.2,
      by simpa using hasSpec_c01, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; norm_num⟩⟩
  · unfold jFastZOf at h
    simp only [h0, h1, h2, h3, hhat, h27, h28, ↓reduceIte] at h
    cases h
inductive BDZ where
  | a : FracZ → BDZ
  | r : FracZ → ℕ → List (ℕ × ℕ × ℤ) → BDZ
def BDZRel : BD → BDZ → Prop
  | BD.a x, BDZ.a y => x = fzToQ y
  | BD.r s ps, BDZ.r s' scD sp =>
      s = fzToQ s' ∧ HasSpec ps (toSpec (1 / (scD : ℚ)) sp) ∧ (∀ z ∈ ps, (0 : ℚ) ≤ z.1)
  | _, _ => False
def tensEZ (m : ℕ) (d1 d2 : BDZ) : FracZ :=
  match d1 with
  | BDZ.a a1 =>
    if fzIsZero a1 then fzZero else
    match d2 with
    | BDZ.a a2 => if fzIsZero a2 then fzZero else fzMul (fzMul a1 a2) (Eq0Z m)
    | BDZ.r s2 scD2 sp2 =>
      if fzIsZero s2 then fzZero else fzMul (fzMul a1 s2) (oneEZZ m scD2 sp2)
  | BDZ.r s1 scD1 sp1 =>
    if fzIsZero s1 then fzZero else
    match d2 with
    | BDZ.a a2 => if fzIsZero a2 then fzZero else fzMul (fzMul a2 s1) (oneEZZ m scD1 sp1)
    | BDZ.r s2 scD2 sp2 =>
      if fzIsZero s2 then fzZero else fzMul (fzMul s1 s2) (twoEZZ m scD1 sp1 scD2 sp2)
theorem tensE_eq_tensEZ (m : ℕ) {d1 d2 : BD} {d1' d2' : BDZ}
    (h1 : BDZRel d1 d1') (h2 : BDZRel d2 d2') :
    tensE m d1 d2 = fzToQ (tensEZ m d1' d2') := by
  rcases d1 with a1 | ⟨s1, ps1⟩ | ⟨_, _, _⟩ <;>
  rcases d1' with a1' | ⟨s1', scD1, sp1⟩ <;>
  rcases d2 with a2 | ⟨s2, ps2⟩ | ⟨_, _, _⟩ <;>
  rcases d2' with a2' | ⟨s2', scD2, sp2⟩ <;>
  simp only [BDZRel] at h1 h2 <;>
  try contradiction
  · subst h1; subst h2; dsimp only [tensE, tensEZ]
    by_cases hz1 : fzIsZero a1' = true
    · have hq1 := (fzIsZero_iff_toQ a1').mp hz1
      simp only [hz1, hq1, ↓reduceIte, fzToQ_zero]
    · have hq1 : fzToQ a1' ≠ 0 := fun h => hz1 ((fzIsZero_iff_toQ a1').mpr h)
      simp only [hz1, Bool.false_eq_true, hq1, ↓reduceIte]
      by_cases hz2 : fzIsZero a2' = true
      · have hq2 := (fzIsZero_iff_toQ a2').mp hz2
        simp only [hz2, hq2, ↓reduceIte, fzToQ_zero]
      · have hq2 : fzToQ a2' ≠ 0 := fun h => hz2 ((fzIsZero_iff_toQ a2').mpr h)
        simp only [hz2, Bool.false_eq_true, hq2, ↓reduceIte, fzToQ_mul, fzToQ_Eq0Z]
  · rcases h2 with ⟨rfl, hs2, _⟩; subst h1; dsimp only [tensE, tensEZ]
    by_cases hz1 : fzIsZero a1' = true
    · have hq1 := (fzIsZero_iff_toQ a1').mp hz1
      simp only [hz1, hq1, ↓reduceIte, fzToQ_zero]
    · have hq1 : fzToQ a1' ≠ 0 := fun h => hz1 ((fzIsZero_iff_toQ a1').mpr h)
      simp only [hz1, Bool.false_eq_true, hq1, ↓reduceIte]
      by_cases hz2 : fzIsZero s2' = true
      · have hq2 := (fzIsZero_iff_toQ s2').mp hz2
        simp only [hz2, hq2, ↓reduceIte, fzToQ_zero]
      · have hq2 : fzToQ s2' ≠ 0 := fun h => hz2 ((fzIsZero_iff_toQ s2').mpr h)
        simp only [hz2, Bool.false_eq_true, hq2, ↓reduceIte, fzToQ_mul, fzToQ_oneEZZ, ← oneE_eq_oneEZ hs2]
  · rcases h1 with ⟨rfl, hs1, _⟩; subst h2; dsimp only [tensE, tensEZ]
    by_cases hz1 : fzIsZero s1' = true
    · have hq1 := (fzIsZero_iff_toQ s1').mp hz1
      simp only [hz1, hq1, ↓reduceIte, fzToQ_zero]
    · have hq1 : fzToQ s1' ≠ 0 := fun h => hz1 ((fzIsZero_iff_toQ s1').mpr h)
      simp only [hz1, Bool.false_eq_true, hq1, ↓reduceIte]
      by_cases hz2 : fzIsZero a2' = true
      · have hq2 := (fzIsZero_iff_toQ a2').mp hz2
        simp only [hz2, hq2, ↓reduceIte, fzToQ_zero]
      · have hq2 : fzToQ a2' ≠ 0 := fun h => hz2 ((fzIsZero_iff_toQ a2').mpr h)
        simp only [hz2, Bool.false_eq_true, hq2, ↓reduceIte, fzToQ_mul, fzToQ_oneEZZ, ← oneE_eq_oneEZ hs1]
  · rcases h1 with ⟨rfl, hs1, hp1⟩; rcases h2 with ⟨rfl, hs2, _⟩; dsimp only [tensE, tensEZ]
    by_cases hz1 : fzIsZero s1' = true
    · have hq1 := (fzIsZero_iff_toQ s1').mp hz1
      simp only [hz1, hq1, ↓reduceIte, fzToQ_zero]
    · have hq1 : fzToQ s1' ≠ 0 := fun h => hz1 ((fzIsZero_iff_toQ s1').mpr h)
      simp only [hz1, Bool.false_eq_true, hq1, ↓reduceIte]
      by_cases hz2 : fzIsZero s2' = true
      · have hq2 := (fzIsZero_iff_toQ s2').mp hz2
        simp only [hz2, hq2, ↓reduceIte, fzToQ_zero]
      · have hq2 : fzToQ s2' ≠ 0 := fun h => hz2 ((fzIsZero_iff_toQ s2').mpr h)
        simp only [hz2, Bool.false_eq_true, hq2, ↓reduceIte, fzToQ_mul, fzToQ_twoEZZ, ← twoE_eq_twoEZ hs1 hs2 hp1]
def termXEZ (j : ℕ) (d10 d11 d12 d20 d21 d22 : BDZ) : FracZ :=
  let t1 := fzAdd (tensEZ j d11 d20) (tensEZ j d10 d21)
  let t2 := fzSub t1 (fzMul (1, 2) (tensEZ j d10 d20))
  let t3 := fzAdd t2 (tensEZ j d12 d22)
  let t4 := fzAdd t3 (tensEZ (j + 1) d10 d20)
  let t5 := fzSub t4 (tensEZ (j + 1) d12 d20)
  fzSub t5 (tensEZ (j + 1) d10 d22)
theorem termXE_eq_termXEZ (j : ℕ) {b10 b11 b12 b20 b21 b22 : BD}
    {d10 d11 d12 d20 d21 d22 : BDZ}
    (h10 : BDZRel b10 d10) (h11 : BDZRel b11 d11) (h12 : BDZRel b12 d12)
    (h20 : BDZRel b20 d20) (h21 : BDZRel b21 d21) (h22 : BDZRel b22 d22) :
    termXE j b10 b11 b12 b20 b21 b22 = fzToQ (termXEZ j d10 d11 d12 d20 d21 d22) := by
  unfold termXE termXEZ
  dsimp only
  simp only [fzToQ_sub, fzToQ_add, fzToQ_mul,
    tensE_eq_tensEZ j h11 h20, tensE_eq_tensEZ j h10 h21,
    tensE_eq_tensEZ j h10 h20, tensE_eq_tensEZ j h12 h22,
    tensE_eq_tensEZ (j + 1) h10 h20, tensE_eq_tensEZ (j + 1) h12 h20,
    tensE_eq_tensEZ (j + 1) h10 h22]
  have hhalf : fzToQ (1, 2) = (1 / 2 : ℚ) := by simp [fzToQ]
  rw [hhalf]
def bdataZ_E (w : ℕ) : BDZ := BDZ.a (w0Z w)
theorem bdzRel_E (k : ℕ) {w : ℕ} (hw : w < 3) : BDZRel (bdata LD.E k w) (bdataZ_E w) :=
  (fzToQ_w0Z hw).symm
def bdataMZ_zero (_ _ : ℕ) : BDZ := BDZ.a fzZero
theorem bdzRelM_E (c k : ℕ) {w : ℕ} (_ : w < 3) : BDZRel (bdataM LD.E c k w) (bdataMZ_zero k w) :=
  fzToQ_zero.symm
def bdataZ_J (jf : JFastZ) (k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a (match w with | 0 => jf.m0 | 1 => jf.m1 | _ => jf.m2)
  | _ + 1 => BDZ.r (w0Z w) jf.scD (pruneSpecZ jf.sp)
theorem bdzRel_J {ps : List (ℚ × List ℚ)} {jf : JFastZ} (h : JFastZOK ps jf) (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDZRel (bdata (LD.J ps) k w) (bdataZ_J jf k w) := by
  cases k with
  | zero =>
    match w, hw with
    | 0, _ => exact h.hm0.symm
    | 1, _ => exact h.hm1.symm
    | 2, _ => exact h.hm2.symm
    | _ + 3, hh => exact absurd hh (by omega)
  | succ _ => exact ⟨(fzToQ_w0Z hw).symm, hasSpec_prune h.hsp, h.hnn⟩
def bdataMZ_J (jf : JFastZ) (c k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a fzZero
  | _ + 1 => BDZ.r (w0Z w) (Nat.mul jf.scD (pow20F c)) (mulTcSpecZ c jf.sp)
theorem bdzRelM_J {ps : List (ℚ × List ℚ)} {jf : JFastZ} (h : JFastZOK ps jf) (c k : ℕ) {w : ℕ} (hw : w < 3) :
    BDZRel (bdataM (LD.J ps) c k w) (bdataMZ_J jf c k w) := by
  cases k with
  | zero => exact fzToQ_zero.symm
  | succ _ =>
    refine ⟨(fzToQ_w0Z hw).symm, ?_, nonneg_mulTcPcs c ps h.hnn⟩
    rw [inv_scD_pow20]; exact hasSpec_mulTc c h.hsp
def bdataZ_A (d kIdx k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a ((psiEntry kIdx d w).getD 0 0, 23040)
  | k' + 1 => BDZ.r (1, 1) 23040 (monoPsiSpecZ k' 1 (psiEntry kIdx (d - (k' + 1)) w))
theorem bdzRel_A {d kIdx : ℕ} (hd : d < 4) (hk : kIdx < 3) (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDZRel (bdata (LD.A d (kappaOfIdx kIdx)) k w) (bdataZ_A d kIdx k w) := by
  cases k with
  | zero =>
    dsimp only [bdata, bdataZ_A, BDZRel]
    rw [psiEntry_eq kIdx hk d hd w hw, peval_zero_toRatList]
    simp [fzToQ]
  | succ k' =>
    dsimp only [bdata, bdataZ_A, BDZRel]
    rw [psiEntry_eq kIdx hk (d - (k' + 1)) (by omega) w hw]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · simpa only [Nat.cast_one] using hasSpec_monoPsi k' 1 23040 (psiEntry kIdx (d - (k' + 1)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num
def bdataMZ_A (d kIdx c k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a fzZero
  | k' + 1 => BDZ.r (1, 1) 23040
      (monoPsiSpecZ (Nat.add c k') (Nat.mul (Nat.add k' 1) (factF c)) (psiEntry kIdx (d - (k' + 1)) w))
theorem bdzRelM_A {d kIdx : ℕ} (_ : d < 4) (hk : kIdx < 3) (c k : ℕ) {w : ℕ} (hw : w < 3) :
    BDZRel (bdataM (LD.A d (kappaOfIdx kIdx)) c k w) (bdataMZ_A d kIdx c k w) := by
  cases k with
  | zero => exact fzToQ_zero.symm
  | succ k' =>
    dsimp only [bdataM, bdataMZ_A, BDZRel]
    rw [psiEntry_eq kIdx hk (d - (k' + 1)) (by omega) w hw, ← factF_eq c]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · exact hasSpec_monoPsi (c + k') ((k' + 1) * factF c) 23040 (psiEntry kIdx (d - (k' + 1)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num
def letter1ZOf (x c : ℕ) : Option (ℕ × (ℕ → ℕ → BDZ) × (ℕ → ℕ → BDZ)) :=
  match jFastZOf x with
  | some jf => some (1, bdataZ_J jf, bdataMZ_J jf c)
  | none =>
    match aLetterInfo x with
    | some (d, kIdx) => some (d, bdataZ_A d kIdx, bdataMZ_A d kIdx c)
    | none => none
theorem ldOf20_aLetter {x d kIdx : ℕ} (h : aLetterInfo x = some (d, kIdx)) :
    ldOf20 kq x = LD.A d (kappaOfIdx kIdx) ∧ d < 4 ∧ kIdx < 3 := by
  have hx28 : x ≠ 28 := by intro h28; subst h28; simp [aLetterInfo] at h
  unfold ldOf20
  simp only [hx28, ↓reduceIte]
  exact ldOf_aLetter kq h
theorem letter1ZOf_sound {x c deg : ℕ} {fb fm : ℕ → ℕ → BDZ}
    (h : letter1ZOf x c = some (deg, fb, fm)) :
    (ldOf20 kq x).deg = deg ∧
    (∀ k w, w < 3 → BDZRel (bdata (ldOf20 kq x) k w) (fb k w)) ∧
    (∀ k w, w < 3 → BDZRel (bdataM (ldOf20 kq x) c k w) (fm k w)) := by
  unfold letter1ZOf at h
  cases hj : jFastZOf x with
  | some jf =>
    rw [hj] at h; injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    obtain ⟨ps, hld, hok⟩ := jFastZOf_sound hj
    rw [hld]
    exact ⟨rfl, fun k _ hw => bdzRel_J hok k hw, fun k _ hw => bdzRelM_J hok c k hw⟩
  | none =>
    rw [hj] at h
    cases ha : aLetterInfo x with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha] at h; rcases p with ⟨d, kIdx⟩
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      obtain ⟨hld, hd, hk⟩ := ldOf20_aLetter ha
      rw [hld]
      exact ⟨rfl, fun k _ hw => bdzRel_A hd hk k hw, fun k _ hw => bdzRelM_A hd hk c k hw⟩
def termGM_BDZ (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c k1 k2 : ℕ) : FracZ :=
  let b10 := fb1 k1 0; let b11 := fb1 k1 1; let b12 := fb1 k1 2
  let b20 := fb2 k2 0; let b21 := fb2 k2 1; let b22 := fb2 k2 2
  let m10 := fm1 k1 0; let m11 := fm1 k1 1; let m12 := fm1 k1 2
  let m20 := fm2 k2 0; let m21 := fm2 k2 1; let m22 := fm2 k2 2
  let fj : FracZ := (Int.ofNat (factF j), 1)
  let fcjZ : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
  let fcj : FracZ := (fcjZ, 1)
  let markedPart := fzNeg (fzMul fj (fzAdd (termXEZ j m10 m11 m12 b20 b21 b22) (termXEZ j b10 b11 b12 m20 m21 m22)))
  let f1Part := fzMul fcj (fzAdd (fzAdd (fzNeg (tensEZ (c + j + 1) b10 b20)) (tensEZ (c + j + 1) b12 b20)) (tensEZ (c + j + 1) b10 b22))
  let g2Part := fzMul (Int.mul (Int.sub (Int.ofNat c) 1) fcjZ, 2) (tensEZ (c + j + 2) b10 b20)
  fzAdd (fzAdd markedPart f1Part) g2Part
theorem termGM_eq_termGM_BDZ {L1 L2 : LD} {fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ} {c : ℕ}
    (hb1 : ∀ k w, w < 3 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm1 : ∀ k w, w < 3 → BDZRel (bdataM L1 c k w) (fm1 k w))
    (hb2 : ∀ k w, w < 3 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm2 : ∀ k w, w < 3 → BDZRel (bdataM L2 c k w) (fm2 k w))
    (j k1 k2 : ℕ) :
    termGM L1 L2 j c k1 k2 = fzToQ (termGM_BDZ fb1 fm1 fb2 fm2 j c k1 k2) := by
  have w0' : (0 : ℕ) < 3 := by decide
  have w1' : (1 : ℕ) < 3 := by decide
  have w2' : (2 : ℕ) < 3 := by decide
  unfold termGM termGM_BDZ
  dsimp only
  simp only [fzToQ_add, fzToQ_neg, fzToQ_mul,
    ← termXE_eq_termXEZ j (hm1 k1 0 w0') (hm1 k1 1 w1') (hm1 k1 2 w2') (hb2 k2 0 w0') (hb2 k2 1 w1') (hb2 k2 2 w2'),
    ← termXE_eq_termXEZ j (hb1 k1 0 w0') (hb1 k1 1 w1') (hb1 k1 2 w2') (hm2 k2 0 w0') (hm2 k2 1 w1') (hm2 k2 2 w2'),
    ← tensE_eq_tensEZ (c + j + 1) (hb1 k1 0 w0') (hb2 k2 0 w0'),
    ← tensE_eq_tensEZ (c + j + 1) (hb1 k1 2 w2') (hb2 k2 0 w0'),
    ← tensE_eq_tensEZ (c + j + 1) (hb1 k1 0 w0') (hb2 k2 2 w2'),
    ← tensE_eq_tensEZ (c + j + 2) (hb1 k1 0 w0') (hb2 k2 0 w0')]
  have hfj : fzToQ (Int.ofNat (factF j), 1) = ((Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change ((factF j : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq j]; push_cast; ring
  have hfcj : fzToQ (Int.ofNat (Nat.mul (factF c) (factF j)), 1) = ((Nat.factorial c * Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq c, factF_eq j]; push_cast; ring
  have hc2' : fzToQ (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))), 2) =
      ((c : ℚ) - 1) / 2 * ((Nat.factorial c * Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change ((((c : ℤ) - 1) * (factF c * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c, factF_eq j]; push_cast; ring
  rw [hfj, hfcj, hc2']
def detGM_BDZ (deg1 deg2 : ℕ) (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c : ℕ) : FracZ :=
  fzMul (1, Nat.mul (factF deg1) (factF deg2))
    (fzSumN (Nat.add deg1 1) fun k1 =>
      fzSumN (Nat.add deg2 1) fun k2 =>
        let sc : FracZ := (Int.mul (signZ (Nat.add k1 k2))
          (Int.ofNat (Nat.mul (Nat.choose deg1 k1) (Nat.choose deg2 k2))), 1)
        fzMul sc (termGM_BDZ fb1 fm1 fb2 fm2 j c k1 k2))
theorem sumN_congr_mm {N : ℕ} {f g : ℕ → ℚ} (h : ∀ k, f k = g k) : sumN N f = sumN N g := by
  induction N with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· + ·) ih (h n)
theorem detGM_eq_detGM_BDZ {L1 L2 : LD} {deg1 deg2 : ℕ} {fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ} {c : ℕ}
    (hd1 : L1.deg = deg1) (hd2 : L2.deg = deg2)
    (hb1 : ∀ k w, w < 3 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm1 : ∀ k w, w < 3 → BDZRel (bdataM L1 c k w) (fm1 k w))
    (hb2 : ∀ k w, w < 3 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm2 : ∀ k w, w < 3 → BDZRel (bdataM L2 c k w) (fm2 k w)) (j : ℕ) :
    detGM L1 L2 j c = fzToQ (detGM_BDZ deg1 deg2 fb1 fm1 fb2 fm2 j c) := by
  unfold detGM detGM_BDZ
  rw [hd1, hd2, fzToQ_mul, fzToQ_sumN]
  have hpref : (1 : ℚ) / ((Nat.factorial deg1 * Nat.factorial deg2 : ℕ) : ℚ) =
      fzToQ (1, Nat.mul (factF deg1) (factF deg2)) := by
    unfold fzToQ; change _ = (1 : ℚ) / ((factF deg1 * factF deg2 : ℕ) : ℚ)
    simp only [factF_eq]
  rw [hpref]; congr 1
  refine sumN_congr_mm fun k1 => ?_
  rw [fzToQ_sumN]
  refine sumN_congr_mm fun k2 => ?_
  rw [fzToQ_mul, ← termGM_eq_termGM_BDZ hb1 hm1 hb2 hm2 j k1 k2]
  congr 1
  unfold fzToQ
  change (-1 : ℚ) ^ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℚ) =
    ((signZ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℤ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
  rw [Int.cast_mul, signZ_cast]; push_cast; ring
abbrev Node14 := ℕ × ℕ × ℤ
abbrev Poly14 := ℕ × List Node14

def scaled14 (c : ℤ) (d : ℕ) (xs : List Node14) : List Node14 :=
  List.rec (motive := fun _ => List Node14) []
    (fun x _ tail => (x.1, Nat.add x.2.1 d, Int.mul c x.2.2) :: tail) xs

def merge14 (xs : List Node14) : List Node14 → List Node14 :=
  List.rec (motive := fun _ => List Node14 → List Node14) id
    (fun x xt fx ys => List.rec (motive := fun _ => List Node14) (x :: xt)
      (fun y yt fy =>
        cond (Nat.blt x.2.1 y.2.1) (x :: fx (y :: yt))
          (cond (Nat.beq x.2.1 y.2.1 && Nat.beq x.1 y.1)
            ((x.1,x.2.1,Int.add x.2.2 y.2.2) :: fx yt) (y :: fy))) ys) xs

def join14 (a b : Poly14) : Poly14 :=
  cond a.2.isEmpty b (cond b.2.isEmpty a
    (cond (Nat.beq a.1 b.1) (a.1,merge14 a.2 b.2)
      (Nat.mul a.1 b.1, scaled14 (Int.ofNat b.1) 0 a.2 ++ scaled14 (Int.ofNat a.1) 0 b.2)))

def format14 (c : ℤ) : BDZ → Poly14
  | .a a =>
      cond (fzIsZero a) (1, []) (a.2, [(0,0,Int.mul c a.1)])
  | .r s d sp =>
      cond (fzIsZero s || Nat.beq d 0) (1, [])
        (Nat.mul d s.2, scaled14 (Int.mul c s.1) 1 sp)

def family14 (deg : ℕ) (f : ℕ → ℕ → BDZ) (w : ℕ) : Poly14 :=
  Nat.rec (motive := fun _ => Poly14) (1,[])
    (fun k tail => join14 (format14 (Int.mul (signZ k) (Int.ofNat (Nat.choose deg k))) (f k w)) tail)
    (Nat.add deg 1)

def at14 (sp : List Node14) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  Distinct67.onNat k fun k => Distinct67.onNat n fun n =>
    applySpecZ sp k n F

def product14 (m : ℕ) (a b : Poly14) : FracZ :=
  cond (a.2.isEmpty || b.2.isEmpty) fzZero
    (let N := Nat.add (Nat.add m (spMaxD a.2)) (spMaxD b.2)
     Distinct67.onNat N fun N =>
     let num := at14 a.2 0 m fun k n => at14 b.2 k n (evalEZ N)
     (num, Nat.mul (Nat.mul a.1 b.1) (Nat.mul (pow20F N) (factF N))))

abbrev Fn14 := ℕ → ℕ → ℚ

def moment14 : List Node14 → Fn14 → ℚ
  | [], _ => 0
  | x :: xs, F => (x.2.2 : ℚ) * F x.1 x.2.1 + moment14 xs F

def value14 (p : Poly14) (F : Fn14) : ℚ := moment14 p.2 F / p.1

noncomputable def bd14 (u : BDZ) (F : Fn14) : ℚ :=
  match u with
  | .a a => fzToQ a * F 0 0
  | .r s d sp => fzToQ s / d * moment14 sp (fun i t => F i (t + 1))

theorem moment14_append (xs ys : List Node14) (F : Fn14) :
    moment14 (xs ++ ys) F = moment14 xs F + moment14 ys F := by
  induction xs with
  | nil => simp [moment14]
  | cons x xs ih => simp [moment14, ih, add_assoc]

theorem moment14_scaled (c : ℤ) (d : ℕ) (xs : List Node14) (F : Fn14) :
    moment14 (scaled14 c d xs) F = c * moment14 xs (fun i t => F i (t + d)) := by
  induction xs with
  | nil => simp [scaled14, moment14]
  | cons x xs ih =>
    change moment14 ((x.1,x.2.1+d,c*x.2.2) :: scaled14 c d xs) F = _
    rw [moment14, ih, moment14, Int.cast_mul]
    ring

theorem moment14_merge (xs ys : List Node14) (F : Fn14) :
    moment14 (merge14 xs ys) F = moment14 xs F + moment14 ys F := by
  induction xs generalizing ys with
  | nil => simp [merge14, moment14]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge14, moment14]
    | cons y ys ihy =>
      change moment14 (cond (Nat.blt x.2.1 y.2.1) (x :: merge14 xs (y :: ys))
        (cond (Nat.beq x.2.1 y.2.1 && Nat.beq x.1 y.1)
          ((x.1,x.2.1,x.2.2+y.2.2) :: merge14 xs ys) (y :: merge14 (x :: xs) ys))) F = _
      cases Nat.blt x.2.1 y.2.1 with
      | true => simp only [Bool.cond_true, moment14, ih, add_assoc]
      | false =>
        cases he : Nat.beq x.2.1 y.2.1 && Nat.beq x.1 y.1 with
        | false =>
          simp only [Bool.cond_false, moment14, ihy]
          ring
        | true =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at he
          simp only [Bool.cond_false, Bool.cond_true, moment14, Int.cast_add, ih, he.1, he.2]
          ring

theorem format14_valid (c : ℤ) (u : BDZ) : (format14 c u).1 ≠ 0 := by
  cases u with
  | a a =>
    simp only [format14]
    cases h : fzIsZero a with
    | true => exact Nat.one_ne_zero
    | false =>
      change a.2 ≠ 0
      intro h0
      simp [fzIsZero, h0] at h
  | r s d sp =>
    simp only [format14]
    cases h : fzIsZero s || Nat.beq d 0 with
    | true => exact Nat.one_ne_zero
    | false =>
      change d * s.2 ≠ 0
      apply mul_ne_zero <;> intro h0 <;> simp [fzIsZero, h0] at h

theorem value14_format (c : ℤ) (u : BDZ) (F : Fn14) :
    value14 (format14 c u) F = c * bd14 u F := by
  cases u with
  | a a =>
    simp only [format14, bd14]
    cases h : fzIsZero a with
    | true => simp [value14, moment14, fzToQ_of_isZero h]
    | false =>
      change (((c * a.1 : ℤ) : ℚ) * F 0 0 + 0) / a.2 = _
      rw [Int.cast_mul]
      unfold fzToQ
      ring
  | r s d sp =>
    simp only [format14, bd14]
    cases h : fzIsZero s || Nat.beq d 0 with
    | true =>
      rcases Bool.or_eq_true _ _ |>.mp h with hs | hd
      · simp [value14, moment14, fzToQ_of_isZero hs]
      · simp [value14, moment14, Nat.beq_eq.mp hd]
    | false =>
      change moment14 (scaled14 (c * s.1) 1 sp) F / ((d * s.2 : ℕ) : ℚ) = _
      rw [moment14_scaled, Int.cast_mul, Nat.cast_mul]
      unfold fzToQ
      ring

theorem join14_valid (a b : Poly14) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) :
    (join14 a b).1 ≠ 0 := by
  unfold join14
  cases a.2.isEmpty <;> cases b.2.isEmpty <;> cases Nat.beq a.1 b.1 <;>
    first | exact ha | exact hb | exact mul_ne_zero ha hb

theorem value14_join (a b : Poly14) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (F : Fn14) :
    value14 (join14 a b) F = value14 a F + value14 b F := by
  unfold join14 value14
  cases h : a.2.isEmpty with
  | true =>
    simp only [Bool.cond_true, List.isEmpty_iff.mp h, moment14, zero_div, zero_add]
  | false =>
    cases k : b.2.isEmpty with
    | true =>
      simp only [Bool.cond_false, Bool.cond_true, List.isEmpty_iff.mp k, moment14, zero_div, add_zero]
    | false =>
      cases he : Nat.beq a.1 b.1 with
      | true => simp only [Bool.cond_false, Bool.cond_true, moment14_merge, Nat.beq_eq.mp he, add_div]
      | false =>
        have ha' : (a.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
        have hb' : (b.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
        simp only [Bool.cond_false, moment14_append, moment14_scaled, Nat.add_zero,
          Int.ofNat_eq_natCast, Int.cast_natCast, Nat.mul_eq, Nat.cast_mul, add_div]
        rw [mul_comm (b.1 : ℚ), mul_div_mul_right _ _ hb', mul_div_mul_left _ _ ha']

def weight14 (deg k : ℕ) : ℚ := (-1 : ℚ) ^ k * (Nat.choose deg k : ℚ)

theorem family14_sum (deg : ℕ) (f : ℕ → ℕ → BDZ) (w : ℕ) (F : Fn14) :
    value14 (family14 deg f w) F =
      ∑ k ∈ Finset.range (deg+1), weight14 deg k * bd14 (f k w) F := by
  let part (k : ℕ) := format14 (Int.mul (signZ k) (Int.ofNat (Nat.choose deg k))) (f k w)
  let collect (n : ℕ) := Nat.rec (motive := fun _ => Poly14) (1,[])
    (fun k tail => join14 (part k) tail) n
  have positive (n : ℕ) : (collect n).1 ≠ 0 := by
    induction n with
    | zero => exact Nat.one_ne_zero
    | succ n ih => exact join14_valid _ _ (format14_valid _ _) ih
  change value14 (collect (deg+1)) F = _
  generalize deg + 1 = n
  induction n with
  | zero => simp [collect, value14, moment14]
  | succ n ih =>
    change value14 (join14 (part n) (collect n)) F = _
    rw [value14_join _ _ (format14_valid _ _) (positive _), ih, Finset.sum_range_succ, add_comm]
    rw [value14_format]
    simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, signZ_cast, weight14]

def ev14 (k n : ℕ) : ℚ := evalE ((k : ℚ) / 20) n
def offset14 (F : Fn14) (k n : ℕ) : Fn14 := fun i t => F (k+i) (n+t)

theorem ev14_vanish (k n : ℕ) (h : 10 ≤ k) : ev14 k n = 0 := by
  have hk : (10 : ℚ) ≤ k := by exact_mod_cast h
  unfold ev14 evalE
  exact ite_eq_right (by linarith)

theorem moment14_nil (sp : List Node14) : moment14 sp (fun _ _ => 0) = 0 := by
  induction sp <;> simp [moment14, *]

theorem run14 (N limit : ℕ) (Z : ℕ → ℕ → ℤ) (F : Fn14)
    (h : ∀ i t, t ≤ limit → (Z i t : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) = F i t)
    (hz : ∀ i t, 10 ≤ i → F i t = 0) (sp : List Node14) (k n : ℕ) (hn : n + spMaxD sp ≤ limit) :
    (applySpecZ sp k n Z : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) = moment14 sp (offset14 F k n) := by
  unfold applySpecZ
  cases hb : Nat.blt k 10 with
  | false =>
    have hk : 10 ≤ k := Nat.le_of_not_gt fun h => Bool.false_ne_true (hb.symm.trans (Nat.blt_eq.mpr h))
    have eq : offset14 F k n = fun _ _ => 0 :=
      funext fun i => funext fun t => hz (k+i) (n+t) (by omega)
    simp [eq, moment14_nil]
  | true =>
    rw [Bool.cond_true]
    induction sp with
    | nil => simp [applySpecZRaw, moment14]
    | cons x xs ih =>
      change n + max x.2.1 (spMaxD xs) ≤ limit at hn
      change ((x.2.2 * Z (k+x.1) (n+x.2.1) + applySpecZRaw xs k n Z : ℤ) : ℚ) / _ = _
      rw [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc, ih (by omega), h _ _ (by omega)]
      rfl

theorem run14_two (N : ℕ) (a b : List Node14) (m : ℕ) (hN : m + spMaxD a + spMaxD b ≤ N) :
    (applySpecZ a 0 m (fun k n => applySpecZ b k n (evalEZ N)) : ℚ) /
      ((pow20F N * factF N : ℕ) : ℚ) =
    moment14 a (fun i t => moment14 b (offset14 ev14 i (m+t))) := by
  let F := fun k n => moment14 b (offset14 ev14 k n)
  have hz (k n : ℕ) (hk : 10 ≤ k) : F k n = 0 := by
    have he : offset14 ev14 k n = fun _ _ => 0 :=
      funext fun i => funext fun t => ev14_vanish (k+i) (n+t) (by omega)
    simp only [F, he, moment14_nil]
  have step (k n : ℕ) (hn : n ≤ N - spMaxD b) :
      (applySpecZ b k n (evalEZ N) : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) = F k n :=
    run14 N N _ ev14 (evalEZ_eq N) ev14_vanish b k n (by omega)
  rw [run14 N (N - spMaxD b) _ F step hz a 0 m (by omega)]
  congr 1
  funext i t
  simp only [offset14, F, Nat.zero_add]

theorem moment14_lin (xs : List Node14) (a : ℚ) (F G : Fn14) :
    moment14 xs (fun k n => a * F k n + G k n) = a * moment14 xs F + moment14 xs G := by
  induction xs with
  | nil => simp [moment14]
  | cons x xs ih =>
    rw [moment14, ih, moment14, moment14]
    ring

theorem moment14_mul (xs : List Node14) (a : ℚ) (F : Fn14) :
    moment14 xs (fun k n => a * F k n) = a * moment14 xs F := by
  simpa [moment14_nil] using moment14_lin xs a F (fun _ _ => 0)

theorem bd14_sum (u : BDZ) (n : ℕ) (a : ℕ → ℚ) (F : ℕ → Fn14) :
    bd14 u (fun k t => ∑ i ∈ Finset.range n, a i * F i k t) =
      ∑ i ∈ Finset.range n, a i * bd14 u (F i) := by
  induction n with
  | zero => cases u <;> simp [bd14, moment14_nil]
  | succ n ih =>
    simp only [Finset.sum_range_succ, ← ih]
    cases u with
    | a => simp only [bd14]; ring
    | r s d sp =>
      rw [show (fun k t => (∑ i ∈ Finset.range n, a i * F i k t) + a n * F n k t) =
          fun k t => a n * F n k t + (∑ i ∈ Finset.range n, a i * F i k t) from
            funext (fun _ => funext fun _ => add_comm _ _)]
      simp only [bd14, moment14_lin]
      ring

noncomputable def pair14 (m : ℕ) (a b : BDZ) : ℚ :=
  bd14 a (fun i t => bd14 b (offset14 ev14 i (m+t)))

theorem product14_eval (m : ℕ) (a b : Poly14) :
    fzToQ (product14 m a b) = value14 a (fun i t => value14 b (offset14 ev14 i (m+t))) := by
  unfold product14
  cases h : a.2.isEmpty || b.2.isEmpty with
  | true =>
    rw [Bool.cond_true, fzToQ_zero]
    rcases (Bool.or_eq_true _ _).mp h with h|h
    · simp [value14, List.isEmpty_iff.mp h, moment14]
    · simp [value14, List.isEmpty_iff.mp h, moment14, moment14_nil]
  | false =>
    simp only [Bool.cond_false, Distinct67.onNat_eq, at14, fzToQ, Nat.add_eq, Nat.mul_eq]
    set N := m + spMaxD a.2 + spMaxD b.2
    have hh := run14_two N a.2 b.2 m le_rfl
    rw [Nat.cast_mul, Nat.cast_mul, mul_comm ((a.1 : ℚ) * b.1), ← div_div, hh]
    unfold value14
    simp only [div_eq_mul_inv, mul_comm _ (b.1 : ℚ)⁻¹, moment14_mul]
    ring

theorem one14 (m d : ℕ) (xs : List Node14) :
    fzToQ (oneEZZ m d xs) =
      1 / (d : ℚ) * moment14 xs (offset14 ev14 0 (m+1)) := by
  rw [fzToQ_oneEZZ]
  cases xs with
  | nil => simp [oneEZ, moment14]
  | cons x xs =>
    set N := m + 1 + spMaxD (x :: xs)
    exact congrArg (fun r => 1 / (d : ℚ) * r)
      (run14 N N _ ev14 (evalEZ_eq N) ev14_vanish (x :: xs) 0 (m+1) le_rfl)

theorem two14 (m d : ℕ) (xs : List Node14) (e : ℕ) (ys : List Node14) :
    fzToQ (twoEZZ m d xs e ys) =
      1 / (d : ℚ) * (1 / (e : ℚ)) *
        moment14 xs (fun i t => moment14 ys (offset14 ev14 i (m+2+t))) := by
  rw [fzToQ_twoEZZ]
  cases xs with
  | nil => simp [twoEZ, moment14]
  | cons x xs =>
    cases ys with
    | nil => simp [twoEZ, moment14, moment14_nil]
    | cons y ys =>
      exact congrArg (fun r => (1 / (d : ℚ) * (1 / (e : ℚ))) * r)
        (run14_two _ (x :: xs) (y :: ys) (m+2) le_rfl)

theorem atom14 (m : ℕ) : ev14 0 m = Eq0 m (1/2) := by simp [ev14, evalE]

theorem pair14_sound (m : ℕ) (a b : BDZ) : fzToQ (tensEZ m a b) = pair14 m a b := by
  unfold pair14
  cases a with
  | a x =>
    cases b with
    | a y =>
      simp only [tensEZ, bd14, offset14, Nat.add_zero, atom14]
      by_cases hx : fzIsZero x = true
      · simp [hx, fzToQ_of_isZero hx, fzToQ_zero]
      by_cases hy : fzIsZero y = true
      · simp [hx, hy, fzToQ_of_isZero hy, fzToQ_zero]
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, fzToQ_mul, fzToQ_Eq0Z]
      ring
    | r y e ys =>
      simp only [tensEZ, bd14, Nat.add_zero]
      by_cases hx : fzIsZero x = true
      · simp [hx, fzToQ_of_isZero hx, fzToQ_zero]
      by_cases hy : fzIsZero y = true
      · simp [hx, hy, fzToQ_of_isZero hy, fzToQ_zero]
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, fzToQ_mul, one14]
      have eq : (fun i t => offset14 ev14 0 m i (t+1)) = offset14 ev14 0 (m+1) := by
        funext i t
        unfold offset14
        rw [show m + (t+1) = m+1+t by omega]
      rw [eq]
      ring
  | r x d xs =>
    cases b with
    | a y =>
      simp only [tensEZ, bd14, moment14_mul]
      by_cases hx : fzIsZero x = true
      · simp [hx, fzToQ_of_isZero hx, fzToQ_zero]
      by_cases hy : fzIsZero y = true
      · simp [hx, hy, fzToQ_of_isZero hy, fzToQ_zero]
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, fzToQ_mul, one14]
      have eq : (fun i t => offset14 ev14 i (m+(t+1)) 0 0) = offset14 ev14 0 (m+1) := by
        funext i t
        unfold offset14
        simp only [Nat.add_zero, Nat.zero_add]
        rw [show m + (t+1) = m+1+t by omega]
      rw [eq]
      ring
    | r y e ys =>
      simp only [tensEZ, bd14, moment14_mul]
      by_cases hx : fzIsZero x = true
      · simp [hx, fzToQ_of_isZero hx, fzToQ_zero]
      by_cases hy : fzIsZero y = true
      · simp [hx, hy, fzToQ_of_isZero hy, fzToQ_zero]
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, fzToQ_mul, two14]
      have eq (i t : ℕ) : (fun j u => offset14 ev14 i (m+(t+1)) j (u+1)) =
          offset14 ev14 i (m+2+t) := by
        funext j u
        unfold offset14
        rw [show m + (t+1) + (u+1) = m+2+t+u by omega]
      simp only [eq]
      ring

def weighted14 (d e : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (d+1), weight14 d i *
    ∑ j ∈ Finset.range (e+1), weight14 e j * f i j

theorem product14_family (m d e : ℕ) (F G : ℕ → ℕ → BDZ) (w v : ℕ) :
    fzToQ (product14 m (family14 d F w) (family14 e G v)) =
      weighted14 d e (fun i j => fzToQ (tensEZ m (F i w) (G j v))) := by
  rw [product14_eval, family14_sum]
  unfold weighted14
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [family14_sum, pair14_sound, pair14]
  exact congrArg (fun x => weight14 d i * x)
    (bd14_sum (F i w) (e+1) (weight14 e)
      (fun j k t => bd14 (G j v) (offset14 ev14 k (m+t))))

theorem linAdd14 (d e : ℕ) (f g : ℕ → ℕ → ℚ) :
    weighted14 d e (fun i j => f i j + g i j) = weighted14 d e f + weighted14 d e g := by
  simp only [weighted14, mul_add, Finset.sum_add_distrib]

theorem linSub14 (d e : ℕ) (f g : ℕ → ℕ → ℚ) :
    weighted14 d e (fun i j => f i j - g i j) = weighted14 d e f - weighted14 d e g := by
  simp only [weighted14, mul_sub, Finset.sum_sub_distrib]

theorem linNeg14 (d e : ℕ) (f : ℕ → ℕ → ℚ) :
    weighted14 d e (fun i j => -f i j) = -weighted14 d e f := by
  simp only [weighted14, mul_neg, Finset.sum_neg_distrib]

theorem linScale14 (d e : ℕ) (c : ℚ) (f : ℕ → ℕ → ℚ) :
    weighted14 d e (fun i j => c * f i j) = c * weighted14 d e f := by
  unfold weighted14
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm c]

theorem sumN14 (N : ℕ) (f : ℕ → ℚ) : sumN N f = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp [sumN]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem total14 (d e : ℕ) (f : ℕ → ℕ → FracZ) :
    weighted14 d e (fun i j => fzToQ (f i j)) =
      fzToQ (fzSumN (Nat.add d 1) fun i =>
        fzSumN (Nat.add e 1) fun j =>
          let sc : FracZ := (Int.mul (signZ (Nat.add i j))
            (Int.ofNat (Nat.mul (Nat.choose d i) (Nat.choose e j))), 1)
          fzMul sc (f i j)) := by
  simp only [weighted14, fzToQ_sumN, sumN14, fzToQ_mul, Nat.add_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change weight14 d i * (weight14 e j * _) =
    (((signZ (i + j) * ((Nat.choose d i * Nat.choose e j : ℕ) : ℤ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) * _
  simp only [weight14, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_one, div_one, signZ_cast, pow_add]
  ring

def termXEZ14 (j : ℕ) (d10 d11 d12 d20 d21 d22 : Poly14) : FracZ :=
  let t1 := fzAdd (product14 j d11 d20) (product14 j d10 d21)
  let t2 := fzSub t1 (fzMul (1, 2) (product14 j d10 d20))
  let t3 := fzAdd t2 (product14 j d12 d22)
  let t4 := fzAdd t3 (product14 (j + 1) d10 d20)
  let t5 := fzSub t4 (product14 (j + 1) d12 d20)
  fzSub t5 (product14 (j + 1) d10 d22)
def termGM_BDZ14 (fb1 fm1 fb2 fm2 : ℕ → Poly14) (j c : ℕ) : FracZ :=
  let b10 := fb1 0; let b11 := fb1 1; let b12 := fb1 2
  let b20 := fb2 0; let b21 := fb2 1; let b22 := fb2 2
  let m10 := fm1 0; let m11 := fm1 1; let m12 := fm1 2
  let m20 := fm2 0; let m21 := fm2 1; let m22 := fm2 2
  let fj : FracZ := (Int.ofNat (factF j), 1)
  let fcjZ : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
  let fcj : FracZ := (fcjZ, 1)
  let markedPart := fzNeg (fzMul fj (fzAdd (termXEZ14 j m10 m11 m12 b20 b21 b22) (termXEZ14 j b10 b11 b12 m20 m21 m22)))
  let f1Part := fzMul fcj (fzAdd (fzAdd (fzNeg (product14 (c + j + 1) b10 b20)) (product14 (c + j + 1) b12 b20)) (product14 (c + j + 1) b10 b22))
  let g2Part := fzMul (Int.mul (Int.sub (Int.ofNat c) 1) fcjZ, 2) (product14 (c + j + 2) b10 b20)
  fzAdd (fzAdd markedPart f1Part) g2Part

theorem termGM_BDZ14_eq (d1 d2 : ℕ) (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c : ℕ) :
    fzToQ (termGM_BDZ14
      (family14 d1 fb1) (family14 d1 fm1)
      (family14 d2 fb2) (family14 d2 fm2) j c) =
      weighted14 d1 d2 (fun i j' => fzToQ (termGM_BDZ fb1 fm1 fb2 fm2 j c i j')) := by
  simp only [termGM_BDZ14, termGM_BDZ, termXEZ14, termXEZ,
    fzToQ_mul, fzToQ_add, fzToQ_sub, fzToQ_neg,
    product14_family, linAdd14, linSub14, linScale14, linNeg14]

def detGM_BDZ14 (d1 d2 : ℕ) (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c : ℕ) : FracZ :=
  fzMul (1, Nat.mul (factF d1) (factF d2)) (termGM_BDZ14
      (family14 d1 fb1) (family14 d1 fm1)
      (family14 d2 fb2) (family14 d2 fm2) j c)

theorem detGM_BDZ14_eq (d1 d2 : ℕ) (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c : ℕ) :
    fzToQ (detGM_BDZ14 d1 d2 fb1 fm1 fb2 fm2 j c) =
      fzToQ (detGM_BDZ d1 d2 fb1 fm1 fb2 fm2 j c) := by
  unfold detGM_BDZ14 detGM_BDZ
  rw [fzToQ_mul, fzToQ_mul, termGM_BDZ14_eq]
  exact congrArg (fun x => fzToQ (1, Nat.mul (factF d1) (factF d2)) * x)
    (total14 d1 d2 (termGM_BDZ fb1 fm1 fb2 fm2 j c))

def detGWFastZ (w : List ℕ) (j c : ℕ) : Option FracZ :=
  match w with
  | [] => some (detGMFast0Z j c)
  | [a] =>
    match jFastZOf a with
    | some jf => some (detGMFast1Z jf j c)
    | none =>
      match letter1ZOf a c with
      | some (deg1, fb1, fm1) =>
          some (detGM_BDZ14 deg1 0 fb1 fm1 (fun _ => bdataZ_E) bdataMZ_zero j c)
      | none => none
  | [a, b] =>
    match jFastZOf a, jFastZOf b with
    | some jf1, some jf2 => some (detGMFast2Z jf1 jf2 j c)
    | _, _ =>
      match letter1ZOf a c, letter1ZOf b c with
      | some (deg1, fb1, fm1), some (deg2, fb2, fm2) =>
          some (detGM_BDZ14 deg1 deg2 fb1 fm1 fb2 fm2 j c)
      | _, _ => none
  | _ => none
theorem detGW_eq_of_detGWFastZ {w : List ℕ} {j c : ℕ} {f : FracZ}
    (h : detGWFastZ w j c = some f) : detGW kq w j c = fzToQ f := by
  match w with
  | [] =>
    injection h with hf; subst hf
    exact detGM_eq_detGMFast0Z j c
  | [a] =>
    dsimp only [detGWFastZ] at h
    cases hj : jFastZOf a with
    | some jf =>
      rw [hj] at h; injection h with hf; subst hf
      obtain ⟨ps, hld, hok⟩ := jFastZOf_sound hj
      change detGM (ldOf20 kq a) LD.E j c = _
      rw [hld]; exact detGM_eq_detGMFast1Z hok j c
    | none =>
      rw [hj] at h
      cases hl1 : letter1ZOf a c with
      | none => rw [hl1] at h; cases h
      | some p =>
        rw [hl1] at h; rcases p with ⟨deg1, fb1, fm1⟩; injection h with hf; subst hf
        obtain ⟨hd1, hb1, hm1⟩ := letter1ZOf_sound hl1
        rw [detGM_BDZ14_eq]
        exact detGM_eq_detGM_BDZ (L2 := LD.E) hd1 rfl hb1 hm1 bdzRel_E (bdzRelM_E c) j
  | [a, b] =>
    dsimp only [detGWFastZ] at h
    cases hj1 : jFastZOf a with
    | some jf1 =>
      rw [hj1] at h
      cases hj2 : jFastZOf b with
      | some jf2 =>
        rw [hj2] at h; injection h with hf; subst hf
        obtain ⟨ps1, hld1, hok1⟩ := jFastZOf_sound hj1
        obtain ⟨ps2, hld2, hok2⟩ := jFastZOf_sound hj2
        change detGM (ldOf20 kq a) (ldOf20 kq b) j c = _
        rw [hld1, hld2]; exact detGM_eq_detGMFast2Z hok1 hok2 j c
      | none =>
        rw [hj2] at h
        cases hl1 : letter1ZOf a c with
        | none => rw [hl1] at h; cases h
        | some p1 =>
          rw [hl1] at h
          cases hl2 : letter1ZOf b c with
          | none => rw [hl2] at h; cases h
          | some p2 =>
            rw [hl2] at h; rcases p1 with ⟨deg1, fb1, fm1⟩; rcases p2 with ⟨deg2, fb2, fm2⟩
            injection h with hf; subst hf
            obtain ⟨hd1, hb1, hm1⟩ := letter1ZOf_sound hl1
            obtain ⟨hd2, hb2, hm2⟩ := letter1ZOf_sound hl2
            rw [detGM_BDZ14_eq]
            exact detGM_eq_detGM_BDZ hd1 hd2 hb1 hm1 hb2 hm2 j
    | none =>
      rw [hj1] at h
      cases hl1 : letter1ZOf a c with
      | none => rw [hl1] at h; cases h
      | some p1 =>
        rw [hl1] at h
        cases hl2 : letter1ZOf b c with
        | none => rw [hl2] at h; cases h
        | some p2 =>
          rw [hl2] at h; rcases p1 with ⟨deg1, fb1, fm1⟩; rcases p2 with ⟨deg2, fb2, fm2⟩
          injection h with hf; subst hf
          obtain ⟨hd1, hb1, hm1⟩ := letter1ZOf_sound hl1
          obtain ⟨hd2, hb2, hm2⟩ := letter1ZOf_sound hl2
          rw [detGM_BDZ14_eq]
          exact detGM_eq_detGM_BDZ hd1 hd2 hb1 hm1 hb2 hm2 j
  | _ :: _ :: _ :: _ => cases h
end Distinct67.WPF.MarkedMixed
end Src_MarkedMixedSpecZ
section Src_MomDetSoundG
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.WPF Distinct67.WPF.MD Distinct67.WPF.Raw
open Distinct67.WPF.MarkedMixed
def efun (m : ℕ) (x : ℝ) : ℝ := (m.factorial : ℝ)⁻¹ * hp m x
theorem efun_eq_gfun (m : ℕ) (x : ℝ) :
    efun m x = ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ * gfun false m x := by
  unfold efun gfun gK gN
  simp only [ge, cond, add_zero]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem efun_zero (m : ℕ) : efun m 0 = ((Eq0 m (1 / 2) : ℚ) : ℝ) := by
  unfold efun hp Eq0
  simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, sub_zero]
  push_cast
  ring
theorem efun_measurable (m : ℕ) : Measurable (efun m) :=
  measurable_const.mul (hp_measurable m)
theorem efun_abs_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : |efun m x| ≤ (m.factorial : ℝ)⁻¹ := by
  unfold efun
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos m))]
  exact mul_le_of_le_one_right (by positivity) (hp_abs_le hx)
theorem adm_efun_shift (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : Adm fun t => efun m (a + t) := by
  have := (adm_hp m ha).const_mul ((m.factorial : ℝ)⁻¹)
  simpa only [efun, add_comm a] using this
theorem Ptilde_eq_efun (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Ptilde (Polynomial.X ^ j) (1 / 2) a = (2 : ℝ) ^ j * (j.factorial : ℝ) * efun j a := by
  rw [Ptilde_eq j ha, efun_eq_gfun]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem Iprim_eq_efun (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, Ptilde (Polynomial.X ^ j) (1 / 2) t = (2 : ℝ) ^ j * (j.factorial : ℝ) * efun (j + 1) a := by
  rw [Iprim_eq j ha]
  unfold gfun gK gN efun
  simp only [ge, cond, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem f1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    f1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 1) a := by
  unfold f1G
  rw [← integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ v in Ici (0 : ℝ), (Polynomial.X ^ c).eval v * Ptilde (Polynomial.X ^ j) (1 / 2) (a + v) =
      (2 : ℝ) ^ j * ∫ v in Ici (0 : ℝ), v ^ c * hp j (v + a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    have hv0 : 0 ≤ v := hv
    rw [Polynomial.eval_pow, Polynomial.eval_X, Ptilde_eq j (add_nonneg ha hv0)]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
    rw [add_comm a v]
    ring
  rw [hcongr, int_pow_hp c j ha, beta, efun]
  ring
theorem f2G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    f2G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * (((c + 1).factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 2) a := by
  unfold f2G
  rw [← integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ v in Ici (0 : ℝ), v * (Polynomial.X ^ c).eval v * Ptilde (Polynomial.X ^ j) (1 / 2) (a + v) =
      (2 : ℝ) ^ j * ∫ v in Ici (0 : ℝ), v ^ (c + 1) * hp j (v + a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    have hv0 : 0 ≤ v := hv
    rw [Polynomial.eval_pow, Polynomial.eval_X, Ptilde_eq j (add_nonneg ha hv0)]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
    rw [pow_succ, add_comm a v]
    ring
  rw [hcongr, int_pow_hp (c + 1) j ha, beta, efun, show c + 1 + j + 1 = c + j + 2 by omega]
  ring
theorem integral_Ioi_hp (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, hp N t = ((N : ℝ) + 1)⁻¹ * hp (N + 1) a := by
  have h1 := Iprim_eq N ha
  have h2 : ∫ t in Ioi a, Ptilde (Polynomial.X ^ N) (1 / 2) t = (2 : ℝ) ^ N * ∫ t in Ioi a, hp N t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Ptilde_eq N (le_trans ha (le_of_lt ht))]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
  rw [h2] at h1
  unfold gfun gK gN at h1
  simp only [ge, cond] at h1
  have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  apply mul_left_cancel₀ h2ne
  rw [h1]
  ring
theorem If1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    If1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 2) a := by
  unfold If1G
  have hcongr : ∫ t in Ioi a, f1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) t =
      ((2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * ((c + j + 1).factorial : ℝ)⁻¹) *
        ∫ t in Ioi a, hp (c + j + 1) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [f1G_pow_eq j c (le_trans ha (le_of_lt ht)), efun]
    ring
  rw [hcongr, integral_Ioi_hp (c + j + 1) ha, efun]
  have hfac : ((c + j + 2).factorial : ℝ) = ((c + j + 1 : ℕ) + 1 : ℝ) * ((c + j + 1).factorial : ℝ) := by
    rw [show c + j + 2 = (c + j + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hf1 : ((c + j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((c + j + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp
theorem half_f2G_sub_If1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 2) * f2G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a -
        If1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * (((c : ℝ) - 1) / 2 * ((c.factorial : ℝ) * (j.factorial : ℝ))) * efun (c + j + 2) a := by
  rw [f2G_pow_eq j c ha, If1G_pow_eq j c ha, Nat.factorial_succ]
  push_cast
  ring
theorem sumM_scale (d : ℚ) (Q : List ℚ) (n : ℕ) (s Mn : ℚ) :
    sumM d Q n (s * Mn) = s * sumM d Q n Mn := by
  induction Q generalizing n Mn with
  | nil => simp [sumM]
  | cons x Q ih =>
    change x * (s * Mn) + sumM d Q (n + 1) (s * Mn * d / ((n : ℚ) + 1)) =
      s * (x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)))
    rw [show s * Mn * d / ((n : ℚ) + 1) = s * (Mn * d / ((n : ℚ) + 1)) by ring, ih]
    ring
theorem sumG_false_eq_scale_sumE (m : ℕ) (a : ℚ) (q : List ℚ) :
    sumG false m a q = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * sumE m a q := by
  unfold sumG sumE evalQE
  simp only [ge, Bool.cond_false, add_zero]
  split_ifs with h
  · have hM : Mq m (m + 1) (1 / 2 - a) =
        ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * Eq0 (m + 1) (1 / 2 - a) := by
      unfold Mq Eq0; ring
    rw [hM, sumM_scale]
  · simp
theorem oneG_false_eq_scale_oneE (m : ℕ) (ρ : List (ℚ × List ℚ)) :
    oneG false m ρ = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * oneE m ρ := by
  induction ρ with
  | nil => simp [oneG, oneE]
  | cons x ρ ih =>
    change sumG false m 0 x.2 - sumG false m x.1 (pshift x.2 x.1) + oneG false m ρ =
      ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
        (sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1) + oneE m ρ)
    rw [sumG_false_eq_scale_sumE, sumG_false_eq_scale_sumE, ih]
    ring
theorem convG_false_eq_scale_convE (m : ℕ) (a : ℚ) (q1 q2 : List ℚ) :
    convG false m a q1 q2 = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * convE m a q1 q2 := by
  unfold convG convE evalQE
  simp only [ge, Bool.cond_false, add_zero]
  split_ifs with h
  · have hM : Mq m (m + 2) (1 / 2 - a) =
        ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * Eq0 (m + 2) (1 / 2 - a) := by
      unfold Mq Eq0; ring
    rw [hM, sumM_scale]
  · simp
theorem pairG_false_eq_scale_pairE (m : ℕ) (x y : ℚ × List ℚ) :
    pairG false m x y = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * pairE m x y := by
  unfold pairG pairE
  simp only [convG_false_eq_scale_convE]
  ring
theorem twoG_false_eq_scale_twoE (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) :
    twoG false m ρ1 ρ2 = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * twoE m ρ1 ρ2 := by
  induction ρ1 with
  | nil => simp [twoG, twoE]
  | cons x ρ1 ih =>
    change List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG false m x y + ih2) ρ2 + twoG false m ρ1 ρ2 =
      ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
        (List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ρ2 + twoE m ρ1 ρ2)
    have hinner : ∀ l : List (ℚ × List ℚ),
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG false m x y + ih2) l =
          ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
            List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) l := by
      intro l
      induction l with
      | nil => simp
      | cons y l ihl =>
        change pairG false m x y + _ = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * (pairE m x y + _)
        rw [pairG_false_eq_scale_pairE, ihl]
        ring
    rw [hinner, ih]
    ring
theorem oneE_int (m : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneE m ρ : ℚ) : ℝ) = ∫ t in Ici 0, pf ρ t * efun m t := by
  have h1 := oneG_int false m ρ hρ
  rw [oneG_false_eq_scale_oneE] at h1
  push_cast at h1
  have hsc : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [efun_eq_gfun]
  field_simp
theorem twoE_int (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoE m ρ1 ρ2 : ℚ) : ℝ) = ∫ s in Ici 0, pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t) := by
  have ht := twoG_int false m ρ1 ρ2 h1 h2
  rw [twoG_false_eq_scale_twoE] at ht
  push_cast at ht
  have hsc : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  rw [ht, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ => ?_
  have hin : (2 : ℝ) ^ m * (m.factorial : ℝ) * (pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t)) =
      pf ρ1 s * ∫ t in Ici 0, (2 : ℝ) ^ m * (m.factorial : ℝ) * (pf ρ2 t * efun m (s + t)) := by
    rw [integral_const_mul]; ring
  rw [hin]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [efun_eq_gfun]
  field_simp
def inner2E (d2 : BD) (m : ℕ) (s : ℝ) : ℝ :=
  match d2 with
  | BD.a α => (α : ℝ) * efun m s
  | BD.r s2 ρ => (s2 : ℝ) * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ)
  | BD.r2 _ _ _ => 0
theorem inner_efun_eq (m : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Ici 0, pf ρ t * efun m (c + t) = (m.factorial : ℝ)⁻¹ * oneHv m c ρ := by
  have h := inner_eq false m ρ hρ hc
  have hsc : (2 : ℝ) ^ m ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  have h1 : (2 : ℝ) ^ m * ∫ t in Ici 0, pf ρ t * efun m (c + t) =
      (m.factorial : ℝ)⁻¹ * ∫ t in Ici 0, pf ρ t * gfun false m (c + t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [efun_eq_gfun]; field_simp
  rw [h1, h]
  unfold gK gN
  simp only [ge, cond, add_zero]
  ring
theorem bval_shiftE (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    bval d2 (fun t => efun m (c + t)) = inner2E d2 m c := by
  cases d2 with
  | a α => simp [bval, inner2E]
  | r s2 ρ => simp only [bval, inner2E]; rw [inner_efun_eq m ρ (hd s2 ρ rfl) hc]
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem adm_inner2E (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) : Adm (inner2E d2 m) := by
  cases d2 with
  | a α =>
    have := ((adm_hp m (le_refl (0 : ℝ))).const_mul ((m.factorial : ℝ)⁻¹)).const_mul (α : ℝ)
    have e : inner2E (BD.a α) m = fun t => (α : ℝ) * ((m.factorial : ℝ)⁻¹ * hp m (t + 0)) := by
      funext t; simp only [inner2E, efun, add_zero]
    rw [e]; exact this
  | r s2 ρ =>
    have := ((adm_oneHv m ρ (hd s2 ρ rfl)).const_mul ((m.factorial : ℝ)⁻¹)).const_mul (s2 : ℝ)
    have e : inner2E (BD.r s2 ρ) m = fun t => (s2 : ℝ) * ((m.factorial : ℝ)⁻¹ * oneHv m t ρ) := rfl
    rw [e]; exact this
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem bval_inner2E (d1 d2 : BD)
    (h1 : ∀ s ρ, d1 = BD.r s ρ → PcsOK ρ) (h1no : ∀ s r1 r2, d1 ≠ BD.r2 s r1 r2)
    (h2 : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (h2no : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) : bval d1 (inner2E d2 m) = ((tensE m d1 d2 : ℚ) : ℝ) := by
  cases d1 with
  | a α1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · rw [efun_zero]; push_cast; ring
    | r s2 ρ2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [oneE_int m ρ2 (h2 s2 ρ2 rfl), ← inner_efun_eq m ρ2 (h2 s2 ρ2 rfl) le_rfl]
        simp only [zero_add]
        ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r s1 ρ1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [oneE_int m ρ1 (h1 s1 ρ1 rfl)]
        rw [show (fun t => pf ρ1 t * ((α2 : ℝ) * efun m t)) = fun t => (α2 : ℝ) * (pf ρ1 t * efun m t) from
          funext fun t => by ring, integral_const_mul]
        ring
    | r s2 ρ2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [twoE_int m ρ1 ρ2 (h1 s1 ρ1 rfl) (h2 s2 ρ2 rfl),
          setIntegral_congr_fun measurableSet_Ici
            (g := fun s => (s2 : ℝ) * (pf ρ1 s * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ2)))
            (fun s _ => by simp only; ring),
          integral_const_mul,
          setIntegral_congr_fun measurableSet_Ici
            (f := fun s => pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t))
            (g := fun s => pf ρ1 s * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ2))
            (fun s hs => by simp only; rw [inner_efun_eq m ρ2 (h2 s2 ρ2 rfl) hs])]
        ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r2 s1 r1a r1b => exact absurd rfl (h1no s1 r1a r1b)
def LamM {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (c w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * (∑ i ∈ S, x i ^ c) * φ (∑ i ∈ S, x i)
def BlockOKM (L : LD) (c : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → LamM F S c w φ = bval (bdataM L c S.card w) φ) ∧
  (∀ k w s ρ, bdataM L c k w = BD.r s ρ → PcsOK ρ) ∧
  (∀ k w s r1 r2, bdataM L c k w ≠ BD.r2 s r1 r2)
structure LetterOKM (L : LD) (c : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  ok : LetterOK L F
  noJ2 : L.noJ2
  blockM : BlockOKM L c F
theorem blockOKM_E (c : ℕ) : BlockOKM LD.E c (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w _ φ _ => ?_, fun k w s ρ h => by simp [bdataM] at h,
    fun k w s r1 r2 h => by simp [bdataM] at h⟩
  have hS : S = ∅ := Subsingleton.elim _ _
  subst hS
  simp [LamM, bdataM, bval]
theorem letterOKM_E (c : ℕ) : LetterOKM LD.E c (fun _ : Fin 0 → ℝ => (1 : ℝ)) :=
  ⟨letterOK_E, trivial, blockOKM_E c⟩
theorem pf_mulTPcs (ps : List (ℚ × List ℚ)) (t : ℝ) : pf (mulTPcs ps) t = t * pf ps t := by
  induction ps with
  | nil => simp [mulTPcs, pf_nil]
  | cons x ps ih =>
    change MD.pc x.1 (0 :: x.2) t + pf (mulTPcs ps) t = t * (MD.pc x.1 x.2 t + pf ps t)
    rw [ih]
    unfold MD.pc
    split_ifs
    · rw [pe_cons]; push_cast; ring
    · ring
theorem pf_mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) (t : ℝ) : pf (mulTcPcs c ps) t = t ^ c * pf ps t := by
  induction c with
  | zero => simp [mulTcPcs]
  | succ c ih =>
    change pf (mulTPcs (mulTcPcs c ps)) t = t ^ (c + 1) * pf ps t
    rw [pf_mulTPcs, ih, pow_succ]
    ring
theorem pcsOK_mulTPcs {ps : List (ℚ × List ℚ)} (hps : PcsOK ps) : PcsOK (mulTPcs ps) := by
  induction ps with
  | nil => intro x hx; simp [mulTPcs] at hx
  | cons y ps ih =>
    intro x hx
    change x ∈ (y.1, 0 :: y.2) :: mulTPcs ps at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hps y (List.mem_cons_self ..)
    · exact ih (fun z hz => hps z (List.mem_cons_of_mem _ hz)) x hx'
theorem pcsOK_mulTcPcs (c : ℕ) {ps : List (ℚ × List ℚ)} (hps : PcsOK ps) : PcsOK (mulTcPcs c ps) := by
  induction c with
  | zero => exact hps
  | succ c ih => exact pcsOK_mulTPcs ih
theorem blockOKM_J (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (c : ℕ) (σ : ℝ → ℝ)
    (hσ : ∀ t, 0 < t → σ t = pf ps t) :
    BlockOKM (LD.J ps) c (fun u : Fin 1 → ℝ => σ (u 0)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdataM] at h⟩
  · rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · simp [LamM, bdataM, bval]
    · have hSu : S = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        obtain ⟨j, hj⟩ := hne
        rwa [Subsingleton.elim i j]
      subst hSu
      simp only [LamM, Finset.card_univ, Fintype.card_fin, bdataM, bval]
      rw [setIntegral_Ici_fin1]
      simp only [Fin.sum_univ_one]
      have hcongr : ∫ t in Ici (0 : ℝ), σ t * wS Finset.univ w (fun _ : Fin 1 => t) * t ^ c * φ t =
          ((w0 w : ℚ) : ℝ) * ∫ t in Ici (0 : ℝ), pf (mulTcPcs c ps) t * φ t := by
        rw [← integral_const_mul, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [wS_univ w hw, hσ t ht, pf_mulTcPcs]
        ring
      exact hcongr
  · cases k with
    | zero => simp [bdataM] at h
    | succ k' =>
      simp only [bdataM, BD.r.injEq] at h
      rw [← h.2]
      exact pcsOK_mulTcPcs c hps
theorem lamM_congr_card {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (fun i => u (π i)) = F u) (S T : Finset (Fin n))
    (h : S.card = T.card) (c w : ℕ) (φ : ℝ → ℝ) : LamM F S c w φ = LamM F T c w φ := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq S T h
  unfold LamM
  rw [← setIntegral_Ici_perm (fun x => F x * wS T w x * (∑ i ∈ T, x i ^ c) * φ (∑ i ∈ T, x i)) π.symm]
  congr 1; funext u
  simp only
  rw [hF, sum_perm_set hπ u, sum_perm_set hπ (fun i => u i ^ c)]
  congr 3
  unfold wS
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ 2)]
theorem lamM_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m c w : ℕ) (hw : w < 3) (φ : ℝ → ℝ) (hφ : Adm φ) :
    LamM (simF κ) (Tk k m) c w φ = bval (bdataM (LD.A (k + m) κ) c k w) φ := by
  cases k with
  | zero =>
    have hTk : Tk 0 m = ∅ := by ext i; simp [Tk]
    simp [LamM, hTk, bdataM, bval]
  | succ k' =>
    obtain ⟨Cφ, hCφ⟩ := hφ.bdd
    obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous κ).continuousOn
    have hInt : IntegrableOn (fun x : Fin (k' + 1 + m) → ℝ =>
        simF κ x * wS (Tk (k' + 1) m) w x * (∑ i ∈ Tk (k' + 1) m, x i ^ c) *
          φ (∑ i ∈ Tk (k' + 1) m, x i)) (Ici 0) := by
      have hmS : Measurable (fun x : Fin (k' + 1 + m) → ℝ => ∑ i ∈ Tk (k' + 1) m, x i ^ c) := by fun_prop
      refine intOn_Ici_box (C := |Mκ| * 4 * ((k' + 1 : ℝ)) * |Cφ|) (R := 1 / 2)
        ((((simF_measurable κ _).mul (wS_measurable _ w)).mul hmS).mul (hφ.meas.comp (by fun_prop)))
        (fun x hx => ?_) (fun x _ hne i => ?_)
      · by_cases h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2
        · have hsim : simF κ x = pe κ (∑ i, x i) := ite_eq_left_iff.mpr fun hc => absurd h hc
          rw [hsim, abs_mul, abs_mul, abs_mul]
          have h1 := hMκ (∑ i, x i) ⟨sum_Ici_nonneg hx, h.2⟩; rw [Real.norm_eq_abs] at h1
          have h2 := wS_abs_le (Tk (k' + 1) m) w hx (by linarith [h.2])
          have h3 : |∑ i ∈ Tk (k' + 1) m, x i ^ c| ≤ (k' + 1 : ℝ) := by
            have hnn : 0 ≤ ∑ i ∈ Tk (k' + 1) m, x i ^ c := Finset.sum_nonneg fun i _ => pow_nonneg (h.1 i) c
            rw [abs_of_nonneg hnn]
            calc ∑ i ∈ Tk (k' + 1) m, x i ^ c ≤ ∑ _i ∈ Tk (k' + 1) m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hxi : x i ≤ 1 := (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans (by linarith [h.2])
                  exact pow_le_one₀ (h.1 i) hxi
              _ = ((Tk (k' + 1) m).card : ℝ) := by simp
              _ = (k' + 1 : ℝ) := by rw [card_Tk]; push_cast; rfl
          have h4 := hCφ _ (sum_nonneg_of_Ici hx (Tk (k' + 1) m))
          exact mul_le_mul
            (mul_le_mul (mul_le_mul (h1.trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
              h3 (abs_nonneg _) (by positivity))
            (h4.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
        · simp only [simF, h, ↓reduceIte, zero_mul, abs_zero]; positivity
      · have h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 := by
          by_contra h; exact hne (by simp only [simF, h, ↓reduceIte, zero_mul])
        have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
        linarith [h.2]
    rw [LamM, setIntegral_Ici_append _ hInt]
    have hin : ∀ y ∈ Ici (0 : Fin (k' + 1) → ℝ), ∫ z in Ici (0 : Fin m → ℝ),
        simF κ (Fin.append y z) * wS (Tk (k' + 1) m) w (Fin.append y z) *
          (∑ i ∈ Tk (k' + 1) m, (Fin.append y z) i ^ c) * φ (∑ i ∈ Tk (k' + 1) m, Fin.append y z i) =
        (∑ i : Fin (k' + 1), y i ^ c) * (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) := by
      intro y hy
      rw [Psi, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
      have hyz := (append_mem_Ici y z).mpr ⟨hy, hz⟩
      have hpos : ∀ i, 0 ≤ Fin.append y z i := (mem_Ici_iff _).mp hyz
      rw [sum_Tk (k' + 1) m (fun i => Fin.append y z i ^ c), sum_Tk (k' + 1) m (fun i => Fin.append y z i)]
      simp only [Fin.append_left]
      have hw' : wS (Tk (k' + 1) m) w (Fin.append y z) = wS (∅ : Finset (Fin m)) w z := by
        unfold wS
        rw [sum_Tk_compl, sum_Tk_compl (k' + 1) m (fun i => Fin.append y z i ^ 2), Finset.compl_empty]
        simp [Fin.append_right]
      have hF : simF κ (Fin.append y z) = kfun κ (∑ i, y i) (∑ i, z i) := by
        unfold simF kfun
        rw [sum_append]
        simp [hpos]
      rw [hw', hF]; ring
    rw [setIntegral_congr_fun measurableSet_Ici hin]
    have hPsi : ∀ s, 0 ≤ s → Psi κ m w s = if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0 := by
      intro s hs
      split_ifs with h
      · exact Psi_eq κ hκ m w hw hs h
      · exact Psi_zero_of_gt κ m w (not_le.mp h)
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous (simpPsi κ m w)).continuousOn
    set G : ℝ → ℝ := fun s => if 0 ≤ s then φ s * (if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0) else 0 with hG
    have hGm : Measurable G :=
      Measurable.ite measurableSet_Ici (hφ.meas.mul (Measurable.ite measurableSet_Iic
        (pe_continuous _).measurable measurable_const)) measurable_const
    have hGb : ∃ C, ∀ y, |G y| ≤ C := by
      refine ⟨|Cφ| * |Mp|, fun y => ?_⟩
      simp only [hG]
      split_ifs with h1 h2
      · rw [abs_mul]
        have := hMp y ⟨h1, h2⟩; rw [Real.norm_eq_abs] at this
        exact mul_le_mul ((hCφ y h1).trans (le_abs_self _)) (this.trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _)
      · simp; positivity
      · simp; positivity
    have hGs : ∃ R, ∀ y, R < y → G y = 0 := ⟨1 / 2, fun y hy => by
      have h0 : (0 : ℝ) ≤ y := by linarith
      have h1 : ¬ y ≤ 1 / 2 := not_le.mpr hy
      simp only [hG, h0, h1, ↓reduceIte, mul_zero]⟩
    have htermInt : ∀ i : Fin (k' + 1), IntegrableOn (fun y : Fin (k' + 1) → ℝ => y i ^ c * G (∑ j, y j)) (Ici 0) := by
      intro i
      obtain ⟨CG, hCG⟩ := hGb
      refine intOn_Ici_box (C := |CG|) (R := 1 / 2)
        (((measurable_pi_apply i).pow_const c).mul (hGm.comp (by fun_prop))) (fun y hy => ?_) (fun y hy hne j => ?_)
      · by_cases hs : ∑ j, y j ≤ 1 / 2
        · rw [abs_mul, abs_of_nonneg (pow_nonneg ((mem_Ici_iff y).mp hy i) c)]
          have hyi : y i ≤ 1 := (Finset.single_le_sum (fun j _ => (mem_Ici_iff y).mp hy j)
            (Finset.mem_univ i)).trans (by linarith)
          exact mul_le_of_le_one_left (abs_nonneg CG) (pow_le_one₀ ((mem_Ici_iff y).mp hy i) hyi) |>.trans'
            (mul_le_mul_of_nonneg_left ((hCG _).trans (le_abs_self _)) (pow_nonneg ((mem_Ici_iff y).mp hy i) c))
        · have hG0 : G (∑ j, y j) = 0 := by
            simp only [hG, sum_Ici_nonneg hy, hs, ↓reduceIte, mul_zero]
          rw [hG0, mul_zero, abs_zero]; exact abs_nonneg _
      · have hs : ∑ l, y l ≤ 1 / 2 := by
          by_contra h
          exact hne (by simp only [hG, sum_Ici_nonneg hy, h, ↓reduceIte, mul_zero])
        exact (Finset.single_le_sum (fun l _ => (mem_Ici_iff y).mp hy l) (Finset.mem_univ j)).trans hs
    have hDir : ∀ i : Fin (k' + 1), ∫ y in Ici (0 : Fin (k' + 1) → ℝ), y i ^ c * G (∑ j, y j) =
        (c.factorial : ℝ) / ((c + k').factorial : ℝ) * ∫ s in Ici (0 : ℝ), s ^ (c + k') * G s := by
      intro i
      have hD := Raw.dirichlet_sum k' (Pi.single i c) G hGm hGb hGs
      have hp : ∀ y : Fin (k' + 1) → ℝ, ∏ j, y j ^ (Pi.single i c : Fin (k' + 1) → ℕ) j = y i ^ c := fun y => by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
        simp
      have hf : ∏ j, (((Pi.single i c : Fin (k' + 1) → ℕ) j).factorial : ℝ) = (c.factorial : ℝ) := by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
        simp
      have hs : ∑ j, (Pi.single i c : Fin (k' + 1) → ℕ) j = c := by
        rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
      simp only [hp, hf, hs] at hD
      exact hD
    have houter : ∫ y in Ici (0 : Fin (k' + 1) → ℝ), (∑ i : Fin (k' + 1), y i ^ c) * (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) =
        (((k' + 1) * c.factorial : ℕ) : ℝ) / ((c + k').factorial : ℝ) *
          ∫ s in Ici (0 : ℝ), s ^ (c + k') * G s := by
      rw [setIntegral_congr_fun measurableSet_Ici
        (g := fun y => ∑ i : Fin (k' + 1), y i ^ c * G (∑ j, y j))
        (fun y hy => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hG, sum_Ici_nonneg hy, ↓reduceIte]
          rw [hPsi _ (sum_Ici_nonneg hy)]),
        integral_finsetSum _ fun i _ => htermInt i]
      simp_rw [hDir]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [houter]
    show _ = ((1 : ℚ) : ℝ) * ∫ t in Ici 0,
      pf [(1 / 2, pmul (pmono (c + k') ((((k' + 1) * Nat.factorial c : ℕ) : ℚ) / ((Nat.factorial (c + k') : ℕ) : ℚ)))
        (simpPsi κ (k' + 1 + m - (k' + 1)) w))] t * φ t
    rw [show k' + 1 + m - (k' + 1) = m by omega, Rat.cast_one, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
    have hs0 : (0 : ℝ) ≤ s := hs
    simp only [hG, hs0, ↓reduceIte, pf_cons, pf_nil, add_zero, MD.pc]
    by_cases h : s ≤ 1 / 2
    · have hq : s ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
      simp only [h, hq, and_self, ↓reduceIte, pe_pmul, pe_pmono]
      push_cast; ring
    · simp only [h, ↓reduceIte, hφ.supp s (not_le.mp h)]
      ring
theorem blockOKM_A (κ : List ℚ) (hκ : κ.length ≤ 2) (n c : ℕ) :
    BlockOKM (LD.A n κ) c (simF κ (n := n)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdataM] at h⟩
  · have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    set k := S.card
    have key : ∀ (n' : ℕ) (hn : n' = k + m) (S' : Finset (Fin n')), S'.card = k →
        LamM (simF κ) S' c w φ = bval (bdataM (LD.A n' κ) c k w) φ := by
      intro n' hn S' hS'
      subst hn
      rw [lamM_congr_card (simF κ) (simF_perm κ) S' (Tk k m) (by rw [hS', card_Tk]),
        lamM_Tk κ hκ k m c w hw φ hφ]
    exact key n hm S rfl
  · cases k with
    | zero => simp [bdataM] at h
    | succ k' =>
      simp only [bdataM, BD.r.injEq] at h
      rw [← h.2]
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]; norm_num
theorem DdG_perm (P κ : Polynomial ℝ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    DdG P κ θ r (fun i => u (π i)) = DdG P κ θ r u := by
  unfold DdG
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j; simp only [Finset.mem_compl, Finset.mem_map_equiv]
  simp only [XS, hc, Finset.card_map, Finset.sum_map]
  rfl
theorem intOn_mul_DdG {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * DdG P κ θ r u) (Ici 0) := by
  have hD := DdG_continuousOn (κ := κ) hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
    (hD.mono Icc_subset_Ici_self)
  refine integrableOn_Ici_of_bdd (C := C * M) (R := R)
    (hH.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) (fun x hx => ?_)
    (fun x hx => hR x (left_ne_zero_of_mul hx))
  have hxB : x ∈ Icc (0 : Fin r → ℝ) (fun _ => R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  have h1 := hM x hxB
  rw [Real.norm_eq_abs] at h1
  rw [abs_mul]
  exact mul_le_mul (hC x) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC x))
theorem DeltaG_conc {P κ : Polynomial ℝ} {θ : ℝ} {K : Kern} {n : ℕ} (hK : Conc K n) :
    DeltaG P κ θ 1 K = (n.factorial : ℝ)⁻¹ * ∫ u in Ici (0 : Fin n → ℝ), K.f n u * DdG P κ θ n u := by
  unfold DeltaG
  rw [tsum_eq_single n]
  · simp [Kern.dilate_one]
  · intro r hr
    simp [Kern.dilate_one, hK r hr]
theorem deltaG_single_mul {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    DeltaG P κ θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ *
        ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG P κ θ (n1 + n2) u := by
  rw [DeltaG_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG P κ θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG P κ θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      simp only [h1, ↓reduceIte]
      rw [← setIntegral_Ici_perm (fun u => gF F1 F2 u * DdG P κ θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, h2, ↓reduceDIte, permS_left, permS_right, DdG_perm]
    · simp [h1]
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG P κ θ (n1 + n2) u) (Ici 0) := by
    intro S
    by_cases h1 : S.card = n1
    · by_cases h2 : Sᶜ.card = n2
      · simp only [h1, h2, ↓reduceDIte]
        refine intOn_mul_DdG (κ := κ) hP0 hθ
          ((hm1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
            (hm2.comp (Measurable.of_eval fun i => measurable_pi_apply _)))
          (C := C1 * C2) (R := R)
          (fun u => by rw [abs_mul]; exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC1 0)))
          (fun u hu i => ?_)
        have hA := hR1 _ (left_ne_zero_of_mul hu)
        have hB := hR2 _ (right_ne_zero_of_mul hu)
        by_cases hi : i ∈ S
        · obtain ⟨a, ha⟩ : ∃ a, S.orderEmbOfFin rfl a = i := by
            have : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this
          have := hA (Fin.cast h1 a); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [ha] at this
        · obtain ⟨b, hb⟩ : ∃ b, Sᶜ.orderEmbOfFin rfl b = i := by
            have : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hi
            exact this
          have := hB (Fin.cast h2 b); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [hb] at this
      · simp only [h2, ↓reduceDIte, mul_zero, zero_mul]; exact integrableOn_zero
    · simp only [h1, ↓reduceDIte, zero_mul]; exact integrableOn_zero
  rw [integral_finsetSum _ fun S _ => hint S, Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((Finset.univ : Finset (Finset (Fin (n1 + n2)))).filter fun S => S.card = n1).card =
      (n1 + n2).choose n1 := by
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcount, ← mul_assoc, Nat.choose_symm_add]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial n1 n2
  have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (n2.factorial : ℝ) ≠ 0 := by positivity
  have hf : ((n1 + n2).factorial : ℝ) ≠ 0 := by positivity
  have hc : (((n1 + n2).choose n2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← h]; push_cast
  field_simp
def tmE (m : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  wS S1 w1 x * (wS S2 w2 y * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM1 (m c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  (wS S1 w1 x * ∑ i ∈ S1, x i ^ c) * (wS S2 w2 y * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM2 (m c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  wS S1 w1 x * ((wS S2 w2 y * ∑ i ∈ S2, y i ^ c) * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
theorem intOn_tmE {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmE m S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * (4 * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul (((wS_measurable S1 w1).comp hmx).mul
      (((wS_measurable S2 w2).comp hmy).mul ((efun_measurable m).comp (by fun_prop))))) (fun u _ => ?_)
    (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      rw [gF_eq, tmE, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) (mul_le_mul (wS_abs_le S2 w2 hyI hy.2)
          (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
          (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM1 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM1 m c S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * ((4 * (n1 : ℝ)) * (4 * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      ((((wS_measurable S1 w1).comp hmx).mul (by fun_prop)).mul
        (((wS_measurable S2 w2).comp hmy).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : |∑ i ∈ S1, xu u i ^ c| ≤ (n1 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hx.1 i) c)]
        calc ∑ i ∈ S1, xu u i ^ c ≤ ∑ _i ∈ S1, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hx.1 i) (h1.coord hF.1 i).2
          _ = (S1.card : ℝ) := by simp
          _ ≤ (n1 : ℝ) := by exact_mod_cast (show S1.card ≤ n1 by simpa using Finset.card_le_univ S1)
      rw [gF_eq, tmM1, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) hsc (abs_nonneg _) (by norm_num))
          (mul_le_mul (wS_abs_le S2 w2 hyI hy.2)
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by norm_num)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM2 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM2 m c S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * ((4 * (n2 : ℝ)) * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      (((wS_measurable S1 w1).comp hmx).mul
        ((((wS_measurable S2 w2).comp hmy).mul (by fun_prop)).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : |∑ i ∈ S2, yu u i ^ c| ≤ (n2 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hy.1 i) c)]
        calc ∑ i ∈ S2, yu u i ^ c ≤ ∑ _i ∈ S2, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hy.1 i) (h2.coord hF.2 i).2
          _ = (S2.card : ℝ) := by simp
          _ ≤ (n2 : ℝ) := by exact_mod_cast (show S2.card ≤ n2 by simpa using Finset.card_le_univ S2)
      rw [gF_eq, tmM2, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (wS_abs_le S1 w1 hxI hx.2)
          (mul_le_mul (mul_le_mul (wS_abs_le S2 w2 hyI hy.2) hsc (abs_nonneg _) (by norm_num))
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem pair_termE {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmE m S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdata L1 S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmE h1.ok h2.ok m S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmE m S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * inner2E (bdata L2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmE]
    rw [← bval_shiftE _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.ok.block.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.ok.bd _ _) (bdata_noR2 h1.noJ2 _ _) (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _),
    ← h1.ok.block.1 S1 w1 hw1 _ (adm_inner2E _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m), Lam]
theorem pair_termE_M1 {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM1 m c S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdataM L1 c S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM1 h1.ok h2.ok m c S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM1 m c S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * (∑ i ∈ S1, x i ^ c) * inner2E (bdata L2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM1]
    rw [← bval_shiftE _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.ok.block.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.blockM.2.1 _ _) (h1.blockM.2.2 _ _) (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _),
    ← h1.blockM.1 S1 w1 hw1 _ (adm_inner2E _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m), LamM]
theorem pair_termE_M2 {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM2 m c S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdata L1 S1.card w1) (bdataM L2 c S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM2 h1.ok h2.ok m c S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM2 m c S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * inner2E (bdataM L2 c S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM2]
    rw [← bval_shiftE _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.blockM.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), LamM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.ok.bd _ _) (bdata_noR2 h1.noJ2 _ _) (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _),
    ← h1.ok.block.1 S1 w1 hw1 _ (adm_inner2E _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m), Lam]
def TGM (j c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  let fj : ℝ := (j.factorial : ℝ);
  let fcj : ℝ := (c.factorial : ℝ) * (j.factorial : ℝ);
  -(fj * ((tmM1 j c S1 S2 x y 1 0 + tmM1 j c S1 S2 x y 0 1 - 1 / 2 * tmM1 j c S1 S2 x y 0 0 +
            tmM1 j c S1 S2 x y 2 2 + tmM1 (j + 1) c S1 S2 x y 0 0 - tmM1 (j + 1) c S1 S2 x y 2 0 -
            tmM1 (j + 1) c S1 S2 x y 0 2) +
          (tmM2 j c S1 S2 x y 1 0 + tmM2 j c S1 S2 x y 0 1 - 1 / 2 * tmM2 j c S1 S2 x y 0 0 +
            tmM2 j c S1 S2 x y 2 2 + tmM2 (j + 1) c S1 S2 x y 0 0 - tmM2 (j + 1) c S1 S2 x y 2 0 -
            tmM2 (j + 1) c S1 S2 x y 0 2))) +
    fcj * (-tmE (c + j + 1) S1 S2 x y 0 0 + tmE (c + j + 1) S1 S2 x y 2 0 + tmE (c + j + 1) S1 S2 x y 0 2) +
    (((c : ℝ) - 1) / 2 * fcj) * tmE (c + j + 2) S1 S2 x y 0 0
theorem DdG_split (j c : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    DdG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) (n1 + n2) u =
      (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
        (-1 : ℝ) ^ (S1.card + S2.card) * TGM j c S1 S2 (xu u) (yu u) := by
  unfold DdG
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S
  have hκS : ∑ i ∈ S, (Polynomial.X ^ c).eval (u i) =
      ∑ i ∈ (splitE n1 n2 S).1, xu u i ^ c + ∑ i ∈ (splitE n1 n2 S).2, yu u i ^ c := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_split S (fun i => u i ^ c)
  rw [XS, Ptilde_eq_efun j hs0, Iprim_eq_efun j hs0, f1G_pow_eq j c hs0,
    f2G_pow_eq j c hs0, If1G_pow_eq j c hs0, hκS, card_split S, sum_split S u, sum_split Sᶜ u,
    sum_split Sᶜ (fun i => u i ^ 2), split_compl]
  simp only [TGM, tmE, tmM1, tmM2, wS_zero, wS_one, wS_two, xu, yu, Nat.factorial_succ]
  push_cast
  ring
theorem integral_TGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) (Ici 0) ∧
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u) =
      ((termGM L1 L2 j c S1.card S2.card : ℚ) : ℝ) := by
  have hE := fun m w1 w2 => intOn_tmE h1.ok h2.ok m S1 S2 w1 w2
  have hM1 := fun m w1 w2 => intOn_tmM1 h1.ok h2.ok m c S1 S2 w1 w2
  have hM2 := fun m w1 w2 => intOn_tmM2 h1.ok h2.ok m c S1 S2 w1 w2
  set A1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 1 0 + gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 0 1 -
    1 / 2 * (gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 0 0) + gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 2 2 +
    gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 0 0 - gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 2 0 -
    gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 0 2
  set A2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 1 0 + gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 0 1 -
    1 / 2 * (gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 0 0) + gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 2 2 +
    gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 0 0 - gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 2 0 -
    gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 0 2
  set B1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    -(gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 0 0) +
    gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 2 0 +
    gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 0 2
  set B2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => gF F1 F2 u * tmE (c + j + 2) S1 S2 (xu u) (yu u) 0 0
  have hIA1 : IntegrableOn A1 (Ici 0) :=
    ((((((hM1 j 1 0).add (hM1 j 0 1)).sub ((hM1 j 0 0).const_mul _)).add (hM1 j 2 2)).add
      (hM1 (j + 1) 0 0)).sub (hM1 (j + 1) 2 0)).sub (hM1 (j + 1) 0 2)
  have hIA2 : IntegrableOn A2 (Ici 0) :=
    ((((((hM2 j 1 0).add (hM2 j 0 1)).sub ((hM2 j 0 0).const_mul _)).add (hM2 j 2 2)).add
      (hM2 (j + 1) 0 0)).sub (hM2 (j + 1) 2 0)).sub (hM2 (j + 1) 0 2)
  have hIB1 : IntegrableOn B1 (Ici 0) :=
    ((hE (c + j + 1) 0 0).neg.add (hE (c + j + 1) 2 0)).add (hE (c + j + 1) 0 2)
  have hIB2 : IntegrableOn B2 (Ici 0) := hE (c + j + 2) 0 0
  have heq : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) = fun u =>
      -((j.factorial : ℝ) * (A1 u + A2 u)) + ((c.factorial : ℝ) * (j.factorial : ℝ)) * B1 u +
      (((c : ℝ) - 1) / 2 * ((c.factorial : ℝ) * (j.factorial : ℝ))) * B2 u := by
    funext u; simp only [TGM, A1, A2, B1, B2]; ring
  have hI : IntegrableOn (fun u => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) (Ici 0) := by
    rw [heq]
    exact ((((hIA1.add hIA2).const_mul _).neg).add (hIB1.const_mul _)).add (hIB2.const_mul _)
  refine ⟨hI, ?_⟩
  have hvalA1 : ∫ u in Ici 0, A1 u =
      ((termXE j (bdataM L1 c S1.card 0) (bdataM L1 c S1.card 1) (bdataM L1 c S1.card 2)
        (bdata L2 S2.card 0) (bdata L2 S2.card 1) (bdata L2 S2.card 2) : ℚ) : ℝ) := by
    dsimp only [A1]
    rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (1 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (1 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        termXE]
      push_cast; ring
    all_goals first
      | exact hM1 _ _ _
      | exact (hM1 _ _ _).const_mul _
      | exact (hM1 _ _ _).add (hM1 _ _ _)
      | exact ((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)
      | exact (((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)
      | exact ((((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)).add (hM1 _ _ _)
      | exact (((((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)).add
          (hM1 _ _ _)).sub (hM1 _ _ _)
  have hvalA2 : ∫ u in Ici 0, A2 u =
      ((termXE j (bdata L1 S1.card 0) (bdata L1 S1.card 1) (bdata L1 S1.card 2)
        (bdataM L2 c S2.card 0) (bdataM L2 c S2.card 1) (bdataM L2 c S2.card 2) : ℚ) : ℝ) := by
    dsimp only [A2]
    rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (1 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (1 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        termXE]
      push_cast; ring
    all_goals first
      | exact hM2 _ _ _
      | exact (hM2 _ _ _).const_mul _
      | exact (hM2 _ _ _).add (hM2 _ _ _)
      | exact ((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)
      | exact (((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)
      | exact ((((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)).add (hM2 _ _ _)
      | exact (((((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)).add
          (hM2 _ _ _)).sub (hM2 _ _ _)
  have hvalB1 : ∫ u in Ici 0, B1 u =
      (((-tensE (c + j + 1) (bdata L1 S1.card 0) (bdata L2 S2.card 0) +
          tensE (c + j + 1) (bdata L1 S1.card 2) (bdata L2 S2.card 0) +
          tensE (c + j + 1) (bdata L1 S1.card 0) (bdata L2 S2.card 2)) : ℚ) : ℝ) := by
    dsimp only [B1]
    rw [integral_add, integral_add, integral_neg,
      pair_termE h1 h2 _ S1 S2 0 0 (by omega) (by omega),
      pair_termE h1 h2 _ S1 S2 2 0 (by omega) (by omega),
      pair_termE h1 h2 _ S1 S2 0 2 (by omega) (by omega)]
    · push_cast; ring
    · exact (hE (c + j + 1) 0 0).neg
    · exact hE (c + j + 1) 2 0
    · exact (hE (c + j + 1) 0 0).neg.add (hE (c + j + 1) 2 0)
    · exact hE (c + j + 1) 0 2
  have hvalB2 : ∫ u in Ici 0, B2 u =
      ((tensE (c + j + 2) (bdata L1 S1.card 0) (bdata L2 S2.card 0) : ℚ) : ℝ) :=
    pair_termE h1 h2 _ S1 S2 0 0 (by omega) (by omega)
  rw [heq, integral_add, integral_add, integral_neg, integral_const_mul,
    integral_add hIA1 hIA2, integral_const_mul, integral_const_mul, hvalA1, hvalA2, hvalB1, hvalB2]
  · simp only [termGM]; push_cast; ring
  · exact ((hIA1.add hIA2).const_mul _).neg
  · exact hIB1.const_mul _
  · exact (((hIA1.add hIA2).const_mul _).neg).add (hIB1.const_mul _)
  · exact hIB2.const_mul _
theorem deltaG_eq_detGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (hj : 1 ≤ j) :
    DeltaG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      (2 : ℝ) ^ j * ((detGM L1 L2 j c : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.ok.bdd
  obtain ⟨C2, hC2⟩ := h2.ok.bdd
  have hP0 : (Polynomial.X ^ j : Polynomial ℝ).eval 0 = 0 := by simp [zero_pow (show j ≠ 0 by omega)]
  rw [deltaG_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.ok.meas h2.ok.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.ok.coord hx i) (fun x hx i => h2.ok.coord hx i)]
  rw [setIntegral_congr_fun measurableSet_Ici
    (g := fun u => (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)))
    (fun u hu => by
      simp only
      rw [DdG_split j c hu, ← mul_assoc, mul_comm (gF F1 F2 u), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S2 _ => by ring)]
  rw [integral_const_mul,
    integral_finsetSum _ fun S1 _ => integrable_finsetSum _ fun S2 _ => (integral_TGM h1 h2 j S1 S2).1.const_mul _]
  simp_rw [integral_finsetSum _ fun S2 _ => (integral_TGM h1 h2 j _ S2).1.const_mul _,
    integral_const_mul, (integral_TGM h1 h2 j _ _).2]
  have hinner : ∀ k1, ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM L1 L2 j c k1 S2.card : ℚ) : ℝ) =
      ∑ k2 ∈ Finset.range (n2 + 1), (n2.choose k2 : ℝ) * ((-1 : ℝ) ^ (k1 + k2) * ((termGM L1 L2 j c k1 k2 : ℚ) : ℝ)) :=
    fun k1 => sum_by_card (fun k2 => (-1 : ℝ) ^ (k1 + k2) * ((termGM L1 L2 j c k1 k2 : ℚ) : ℝ))
  have houter := sum_by_card (n := n1)
    (fun k1 => ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM L1 L2 j c k1 S2.card : ℚ) : ℝ))
  rw [houter]
  simp_rw [hinner]
  simp only [detGM, Rat.cast_mul, sumN_eq, h1.ok.deg, h2.ok.deg]
  push_cast
  rw [one_div, ← mul_assoc, mul_comm ((n1.factorial : ℝ) * n2.factorial)⁻¹, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => by ring
theorem deltaG_mono_eq_detGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (hj : 1 ≤ j) :
    DeltaG (monoTapPoly j (1 / 2)) (Polynomial.X ^ c) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((detGM L1 L2 j c : ℚ) : ℝ) := by
  unfold monoTapPoly
  rw [DeltaG_smul, deltaG_eq_detGM h1 h2 j hj, ← mul_assoc, ← mul_pow]
  norm_num
theorem letterOKM_half (p : List ℚ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = pe p t) (c : ℕ) :
    LetterOKM (LD.J [(1 / 2, p)]) c (fun u : Fin 1 → ℝ => onHalf σ (u 0)) := by
  refine ⟨letterOK_half p σ hσ, trivial, blockOKM_J [(1 / 2, p)] (fun x hx => by
    rw [List.mem_singleton] at hx; rw [hx]; norm_num) c (onHalf σ) (fun t ht => ?_)⟩
  simp only [pf_cons, pf_nil, add_zero, MD.pc, onHalf, hσ]
  by_cases h : t ≤ 1 / 2
  · have hq : t ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
    simp only [ht, ht.le, h, hq, and_self, ↓reduceIte]
  · have h1 : ¬ (0 < t ∧ t ≤ 1 / 2) := fun h' => h h'.2
    have h2 : ¬ (0 ≤ t ∧ t ≤ ((1 / 2 : ℚ) : ℝ)) := fun h' => h (by push_cast at h'; linarith [h'.2])
    simp only [h1, h2, ↓reduceIte]
theorem letterOKM_simplex (d : ℕ) (κ : List ℚ) (hκ : κ.length ≤ 2) (K : (Fin d → ℝ) → ℝ)
    (hK : ∀ u, K u = pe κ (∑ i, u i)) (c : ℕ) :
    LetterOKM (LD.A d κ) c (onSimplex K) := by
  have e : onSimplex K = simF κ := funext fun u => by simp only [onSimplex, simF, hK]
  refine ⟨letterOK_simplex d κ hκ K hK, trivial, ?_⟩
  rw [e]
  exact blockOKM_A κ hκ d c
theorem letterOKM_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) (c : ℕ) :
    LetterOKM (LD.J ps) c (fun u : Fin 1 → ℝ => σ (u 0)) :=
  ⟨letterOK_Jgen σ h hreg ps hps hps1 hσ, trivial, blockOKM_J ps hps c σ hσ⟩
theorem letter_okM (i : ℕ) (hi : i < 28) (c : ℕ) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOKM (ldOf20 kq i) c F := by
  have h20 : ldOf20 kq i = ldOf kq i := by
    have hne : i ≠ 28 := by omega
    simp [ldOf20, hne]
  rw [h20]
  by_cases h8 : i < 8
  · interval_cases i
    · exact ⟨1, _, rfl, letterOKM_half [1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [1, 2 / 3, -4 / 3] _ (fun t => by simp [pe_cons]; ring) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 0, 0, 1] _ (fun t => by simp [pe_cons]; ring) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨3, _, rfl, letterOKM_simplex 3 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [0, 1 / 2] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_two]; ring) c⟩
    · exact ⟨3, _, rfl, letterOKM_simplex 3 [0, 1 / 3] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_three]; ring) c⟩
  · by_cases h27 : i < 27
    · have hge8 : 8 ≤ i := by omega
      have hm19 : B16.hm (i - 8) ≤ 19 := by unfold B16.hm; split_ifs <;> omega
      obtain ⟨hp1, hp2⟩ := hatPcs_ok _ hm19
      have hreg : (hatLetter 20 (B16.hm (i - 8))).Regular := by
        rw [← letterOf_hat hge8 h27]; exact letterOf_regular i
      refine ⟨1, fun u => hat 20 (B16.hm (i - 8)) (u 0), by rw [letterOf_hat hge8 h27]; rfl, ?_⟩
      rw [ldOf_hat hge8 h27]
      exact letterOKM_Jgen _ _ hreg _ hp1 hp2 (fun t ht => hat_pf _ ht) c
    · have hi27 : i = 27 := by omega
      subst hi27
      refine ⟨1, fun u => (fun u => if 0 < u then (phiW B16.W16 1 0 0 u).re else 0) (u 0), rfl, ?_⟩
      exact letterOKM_Jgen _ _ (letterOf_regular 27) [(1, kq)]
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num)
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num) (fun t ht => q_pf ht) c
theorem deltaG_eq_detGW (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c : ℕ) (hj : 1 ≤ j) :
    DeltaG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) 1 (wkern w) =
      (2 : ℝ) ^ j * ((detGW kq w j c : ℚ) : ℝ) := by
  match w, hw, hl with
  | [], _, _ =>
    rw [wkern_nil, ← Kern.mul_one' 1, one_eq_single,
      deltaG_eq_detGM (letterOKM_E c) (letterOKM_E c) j hj]
    rfl
  | [a], _, hlt =>
    obtain ⟨n, F, hk, hok⟩ := letter_okM a (hlt a (List.mem_singleton_self a)) c
    rw [wkern_cons, wkern_nil, hk, one_eq_single, deltaG_eq_detGM hok (letterOKM_E c) j hj]
    rfl
  | [a, b], _, hlt =>
    obtain ⟨n1, F1, hk1, hok1⟩ := letter_okM a (hlt a (by simp)) c
    obtain ⟨n2, F2, hk2, hok2⟩ := letter_okM b (hlt b (by simp)) c
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, deltaG_eq_detGM hok1 hok2 j hj]
    rfl
theorem deltaG_mono_eq_detGW (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c : ℕ) (hj : 1 ≤ j) :
    DeltaG (monoTapPoly j (1 / 2)) (Polynomial.X ^ c) (1 / 2) 1 (wkern w) =
      ((detGW kq w j c : ℚ) : ℝ) := by
  unfold monoTapPoly
  rw [DeltaG_smul, deltaG_eq_detGW w hw hl j c hj, ← mul_assoc, ← mul_pow]
  norm_num
end Distinct67.MarkedMixed
end
end Src_MomDetSoundG
section Src_Marked2MixedSpecZ
namespace Distinct67.WPF.MarkedMixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Distinct67.WPF.MD
def bdataM2 (L : LD) (c1 c2 k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L
    (BD.a 0)
    (fun _ => BD.a 0)
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' => Nat.casesOn (motive := fun _ => BD) k' (BD.a 0)
        (fun k'' =>
          let coef : ℚ :=
            (((k'' + 2) * (k'' + 1) * Nat.factorial c1 * Nat.factorial c2 : ℕ) : ℚ) /
              ((Nat.factorial (c1 + c2 + k'' + 1) : ℕ) : ℚ)
          BD.r 1 [(1 / 2, pmul (pmono (c1 + c2 + k'' + 1) coef) (simpPsi κ (n - (k'' + 2)) w))])))
    (fun _ _ => BD.a 0)
def onePartAux (u10 u12 b20 b22 b10 b12 u20 u22 : BD) (j cOut : ℕ) : ℚ :=
  let fcj : ℚ := ((Nat.factorial cOut * Nat.factorial j : ℕ) : ℚ)
  let p1 := fcj * (
    -tensE (cOut + j + 1) u10 b20 + tensE (cOut + j + 1) u12 b20 + tensE (cOut + j + 1) u10 b22
    - tensE (cOut + j + 1) b10 u20 + tensE (cOut + j + 1) b12 u20 + tensE (cOut + j + 1) b10 u22)
  let p2 := (((cOut : ℚ) - 1) / 2 * fcj) *
    (tensE (cOut + j + 2) u10 b20 + tensE (cOut + j + 2) b10 u20)
  p1 + p2
def termGM2 (L1 L2 : LD) (j c1 c2 k1 k2 : ℕ) : ℚ :=
  let b10 := bdata L1 k1 0; let b11 := bdata L1 k1 1; let b12 := bdata L1 k1 2
  let b20 := bdata L2 k2 0; let b21 := bdata L2 k2 1; let b22 := bdata L2 k2 2
  let m110 := bdataM L1 c1 k1 0; let m111 := bdataM L1 c1 k1 1; let m112 := bdataM L1 c1 k1 2
  let m120 := bdataM L1 c2 k1 0; let m121 := bdataM L1 c2 k1 1; let m122 := bdataM L1 c2 k1 2
  let mp10 := bdataM2 L1 c1 c2 k1 0; let mp11 := bdataM2 L1 c1 c2 k1 1; let mp12 := bdataM2 L1 c1 c2 k1 2
  let m210 := bdataM L2 c1 k2 0; let m211 := bdataM L2 c1 k2 1; let m212 := bdataM L2 c1 k2 2
  let m220 := bdataM L2 c2 k2 0; let m221 := bdataM L2 c2 k2 1; let m222 := bdataM L2 c2 k2 2
  let mp20 := bdataM2 L2 c1 c2 k2 0; let mp21 := bdataM2 L2 c1 c2 k2 1; let mp22 := bdataM2 L2 c1 c2 k2 2
  let fj : ℚ := ((Nat.factorial j : ℕ) : ℚ)
  let fc12j : ℚ := ((Nat.factorial c1 * Nat.factorial c2 * Nat.factorial j : ℕ) : ℚ)
  let bothPart := fj * (
    termXE j mp10 mp11 mp12 b20 b21 b22 + termXE j b10 b11 b12 mp20 mp21 mp22 +
    termXE j m110 m111 m112 m220 m221 m222 + termXE j m120 m121 m122 m210 m211 m212)
  let onePart := -(
    onePartAux m110 m112 b20 b22 b10 b12 m210 m212 j c2 +
    onePartAux m120 m122 b20 b22 b10 b12 m220 m222 j c1)
  let nonePart := fc12j * tensE (c1 + c2 + j + 2) b10 b20
  bothPart + onePart + nonePart
def detGM2 (L1 L2 : LD) (j c1 c2 : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) *
        termGM2 L1 L2 j c1 c2 k1 k2
def detGW2 (kq : List ℚ) (w : List ℕ) (j c1 c2 : ℕ) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) w (detGM2 LD.E LD.E j c1 c2) fun a w' =>
    List.casesOn (motive := fun _ => ℚ) w' (detGM2 (ldOf20 kq a) LD.E j c1 c2) fun b _ =>
      detGM2 (ldOf20 kq a) (ldOf20 kq b) j c1 c2
def detGM2Fast0Z (j c1 c2 : ℕ) : FracZ :=
  let fc12j : FracZ := (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1)
  fzMul fc12j (Eq0Z (c1 + c2 + j + 2))
def detGM2Fast1Z (jf : JFastZ) (j c1 c2 : ℕ) : FracZ :=
  let sp := pruneSpecZ jf.sp
  let sp1 := mulTcSpecZ c1 jf.sp
  let sp2 := mulTcSpecZ c2 jf.sp
  let scD1 := Nat.mul jf.scD (pow20F c1)
  let scD2 := Nat.mul jf.scD (pow20F c2)
  let fc1jZ : ℤ := Int.ofNat (Nat.mul (factF c1) (factF j))
  let fc2jZ : ℤ := Int.ofNat (Nat.mul (factF c2) (factF j))
  let fc12j : FracZ := (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1)
  let t0 := fzMul fc12j (fzMul jf.m0 (Eq0Z (c1 + c2 + j + 2)))
  let o1 := fzMul (fc2jZ, 2) (oneEZPairZ (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)) scD1 sp1)
  let o2 := fzMul (fc1jZ, 2) (oneEZPairZ (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)) scD2 sp2)
  let u1 := fzMul fc12j (oneEZZ (c1 + c2 + j + 2) jf.scD sp)
  fzSub t0 (fzAdd (fzAdd o1 o2) u1)
def detGM2Fast2Z (jf1 jf2 : JFastZ) (j c1 c2 : ℕ) : FracZ :=
  let sp1 := pruneSpecZ jf1.sp
  let sp2 := pruneSpecZ jf2.sp
  let sp1_1 := mulTcSpecZ c1 jf1.sp
  let sp1_2 := mulTcSpecZ c2 jf1.sp
  let sp2_1 := mulTcSpecZ c1 jf2.sp
  let sp2_2 := mulTcSpecZ c2 jf2.sp
  let scD1_1 := Nat.mul jf1.scD (pow20F c1)
  let scD1_2 := Nat.mul jf1.scD (pow20F c2)
  let scD2_1 := Nat.mul jf2.scD (pow20F c1)
  let scD2_2 := Nat.mul jf2.scD (pow20F c2)
  let fjZ : ℤ := Int.ofNat (factF j)
  let fc1jZ : ℤ := Int.ofNat (Nat.mul (factF c1) (factF j))
  let fc2jZ : ℤ := Int.ofNat (Nat.mul (factF c2) (factF j))
  let fc1j : FracZ := (fc1jZ, 1)
  let fc2j : FracZ := (fc2jZ, 1)
  let fc12j : FracZ := (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1)
  let k2c : FracZ := (Int.mul (Int.sub (Int.ofNat c2) 1) fc2jZ, 2)
  let k1c : FracZ := (Int.mul (Int.sub (Int.ofNat c1) 1) fc1jZ, 2)
  let t00 := fzMul fc12j (fzMul (fzMul jf1.m0 jf2.m0) (Eq0Z (c1 + c2 + j + 2)))
  let t10 :=
    fzAdd
      (fzSub
        (fzAdd
          (fzSub (fzMul fc2j (fzMul (fzSub jf2.m0 jf2.m2) (oneEZZ (c2 + j + 1) scD1_1 sp1_1)))
                 (fzMul k2c (fzMul jf2.m0 (oneEZZ (c2 + j + 2) scD1_1 sp1_1))))
          (fzMul fc1j (fzMul (fzSub jf2.m0 jf2.m2) (oneEZZ (c1 + j + 1) scD1_2 sp1_2))))
        (fzMul k1c (fzMul jf2.m0 (oneEZZ (c1 + j + 2) scD1_2 sp1_2))))
      (fzMul fc12j (fzMul jf2.m0 (oneEZZ (c1 + c2 + j + 2) jf1.scD sp1)))
  let t01 :=
    fzAdd
      (fzSub
        (fzAdd
          (fzSub (fzMul fc2j (fzMul (fzSub jf1.m0 jf1.m2) (oneEZZ (c2 + j + 1) scD2_1 sp2_1)))
                 (fzMul k2c (fzMul jf1.m0 (oneEZZ (c2 + j + 2) scD2_1 sp2_1))))
          (fzMul fc1j (fzMul (fzSub jf1.m0 jf1.m2) (oneEZZ (c1 + j + 1) scD2_2 sp2_2))))
        (fzMul k1c (fzMul jf1.m0 (oneEZZ (c1 + j + 2) scD2_2 sp2_2))))
      (fzMul fc12j (fzMul jf1.m0 (oneEZZ (c1 + c2 + j + 2) jf2.scD sp2)))
  let b11 :=
    fzMul (fjZ, 2)
      (fzAdd (twoEZPairZ j 1 2 scD1_1 sp1_1 scD2_2 sp2_2)
             (twoEZPairZ j 1 2 scD1_2 sp1_2 scD2_1 sp2_1))
  let o11 :=
    fzAdd
      (fzMul (fc2jZ, 2)
        (fzAdd (twoEZPairZ (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)) scD1_1 sp1_1 jf2.scD sp2)
               (twoEZPairZ (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)) jf1.scD sp1 scD2_1 sp2_1)))
      (fzMul (fc1jZ, 2)
        (fzAdd (twoEZPairZ (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)) scD1_2 sp1_2 jf2.scD sp2)
               (twoEZPairZ (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)) jf1.scD sp1 scD2_2 sp2_2)))
  let n11 := fzMul fc12j (twoEZZ (c1 + c2 + j + 2) jf1.scD sp1 jf2.scD sp2)
  fzAdd (fzSub (fzSub t00 t10) t01) (fzAdd (fzAdd b11 o11) n11)
private theorem sumN_0' (F : ℕ → ℚ) : sumN 0 F = 0 := rfl
private theorem sumN_succ' (n : ℕ) (F : ℕ → ℚ) : sumN (n + 1) F = sumN n F + F n := rfl
private theorem w0_0' : w0 0 = 1 := rfl
private theorem w0_1' : w0 1 = 1 / 2 := rfl
private theorem w0_2' : w0 2 = 0 := rfl
private theorem bdata_E' (k w : ℕ) : bdata LD.E k w = BD.a (w0 w) := rfl
private theorem bdata_J_0' (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) := rfl
private theorem bdata_J_1' (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 1 w = BD.r (w0 w) ps := rfl
private theorem bdataM_E' (c k w : ℕ) : bdataM LD.E c k w = BD.a 0 := rfl
private theorem bdataM_J_0' (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 0 w = BD.a 0 := rfl
private theorem bdataM_J_1' (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 1 w = BD.r (w0 w) (mulTcPcs c ps) := rfl
private theorem bdataM2_E' (c1 c2 k w : ℕ) : bdataM2 LD.E c1 c2 k w = BD.a 0 := rfl
private theorem bdataM2_J' (ps : List (ℚ × List ℚ)) (c1 c2 k w : ℕ) : bdataM2 (LD.J ps) c1 c2 k w = BD.a 0 := rfl
private theorem tensE_aa' (m : ℕ) (a1 a2 : ℚ) : tensE m (BD.a a1) (BD.a a2) = a1 * a2 * Eq0 m (1 / 2) := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ar' (m : ℕ) (a1 s2 : ℚ) (r2 : List (ℚ × List ℚ)) : tensE m (BD.a a1) (BD.r s2 r2) = a1 * s2 * oneE m r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ra' (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (a2 : ℚ) : tensE m (BD.r s1 r1) (BD.a a2) = a2 * s1 * oneE m r1 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_rr' (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (s2 : ℚ) (r2 : List (ℚ × List ℚ)) :
    tensE m (BD.r s1 r1) (BD.r s2 r2) = s1 * s2 * twoE m r1 r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
theorem detGM2_eq_detGM2Fast0Z (j c1 c2 : ℕ) :
    detGM2 LD.E LD.E j c1 c2 = fzToQ (detGM2Fast0Z j c1 c2) := by
  unfold detGM2 detGM2Fast0Z
  simp only [LD.deg, sumN_succ', sumN_0', Nat.choose_zero_right, Nat.choose_self,
    termGM2, termXE, onePartAux,
    bdata_E', bdataM_E', bdataM2_E', tensE_aa', w0_0', w0_1', w0_2',
    fzToQ_mul, fzToQ_Eq0Z]
  unfold fzToQ
  change _ = (((factF c1 * factF c2 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) * _
  rw [factF_eq c1, factF_eq c2, factF_eq j]
  push_cast; ring
theorem detGM2_eq_detGM2Fast1Z {ps : List (ℚ × List ℚ)} {jf : JFastZ}
    (h : JFastZOK ps jf) (j c1 c2 : ℕ) :
    detGM2 (LD.J ps) LD.E j c1 c2 = fzToQ (detGM2Fast1Z jf j c1 c2) := by
  have hp : HasSpec ps (toSpec (1 / (jf.scD : ℚ)) (pruneSpecZ jf.sp)) := hasSpec_prune h.hsp
  have hs1 : HasSpec (mulTcPcs c1 ps) (toSpec (1 / ((Nat.mul jf.scD (pow20F c1) : ℕ) : ℚ)) (mulTcSpecZ c1 jf.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c1 h.hsp
  have hs2 : HasSpec (mulTcPcs c2 ps) (toSpec (1 / ((Nat.mul jf.scD (pow20F c2) : ℕ) : ℚ)) (mulTcSpecZ c2 jf.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c2 h.hsp
  unfold detGM2 detGM2Fast1Z
  dsimp only
  simp only [LD.deg, sumN_succ', sumN_0', Nat.choose_zero_right, Nat.choose_self,
    termGM2, termXE, onePartAux,
    bdata_E', bdata_J_0', bdata_J_1', bdataM_E', bdataM_J_0', bdataM_J_1',
    bdataM2_E', bdataM2_J', tensE_aa', tensE_ra', w0_0', w0_1', w0_2',
    fzToQ_sub, fzToQ_add, fzToQ_mul, fzToQ_Eq0Z, fzToQ_oneEZZ]
  rw [fzToQ_oneEZPairZ hs1 (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)),
      fzToQ_oneEZPairZ hs2 (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)),
      ← oneE_eq_oneEZ hp (c1 + c2 + j + 2), h.hm0]
  have hf12 : fzToQ (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1) =
      ((c1.factorial * c2.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c1 * factF c2 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _
    rw [factF_eq c1, factF_eq c2, factF_eq j]; push_cast; ring
  have hf1 : fzToQ (Int.ofNat (Nat.mul (factF c1) (factF j)), 2) =
      ((c1.factorial * j.factorial : ℕ) : ℚ) / 2 := by
    unfold fzToQ; change (((factF c1 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c1, factF_eq j]; push_cast; ring
  have hf2 : fzToQ (Int.ofNat (Nat.mul (factF c2) (factF j)), 2) =
      ((c2.factorial * j.factorial : ℕ) : ℚ) / 2 := by
    unfold fzToQ; change (((factF c2 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c2, factF_eq j]; push_cast; ring
  have hsub1 : ((Int.sub 1 (Int.ofNat c1) : ℤ) : ℚ) = 1 - (c1 : ℚ) := by
    change ((1 - (c1 : ℤ) : ℤ) : ℚ) = _; push_cast; ring
  have hsub2 : ((Int.sub 1 (Int.ofNat c2) : ℤ) : ℚ) = 1 - (c2 : ℚ) := by
    change ((1 - (c2 : ℤ) : ℤ) : ℚ) = _; push_cast; ring
  rw [hf12, hf1, hf2, hsub1, hsub2]
  push_cast; ring
theorem detGM2_eq_detGM2Fast2Z {ps1 ps2 : List (ℚ × List ℚ)} {jf1 jf2 : JFastZ}
    (h1 : JFastZOK ps1 jf1) (h2 : JFastZOK ps2 jf2) (j c1 c2 : ℕ) :
    detGM2 (LD.J ps1) (LD.J ps2) j c1 c2 = fzToQ (detGM2Fast2Z jf1 jf2 j c1 c2) := by
  have hp1 : HasSpec ps1 (toSpec (1 / (jf1.scD : ℚ)) (pruneSpecZ jf1.sp)) := hasSpec_prune h1.hsp
  have hp2 : HasSpec ps2 (toSpec (1 / (jf2.scD : ℚ)) (pruneSpecZ jf2.sp)) := hasSpec_prune h2.hsp
  have h1c1 : HasSpec (mulTcPcs c1 ps1) (toSpec (1 / ((Nat.mul jf1.scD (pow20F c1) : ℕ) : ℚ)) (mulTcSpecZ c1 jf1.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c1 h1.hsp
  have h1c2 : HasSpec (mulTcPcs c2 ps1) (toSpec (1 / ((Nat.mul jf1.scD (pow20F c2) : ℕ) : ℚ)) (mulTcSpecZ c2 jf1.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c2 h1.hsp
  have h2c1 : HasSpec (mulTcPcs c1 ps2) (toSpec (1 / ((Nat.mul jf2.scD (pow20F c1) : ℕ) : ℚ)) (mulTcSpecZ c1 jf2.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c1 h2.hsp
  have h2c2 : HasSpec (mulTcPcs c2 ps2) (toSpec (1 / ((Nat.mul jf2.scD (pow20F c2) : ℕ) : ℚ)) (mulTcSpecZ c2 jf2.sp)) := by
    rw [inv_scD_pow20]; exact hasSpec_mulTc c2 h2.hsp
  have hnn1c1 : ∀ z ∈ mulTcPcs c1 ps1, (0 : ℚ) ≤ z.1 := nonneg_mulTcPcs c1 ps1 h1.hnn
  have hnn1c2 : ∀ z ∈ mulTcPcs c2 ps1, (0 : ℚ) ≤ z.1 := nonneg_mulTcPcs c2 ps1 h1.hnn
  unfold detGM2 detGM2Fast2Z
  dsimp only
  simp only [LD.deg, sumN_succ', sumN_0', Nat.choose_zero_right, Nat.choose_self,
    termGM2, termXE, onePartAux,
    bdata_J_0', bdata_J_1', bdataM_J_0', bdataM_J_1', bdataM2_J',
    tensE_aa', tensE_ar', tensE_ra', tensE_rr', w0_0', w0_1', w0_2',
    fzToQ_sub, fzToQ_add, fzToQ_mul, fzToQ_Eq0Z, fzToQ_oneEZZ, fzToQ_twoEZZ]
  rw [fzToQ_twoEZPairZ h1c1 h2c2 hnn1c1 j 1 2,
      fzToQ_twoEZPairZ h1c2 h2c1 hnn1c2 j 1 2,
      fzToQ_twoEZPairZ h1c1 hp2 hnn1c1 (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)),
      fzToQ_twoEZPairZ hp1 h2c1 h1.hnn (c2 + j + 1) 2 (Int.sub 1 (Int.ofNat c2)),
      fzToQ_twoEZPairZ h1c2 hp2 hnn1c2 (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)),
      fzToQ_twoEZPairZ hp1 h2c2 h1.hnn (c1 + j + 1) 2 (Int.sub 1 (Int.ofNat c1)),
      ← twoE_eq_twoEZ hp1 hp2 h1.hnn (c1 + c2 + j + 2),
      ← oneE_eq_oneEZ h1c1 (c2 + j + 1), ← oneE_eq_oneEZ h1c1 (c2 + j + 2),
      ← oneE_eq_oneEZ h1c2 (c1 + j + 1), ← oneE_eq_oneEZ h1c2 (c1 + j + 2),
      ← oneE_eq_oneEZ hp1 (c1 + c2 + j + 2),
      ← oneE_eq_oneEZ h2c1 (c2 + j + 1), ← oneE_eq_oneEZ h2c1 (c2 + j + 2),
      ← oneE_eq_oneEZ h2c2 (c1 + j + 1), ← oneE_eq_oneEZ h2c2 (c1 + j + 2),
      ← oneE_eq_oneEZ hp2 (c1 + c2 + j + 2),
      h1.hm0, h1.hm2, h2.hm0, h2.hm2]
  have hfj2 : fzToQ (Int.ofNat (factF j), 2) = (j.factorial : ℚ) / 2 := by
    unfold fzToQ; change ((factF j : ℤ) : ℚ) / (2 : ℕ) = _; rw [factF_eq j]; push_cast; ring
  have hfc1j : fzToQ (Int.ofNat (Nat.mul (factF c1) (factF j)), 1) = ((c1.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c1 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq c1, factF_eq j]; push_cast; ring
  have hfc2j : fzToQ (Int.ofNat (Nat.mul (factF c2) (factF j)), 1) = ((c2.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c2 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq c2, factF_eq j]; push_cast; ring
  have hfc1j2 : fzToQ (Int.ofNat (Nat.mul (factF c1) (factF j)), 2) = ((c1.factorial * j.factorial : ℕ) : ℚ) / 2 := by
    unfold fzToQ; change (((factF c1 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _; rw [factF_eq c1, factF_eq j]; push_cast; ring
  have hfc2j2 : fzToQ (Int.ofNat (Nat.mul (factF c2) (factF j)), 2) = ((c2.factorial * j.factorial : ℕ) : ℚ) / 2 := by
    unfold fzToQ; change (((factF c2 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _; rw [factF_eq c2, factF_eq j]; push_cast; ring
  have hfc12j : fzToQ (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1) =
      ((c1.factorial * c2.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c1 * factF c2 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _
    rw [factF_eq c1, factF_eq c2, factF_eq j]; push_cast; ring
  have hk1c : fzToQ (Int.mul (Int.sub (Int.ofNat c1) 1) (Int.ofNat (Nat.mul (factF c1) (factF j))), 2) =
      ((c1 : ℚ) - 1) / 2 * ((c1.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change ((((c1 : ℤ) - 1) * (factF c1 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c1, factF_eq j]; push_cast; ring
  have hk2c : fzToQ (Int.mul (Int.sub (Int.ofNat c2) 1) (Int.ofNat (Nat.mul (factF c2) (factF j))), 2) =
      ((c2 : ℚ) - 1) / 2 * ((c2.factorial * j.factorial : ℕ) : ℚ) := by
    unfold fzToQ; change ((((c2 : ℤ) - 1) * (factF c2 * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq c2, factF_eq j]; push_cast; ring
  have hsub1 : ((Int.sub 1 (Int.ofNat c1) : ℤ) : ℚ) = 1 - (c1 : ℚ) := by
    change ((1 - (c1 : ℤ) : ℤ) : ℚ) = _; push_cast; ring
  have hsub2 : ((Int.sub 1 (Int.ofNat c2) : ℤ) : ℚ) = 1 - (c2 : ℚ) := by
    change ((1 - (c2 : ℤ) : ℤ) : ℚ) = _; push_cast; ring
  rw [hfj2, hfc1j, hfc2j, hfc1j2, hfc2j2, hfc12j, hk1c, hk2c, hsub1, hsub2]
  push_cast; ring
theorem bdzRelM2_E (c1 c2 k : ℕ) {w : ℕ} (_ : w < 3) :
    BDZRel (bdataM2 LD.E c1 c2 k w) (bdataMZ_zero k w) :=
  fzToQ_zero.symm
theorem bdzRelM2_J (ps : List (ℚ × List ℚ)) (c1 c2 k : ℕ) {w : ℕ} (_ : w < 3) :
    BDZRel (bdataM2 (LD.J ps) c1 c2 k w) (bdataMZ_zero k w) :=
  fzToQ_zero.symm
def bdataM2Z_A (d kIdx c1 c2 k w : ℕ) : BDZ :=
  match k with
  | 0 => BDZ.a fzZero
  | 1 => BDZ.a fzZero
  | k'' + 2 => BDZ.r (1, 1) 23040
      (monoPsiSpecZ (c1 + c2 + k'' + 1)
        (Nat.mul (Nat.mul (Nat.mul (k'' + 2) (k'' + 1)) (factF c1)) (factF c2))
        (psiEntry kIdx (d - (k'' + 2)) w))
theorem bdzRelM2_A {d kIdx : ℕ} (_ : d < 4) (hk : kIdx < 3) (c1 c2 k : ℕ) {w : ℕ} (hw : w < 3) :
    BDZRel (bdataM2 (LD.A d (kappaOfIdx kIdx)) c1 c2 k w) (bdataM2Z_A d kIdx c1 c2 k w) := by
  match k with
  | 0 => exact fzToQ_zero.symm
  | 1 => exact fzToQ_zero.symm
  | k'' + 2 =>
    dsimp only [bdataM2, bdataM2Z_A, BDZRel]
    rw [psiEntry_eq kIdx hk (d - (k'' + 2)) (by omega) w hw, ← factF_eq c1, ← factF_eq c2]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · exact hasSpec_monoPsi (c1 + c2 + k'' + 1)
        ((k'' + 2) * (k'' + 1) * factF c1 * factF c2) 23040 (psiEntry kIdx (d - (k'' + 2)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num
def letter2ZOf (x c1 c2 : ℕ) :
    Option (ℕ × (ℕ → ℕ → BDZ) × (ℕ → ℕ → BDZ) × (ℕ → ℕ → BDZ) × (ℕ → ℕ → BDZ)) :=
  match jFastZOf x with
  | some jf => some (1, bdataZ_J jf, bdataMZ_J jf c1, bdataMZ_J jf c2, bdataMZ_zero)
  | none =>
    match aLetterInfo x with
    | some (d, kIdx) =>
        some (d, bdataZ_A d kIdx, bdataMZ_A d kIdx c1, bdataMZ_A d kIdx c2, bdataM2Z_A d kIdx c1 c2)
    | none => none
theorem letter2ZOf_sound {x c1 c2 deg : ℕ} {fb fm1 fm2 fmp : ℕ → ℕ → BDZ}
    (h : letter2ZOf x c1 c2 = some (deg, fb, fm1, fm2, fmp)) :
    (ldOf20 kq x).deg = deg ∧
    (∀ k w, w < 3 → BDZRel (bdata (ldOf20 kq x) k w) (fb k w)) ∧
    (∀ k w, w < 3 → BDZRel (bdataM (ldOf20 kq x) c1 k w) (fm1 k w)) ∧
    (∀ k w, w < 3 → BDZRel (bdataM (ldOf20 kq x) c2 k w) (fm2 k w)) ∧
    (∀ k w, w < 3 → BDZRel (bdataM2 (ldOf20 kq x) c1 c2 k w) (fmp k w)) := by
  unfold letter2ZOf at h
  cases hj : jFastZOf x with
  | some jf =>
    rw [hj] at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, hp4⟩
    rcases Prod.mk.inj hp4 with ⟨rfl, rfl⟩
    obtain ⟨ps, hld, hok⟩ := jFastZOf_sound hj
    rw [hld]
    exact ⟨rfl, fun k _ hw => bdzRel_J hok k hw, fun k _ hw => bdzRelM_J hok c1 k hw,
      fun k _ hw => bdzRelM_J hok c2 k hw, fun k _ hw => bdzRelM2_J ps c1 c2 k hw⟩
  | none =>
    rw [hj] at h
    cases ha : aLetterInfo x with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha] at h; rcases p with ⟨d, kIdx⟩
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
      rcases Prod.mk.inj hp3 with ⟨rfl, hp4⟩
      rcases Prod.mk.inj hp4 with ⟨rfl, rfl⟩
      obtain ⟨hld, hd, hk⟩ := ldOf20_aLetter ha
      rw [hld]
      exact ⟨rfl, fun k _ hw => bdzRel_A hd hk k hw, fun k _ hw => bdzRelM_A hd hk c1 k hw,
        fun k _ hw => bdzRelM_A hd hk c2 k hw, fun k _ hw => bdzRelM2_A hd hk c1 c2 k hw⟩
def onePartAuxZ (u10 u12 b20 b22 b10 b12 u20 u22 : BDZ) (j cOut : ℕ) : FracZ :=
  let fcjZ : ℤ := Int.ofNat (Nat.mul (factF cOut) (factF j))
  let fcj : FracZ := (fcjZ, 1)
  let s1 := fzAdd (fzAdd (fzNeg (tensEZ (cOut + j + 1) u10 b20)) (tensEZ (cOut + j + 1) u12 b20))
                  (tensEZ (cOut + j + 1) u10 b22)
  let s2 := fzAdd (fzAdd (fzSub s1 (tensEZ (cOut + j + 1) b10 u20)) (tensEZ (cOut + j + 1) b12 u20))
                  (tensEZ (cOut + j + 1) b10 u22)
  let p1 := fzMul fcj s2
  let p2 := fzMul (Int.mul (Int.sub (Int.ofNat cOut) 1) fcjZ, 2)
    (fzAdd (tensEZ (cOut + j + 2) u10 b20) (tensEZ (cOut + j + 2) b10 u20))
  fzAdd p1 p2
theorem onePartAux_eq_Z {u10 u12 b20 b22 b10 b12 u20 u22 : BD}
    {u10' u12' b20' b22' b10' b12' u20' u22' : BDZ}
    (hu10 : BDZRel u10 u10') (hu12 : BDZRel u12 u12')
    (hb20 : BDZRel b20 b20') (hb22 : BDZRel b22 b22')
    (hb10 : BDZRel b10 b10') (hb12 : BDZRel b12 b12')
    (hu20 : BDZRel u20 u20') (hu22 : BDZRel u22 u22') (j cOut : ℕ) :
    onePartAux u10 u12 b20 b22 b10 b12 u20 u22 j cOut =
      fzToQ (onePartAuxZ u10' u12' b20' b22' b10' b12' u20' u22' j cOut) := by
  unfold onePartAux onePartAuxZ
  dsimp only
  simp only [fzToQ_add, fzToQ_sub, fzToQ_neg, fzToQ_mul,
    ← tensE_eq_tensEZ (cOut + j + 1) hu10 hb20,
    ← tensE_eq_tensEZ (cOut + j + 1) hu12 hb20,
    ← tensE_eq_tensEZ (cOut + j + 1) hu10 hb22,
    ← tensE_eq_tensEZ (cOut + j + 1) hb10 hu20,
    ← tensE_eq_tensEZ (cOut + j + 1) hb12 hu20,
    ← tensE_eq_tensEZ (cOut + j + 1) hb10 hu22,
    ← tensE_eq_tensEZ (cOut + j + 2) hu10 hb20,
    ← tensE_eq_tensEZ (cOut + j + 2) hb10 hu20]
  have hfcj : fzToQ (Int.ofNat (Nat.mul (factF cOut) (factF j)), 1) =
      ((Nat.factorial cOut * Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF cOut * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _
    rw [factF_eq cOut, factF_eq j]; push_cast; ring
  have hc2' : fzToQ (Int.mul (Int.sub (Int.ofNat cOut) 1) (Int.ofNat (Nat.mul (factF cOut) (factF j))), 2) =
      ((cOut : ℚ) - 1) / 2 * ((Nat.factorial cOut * Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change ((((cOut : ℤ) - 1) * (factF cOut * factF j : ℕ) : ℤ) : ℚ) / (2 : ℕ) = _
    rw [factF_eq cOut, factF_eq j]; push_cast; ring
  rw [hfcj, hc2']
def termGM2_BDZ (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ) (j c1 c2 k1 k2 : ℕ) : FracZ :=
  let b10 := fb1 k1 0; let b11 := fb1 k1 1; let b12 := fb1 k1 2
  let b20 := fb2 k2 0; let b21 := fb2 k2 1; let b22 := fb2 k2 2
  let m110 := fm11 k1 0; let m111 := fm11 k1 1; let m112 := fm11 k1 2
  let m120 := fm12 k1 0; let m121 := fm12 k1 1; let m122 := fm12 k1 2
  let mp10 := fmp1 k1 0; let mp11 := fmp1 k1 1; let mp12 := fmp1 k1 2
  let m210 := fm21 k2 0; let m211 := fm21 k2 1; let m212 := fm21 k2 2
  let m220 := fm22 k2 0; let m221 := fm22 k2 1; let m222 := fm22 k2 2
  let mp20 := fmp2 k2 0; let mp21 := fmp2 k2 1; let mp22 := fmp2 k2 2
  let fj : FracZ := (Int.ofNat (factF j), 1)
  let fc12j : FracZ := (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1)
  let bothPart := fzMul fj
    (fzAdd (fzAdd (fzAdd (termXEZ j mp10 mp11 mp12 b20 b21 b22)
                         (termXEZ j b10 b11 b12 mp20 mp21 mp22))
                  (termXEZ j m110 m111 m112 m220 m221 m222))
           (termXEZ j m120 m121 m122 m210 m211 m212))
  let onePart := fzNeg
    (fzAdd (onePartAuxZ m110 m112 b20 b22 b10 b12 m210 m212 j c2)
           (onePartAuxZ m120 m122 b20 b22 b10 b12 m220 m222 j c1))
  let nonePart := fzMul fc12j (tensEZ (c1 + c2 + j + 2) b10 b20)
  fzAdd (fzAdd bothPart onePart) nonePart
theorem termGM2_eq_termGM2_BDZ {L1 L2 : LD}
    {fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ} {c1 c2 : ℕ}
    (hb1 : ∀ k w, w < 3 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm11 : ∀ k w, w < 3 → BDZRel (bdataM L1 c1 k w) (fm11 k w))
    (hm12 : ∀ k w, w < 3 → BDZRel (bdataM L1 c2 k w) (fm12 k w))
    (hmp1 : ∀ k w, w < 3 → BDZRel (bdataM2 L1 c1 c2 k w) (fmp1 k w))
    (hb2 : ∀ k w, w < 3 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm21 : ∀ k w, w < 3 → BDZRel (bdataM L2 c1 k w) (fm21 k w))
    (hm22 : ∀ k w, w < 3 → BDZRel (bdataM L2 c2 k w) (fm22 k w))
    (hmp2 : ∀ k w, w < 3 → BDZRel (bdataM2 L2 c1 c2 k w) (fmp2 k w))
    (j k1 k2 : ℕ) :
    termGM2 L1 L2 j c1 c2 k1 k2 =
      fzToQ (termGM2_BDZ fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2 k1 k2) := by
  have w0' : (0 : ℕ) < 3 := by decide
  have w1' : (1 : ℕ) < 3 := by decide
  have w2' : (2 : ℕ) < 3 := by decide
  unfold termGM2 termGM2_BDZ
  dsimp only
  simp only [fzToQ_add, fzToQ_neg, fzToQ_mul,
    ← termXE_eq_termXEZ j (hmp1 k1 0 w0') (hmp1 k1 1 w1') (hmp1 k1 2 w2') (hb2 k2 0 w0') (hb2 k2 1 w1') (hb2 k2 2 w2'),
    ← termXE_eq_termXEZ j (hb1 k1 0 w0') (hb1 k1 1 w1') (hb1 k1 2 w2') (hmp2 k2 0 w0') (hmp2 k2 1 w1') (hmp2 k2 2 w2'),
    ← termXE_eq_termXEZ j (hm11 k1 0 w0') (hm11 k1 1 w1') (hm11 k1 2 w2') (hm22 k2 0 w0') (hm22 k2 1 w1') (hm22 k2 2 w2'),
    ← termXE_eq_termXEZ j (hm12 k1 0 w0') (hm12 k1 1 w1') (hm12 k1 2 w2') (hm21 k2 0 w0') (hm21 k2 1 w1') (hm21 k2 2 w2'),
    ← onePartAux_eq_Z (hm11 k1 0 w0') (hm11 k1 2 w2') (hb2 k2 0 w0') (hb2 k2 2 w2')
        (hb1 k1 0 w0') (hb1 k1 2 w2') (hm21 k2 0 w0') (hm21 k2 2 w2') j c2,
    ← onePartAux_eq_Z (hm12 k1 0 w0') (hm12 k1 2 w2') (hb2 k2 0 w0') (hb2 k2 2 w2')
        (hb1 k1 0 w0') (hb1 k1 2 w2') (hm22 k2 0 w0') (hm22 k2 2 w2') j c1,
    ← tensE_eq_tensEZ (c1 + c2 + j + 2) (hb1 k1 0 w0') (hb2 k2 0 w0')]
  have hfj : fzToQ (Int.ofNat (factF j), 1) = ((Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change ((factF j : ℤ) : ℚ) / (1 : ℕ) = _; rw [factF_eq j]; push_cast; ring
  have hfc12j : fzToQ (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1) =
      ((Nat.factorial c1 * Nat.factorial c2 * Nat.factorial j : ℕ) : ℚ) := by
    unfold fzToQ; change (((factF c1 * factF c2 * factF j : ℕ) : ℤ) : ℚ) / (1 : ℕ) = _
    rw [factF_eq c1, factF_eq c2, factF_eq j]; push_cast; ring
  rw [hfj, hfc12j]
def detGM2_BDZ (deg1 deg2 : ℕ) (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ)
    (j c1 c2 : ℕ) : FracZ :=
  fzMul (1, Nat.mul (factF deg1) (factF deg2))
    (fzSumN (Nat.add deg1 1) fun k1 =>
      fzSumN (Nat.add deg2 1) fun k2 =>
        let sc : FracZ := (Int.mul (signZ (Nat.add k1 k2))
          (Int.ofNat (Nat.mul (Nat.choose deg1 k1) (Nat.choose deg2 k2))), 1)
        fzMul sc (termGM2_BDZ fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2 k1 k2))
theorem detGM2_eq_detGM2_BDZ {L1 L2 : LD} {deg1 deg2 : ℕ}
    {fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ} {c1 c2 : ℕ}
    (hd1 : L1.deg = deg1) (hd2 : L2.deg = deg2)
    (hb1 : ∀ k w, w < 3 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm11 : ∀ k w, w < 3 → BDZRel (bdataM L1 c1 k w) (fm11 k w))
    (hm12 : ∀ k w, w < 3 → BDZRel (bdataM L1 c2 k w) (fm12 k w))
    (hmp1 : ∀ k w, w < 3 → BDZRel (bdataM2 L1 c1 c2 k w) (fmp1 k w))
    (hb2 : ∀ k w, w < 3 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm21 : ∀ k w, w < 3 → BDZRel (bdataM L2 c1 k w) (fm21 k w))
    (hm22 : ∀ k w, w < 3 → BDZRel (bdataM L2 c2 k w) (fm22 k w))
    (hmp2 : ∀ k w, w < 3 → BDZRel (bdataM2 L2 c1 c2 k w) (fmp2 k w)) (j : ℕ) :
    detGM2 L1 L2 j c1 c2 =
      fzToQ (detGM2_BDZ deg1 deg2 fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2) := by
  unfold detGM2 detGM2_BDZ
  rw [hd1, hd2, fzToQ_mul, fzToQ_sumN]
  have hpref : (1 : ℚ) / ((Nat.factorial deg1 * Nat.factorial deg2 : ℕ) : ℚ) =
      fzToQ (1, Nat.mul (factF deg1) (factF deg2)) := by
    unfold fzToQ; change _ = (1 : ℚ) / ((factF deg1 * factF deg2 : ℕ) : ℚ)
    simp only [factF_eq]
  rw [hpref]; congr 1
  refine sumN_congr_mm fun k1 => ?_
  rw [fzToQ_sumN]
  refine sumN_congr_mm fun k2 => ?_
  rw [fzToQ_mul, ← termGM2_eq_termGM2_BDZ hb1 hm11 hm12 hmp1 hb2 hm21 hm22 hmp2 j k1 k2]
  congr 1
  unfold fzToQ
  change (-1 : ℚ) ^ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℚ) =
    ((signZ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℤ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
  rw [Int.cast_mul, signZ_cast]; push_cast; ring
def onePartAuxZ14 (u10 u12 b20 b22 b10 b12 u20 u22 : Poly14) (j cOut : ℕ) : FracZ :=
  let fcjZ : ℤ := Int.ofNat (Nat.mul (factF cOut) (factF j))
  let fcj : FracZ := (fcjZ, 1)
  let s1 := fzAdd (fzAdd (fzNeg (product14 (cOut + j + 1) u10 b20)) (product14 (cOut + j + 1) u12 b20))
                  (product14 (cOut + j + 1) u10 b22)
  let s2 := fzAdd (fzAdd (fzSub s1 (product14 (cOut + j + 1) b10 u20)) (product14 (cOut + j + 1) b12 u20))
                  (product14 (cOut + j + 1) b10 u22)
  let p1 := fzMul fcj s2
  let p2 := fzMul (Int.mul (Int.sub (Int.ofNat cOut) 1) fcjZ, 2)
    (fzAdd (product14 (cOut + j + 2) u10 b20) (product14 (cOut + j + 2) b10 u20))
  fzAdd p1 p2
def termGM2_BDZ14 (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → Poly14) (j c1 c2 : ℕ) : FracZ :=
  let b10 := fb1 0; let b11 := fb1 1; let b12 := fb1 2
  let b20 := fb2 0; let b21 := fb2 1; let b22 := fb2 2
  let m110 := fm11 0; let m111 := fm11 1; let m112 := fm11 2
  let m120 := fm12 0; let m121 := fm12 1; let m122 := fm12 2
  let mp10 := fmp1 0; let mp11 := fmp1 1; let mp12 := fmp1 2
  let m210 := fm21 0; let m211 := fm21 1; let m212 := fm21 2
  let m220 := fm22 0; let m221 := fm22 1; let m222 := fm22 2
  let mp20 := fmp2 0; let mp21 := fmp2 1; let mp22 := fmp2 2
  let fj : FracZ := (Int.ofNat (factF j), 1)
  let fc12j : FracZ := (Int.ofNat (Nat.mul (Nat.mul (factF c1) (factF c2)) (factF j)), 1)
  let bothPart := fzMul fj
    (fzAdd (fzAdd (fzAdd (termXEZ14 j mp10 mp11 mp12 b20 b21 b22)
                         (termXEZ14 j b10 b11 b12 mp20 mp21 mp22))
                  (termXEZ14 j m110 m111 m112 m220 m221 m222))
           (termXEZ14 j m120 m121 m122 m210 m211 m212))
  let onePart := fzNeg
    (fzAdd (onePartAuxZ14 m110 m112 b20 b22 b10 b12 m210 m212 j c2)
           (onePartAuxZ14 m120 m122 b20 b22 b10 b12 m220 m222 j c1))
  let nonePart := fzMul fc12j (product14 (c1 + c2 + j + 2) b10 b20)
  fzAdd (fzAdd bothPart onePart) nonePart

theorem termGM2_BDZ14_eq (d1 d2 : ℕ) (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ) (j c1 c2 : ℕ) :
    fzToQ (termGM2_BDZ14
      (family14 d1 fb1) (family14 d1 fm11) (family14 d1 fm12) (family14 d1 fmp1)
      (family14 d2 fb2) (family14 d2 fm21) (family14 d2 fm22) (family14 d2 fmp2) j c1 c2) =
      weighted14 d1 d2 (fun i j' => fzToQ (termGM2_BDZ fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2 i j')) := by
  simp only [termGM2_BDZ14, termGM2_BDZ, termXEZ14, termXEZ, onePartAuxZ14, onePartAuxZ,
    fzToQ_mul, fzToQ_add, fzToQ_sub, fzToQ_neg,
    product14_family, linAdd14, linSub14, linScale14, linNeg14]

def detGM2_BDZ14 (d1 d2 : ℕ) (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ) (j c1 c2 : ℕ) : FracZ :=
  fzMul (1, Nat.mul (factF d1) (factF d2)) (termGM2_BDZ14
      (family14 d1 fb1) (family14 d1 fm11) (family14 d1 fm12) (family14 d1 fmp1)
      (family14 d2 fb2) (family14 d2 fm21) (family14 d2 fm22) (family14 d2 fmp2) j c1 c2)

theorem detGM2_BDZ14_eq (d1 d2 : ℕ) (fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 : ℕ → ℕ → BDZ) (j c1 c2 : ℕ) :
    fzToQ (detGM2_BDZ14 d1 d2 fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2) =
      fzToQ (detGM2_BDZ d1 d2 fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2) := by
  unfold detGM2_BDZ14 detGM2_BDZ
  rw [fzToQ_mul, fzToQ_mul, termGM2_BDZ14_eq]
  exact congrArg (fun x => fzToQ (1, Nat.mul (factF d1) (factF d2)) * x)
    (total14 d1 d2 (termGM2_BDZ fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2))
def detGW2FastZ (w : List ℕ) (j c1 c2 : ℕ) : Option FracZ :=
  match w with
  | [] => some (detGM2Fast0Z j c1 c2)
  | [a] =>
    match jFastZOf a with
    | some jf => some (detGM2Fast1Z jf j c1 c2)
    | none =>
      match letter2ZOf a c1 c2 with
      | some (deg1, fb1, fm11, fm12, fmp1) =>
          some (detGM2_BDZ14 deg1 0 fb1 fm11 fm12 fmp1
            (fun _ => bdataZ_E) bdataMZ_zero bdataMZ_zero bdataMZ_zero j c1 c2)
      | none => none
  | [a, b] =>
    match jFastZOf a, jFastZOf b with
    | some jf1, some jf2 => some (detGM2Fast2Z jf1 jf2 j c1 c2)
    | _, _ =>
      match letter2ZOf a c1 c2, letter2ZOf b c1 c2 with
      | some (deg1, fb1, fm11, fm12, fmp1), some (deg2, fb2, fm21, fm22, fmp2) =>
          some (detGM2_BDZ14 deg1 deg2 fb1 fm11 fm12 fmp1 fb2 fm21 fm22 fmp2 j c1 c2)
      | _, _ => none
  | _ => none
theorem detGW2_eq_of_detGW2FastZ {w : List ℕ} {j c1 c2 : ℕ} {f : FracZ}
    (h : detGW2FastZ w j c1 c2 = some f) : detGW2 kq w j c1 c2 = fzToQ f := by
  match w with
  | [] =>
    injection h with hf; subst hf
    exact detGM2_eq_detGM2Fast0Z j c1 c2
  | [a] =>
    dsimp only [detGW2FastZ] at h
    cases hj : jFastZOf a with
    | some jf =>
      rw [hj] at h; injection h with hf; subst hf
      obtain ⟨ps, hld, hok⟩ := jFastZOf_sound hj
      change detGM2 (ldOf20 kq a) LD.E j c1 c2 = _
      rw [hld]; exact detGM2_eq_detGM2Fast1Z hok j c1 c2
    | none =>
      rw [hj] at h
      cases hl1 : letter2ZOf a c1 c2 with
      | none => rw [hl1] at h; cases h
      | some p =>
        rw [hl1] at h; rcases p with ⟨deg1, fb1, fm11, fm12, fmp1⟩; injection h with hf; subst hf
        obtain ⟨hd1, hb1, hm11, hm12, hmp1⟩ := letter2ZOf_sound hl1
        rw [detGM2_BDZ14_eq]
        exact detGM2_eq_detGM2_BDZ (L2 := LD.E) hd1 rfl hb1 hm11 hm12 hmp1
          bdzRel_E (bdzRelM_E c1) (bdzRelM_E c2) (bdzRelM2_E c1 c2) j
  | [a, b] =>
    dsimp only [detGW2FastZ] at h
    cases hj1 : jFastZOf a with
    | some jf1 =>
      rw [hj1] at h
      cases hj2 : jFastZOf b with
      | some jf2 =>
        rw [hj2] at h; injection h with hf; subst hf
        obtain ⟨ps1, hld1, hok1⟩ := jFastZOf_sound hj1
        obtain ⟨ps2, hld2, hok2⟩ := jFastZOf_sound hj2
        change detGM2 (ldOf20 kq a) (ldOf20 kq b) j c1 c2 = _
        rw [hld1, hld2]; exact detGM2_eq_detGM2Fast2Z hok1 hok2 j c1 c2
      | none =>
        rw [hj2] at h
        cases hl1 : letter2ZOf a c1 c2 with
        | none => rw [hl1] at h; cases h
        | some p1 =>
          rw [hl1] at h
          cases hl2 : letter2ZOf b c1 c2 with
          | none => rw [hl2] at h; cases h
          | some p2 =>
            rw [hl2] at h
            rcases p1 with ⟨deg1, fb1, fm11, fm12, fmp1⟩
            rcases p2 with ⟨deg2, fb2, fm21, fm22, fmp2⟩
            injection h with hf; subst hf
            obtain ⟨hd1, hb1, hm11, hm12, hmp1⟩ := letter2ZOf_sound hl1
            obtain ⟨hd2, hb2, hm21, hm22, hmp2⟩ := letter2ZOf_sound hl2
            rw [detGM2_BDZ14_eq]
            exact detGM2_eq_detGM2_BDZ hd1 hd2 hb1 hm11 hm12 hmp1 hb2 hm21 hm22 hmp2 j
    | none =>
      rw [hj1] at h
      cases hl1 : letter2ZOf a c1 c2 with
      | none => rw [hl1] at h; cases h
      | some p1 =>
        rw [hl1] at h
        cases hl2 : letter2ZOf b c1 c2 with
        | none => rw [hl2] at h; cases h
        | some p2 =>
          rw [hl2] at h
          rcases p1 with ⟨deg1, fb1, fm11, fm12, fmp1⟩
          rcases p2 with ⟨deg2, fb2, fm21, fm22, fmp2⟩
          injection h with hf; subst hf
          obtain ⟨hd1, hb1, hm11, hm12, hmp1⟩ := letter2ZOf_sound hl1
          obtain ⟨hd2, hb2, hm21, hm22, hmp2⟩ := letter2ZOf_sound hl2
          rw [detGM2_BDZ14_eq]
          exact detGM2_eq_detGM2_BDZ hd1 hd2 hb1 hm11 hm12 hmp1 hb2 hm21 hm22 hmp2 j
  | _ :: _ :: _ :: _ => cases h
end Distinct67.WPF.MarkedMixed
end Src_Marked2MixedSpecZ
section Src_MomDetSoundG2
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.WPF Distinct67.WPF.MD Distinct67.WPF.Raw
open Distinct67.WPF.MarkedMixed
theorem f12G_pow_eq (j c1 c2 : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    f12G (Polynomial.X ^ j) (Polynomial.X ^ c1) (Polynomial.X ^ c2) (1 / 2) a =
      (2 : ℝ) ^ j * ((c1.factorial : ℝ) * (c2.factorial : ℝ) * (j.factorial : ℝ)) * efun (c1 + c2 + j + 2) a := by
  unfold f12G
  rw [← integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ v in Ici (0 : ℝ), (Polynomial.X ^ c1).eval v *
      f1G (Polynomial.X ^ j) (Polynomial.X ^ c2) (1 / 2) (a + v) =
      ((2 : ℝ) ^ j * ((c2.factorial : ℝ) * (j.factorial : ℝ)) * ((c2 + j + 1).factorial : ℝ)⁻¹) *
        ∫ v in Ici (0 : ℝ), v ^ c1 * hp (c2 + j + 1) (v + a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    have hv0 : 0 ≤ v := hv
    rw [Polynomial.eval_pow, Polynomial.eval_X, f1G_pow_eq j c2 (add_nonneg ha hv0), efun, add_comm a v]
    ring
  rw [hcongr, int_pow_hp c1 (c2 + j + 1) ha, beta, efun, show c1 + (c2 + j + 1) + 1 = c1 + c2 + j + 2 by omega]
  have hf : ((c2 + j + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
def LamM2 {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (c1 c2 w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x *
    ((∑ i ∈ S, x i ^ c1) * (∑ i ∈ S, x i ^ c2) - ∑ i ∈ S, x i ^ (c1 + c2)) * φ (∑ i ∈ S, x i)
def BlockOKM2 (L : LD) (c1 c2 : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → LamM2 F S c1 c2 w φ = bval (bdataM2 L c1 c2 S.card w) φ) ∧
  (∀ k w s ρ, bdataM2 L c1 c2 k w = BD.r s ρ → PcsOK ρ) ∧
  (∀ k w s r1 r2, bdataM2 L c1 c2 k w ≠ BD.r2 s r1 r2)
structure LetterOKM2 (L : LD) (c1 c2 : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  ok1 : LetterOKM L c1 F
  ok2 : LetterOKM L c2 F
  blockM2 : BlockOKM2 L c1 c2 F
theorem blockOKM2_E (c1 c2 : ℕ) : BlockOKM2 LD.E c1 c2 (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w _ φ _ => ?_, fun k w s ρ h => by simp [bdataM2] at h,
    fun k w s r1 r2 h => by simp [bdataM2] at h⟩
  have hS : S = ∅ := Subsingleton.elim _ _
  subst hS
  simp [LamM2, bdataM2, bval]
theorem letterOKM2_E (c1 c2 : ℕ) : LetterOKM2 LD.E c1 c2 (fun _ : Fin 0 → ℝ => (1 : ℝ)) :=
  ⟨letterOKM_E c1, letterOKM_E c2, blockOKM2_E c1 c2⟩
theorem blockOKM2_J (ps : List (ℚ × List ℚ)) (c1 c2 : ℕ) (σ : ℝ → ℝ) :
    BlockOKM2 (LD.J ps) c1 c2 (fun u : Fin 1 → ℝ => σ (u 0)) := by
  refine ⟨fun S w _ φ _ => ?_, fun k w s ρ h => by simp [bdataM2] at h,
    fun k w s r1 r2 h => by simp [bdataM2] at h⟩
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · simp [LamM2, bdataM2, bval]
  · have hSu : S = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := hne
      rwa [Subsingleton.elim i j]
    subst hSu
    simp only [LamM2, Fin.sum_univ_one, ← pow_add, sub_self, mul_zero, zero_mul, integral_zero,
      bdataM2, bval, Rat.cast_zero]
theorem lamM2_congr_card {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (fun i => u (π i)) = F u) (S T : Finset (Fin n))
    (h : S.card = T.card) (c1 c2 w : ℕ) (φ : ℝ → ℝ) : LamM2 F S c1 c2 w φ = LamM2 F T c1 c2 w φ := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq S T h
  unfold LamM2
  rw [← setIntegral_Ici_perm (fun x => F x * wS T w x *
    ((∑ i ∈ T, x i ^ c1) * (∑ i ∈ T, x i ^ c2) - ∑ i ∈ T, x i ^ (c1 + c2)) * φ (∑ i ∈ T, x i)) π.symm]
  congr 1; funext u
  simp only
  rw [hF, sum_perm_set hπ u, sum_perm_set hπ (fun i => u i ^ c1),
    sum_perm_set hπ (fun i => u i ^ c2), sum_perm_set hπ (fun i => u i ^ (c1 + c2))]
  congr 3
  unfold wS
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ 2)]
theorem sum_distinct_pairs_eq {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℝ) :
    (∑ i ∈ S, f i) * (∑ j ∈ S, g j) - ∑ i ∈ S, f i * g i =
      ∑ p ∈ S.offDiag, f p.1 * g p.2 := by
  have h1 : (∑ i ∈ S, f i) * (∑ j ∈ S, g j) = ∑ p ∈ S ×ˢ S, f p.1 * g p.2 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h2 : ∑ p ∈ S ×ˢ S, f p.1 * g p.2 =
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), f p.1 * g p.2) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2), f p.1 * g p.2) :=
    (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 ≠ p.2) (fun p => f p.1 * g p.2)).symm
  have hoff : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) = S.offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2), f p.1 * g p.2 = ∑ i ∈ S, f i * g i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ h
      have e1 : p₁.1 = p₁.2 := not_ne_iff.mp (Finset.mem_filter.mp hp₁).2
      have e2 : p₂.1 = p₂.2 := not_ne_iff.mp (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (e1.symm.trans (h.trans e2))
    · intro i hi; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, not_not.mpr rfl⟩, rfl⟩
    · intro p hp; have e : p.1 = p.2 := not_ne_iff.mp (Finset.mem_filter.mp hp).2; rw [e]
  rw [h1, h2, hoff, hdiag, add_sub_cancel_right]
theorem lamM2_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m c1 c2 w : ℕ) (hw : w < 3) (φ : ℝ → ℝ) (hφ : Adm φ) :
    LamM2 (simF κ) (Tk k m) c1 c2 w φ = bval (bdataM2 (LD.A (k + m) κ) c1 c2 k w) φ := by
  cases k with
  | zero =>
    have hTk : Tk 0 m = ∅ := by ext i; simp [Tk]
    simp [LamM2, hTk, bdataM2, bval]
  | succ k' =>
    cases k' with
    | zero =>
      have hcard : (Tk 1 m).card = 1 := card_Tk 1 m
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      simp only [LamM2, ha, Finset.sum_singleton, ← pow_add, sub_self, mul_zero, zero_mul,
        integral_zero, bdataM2, bval, Rat.cast_zero]
    | succ k'' =>
      set k := k'' + 2
      obtain ⟨Cφ, hCφ⟩ := hφ.bdd
      obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
        (pe_continuous κ).continuousOn
      have hInt : IntegrableOn (fun x : Fin (k + m) → ℝ =>
          simF κ x * wS (Tk k m) w x *
            ((∑ i ∈ Tk k m, x i ^ c1) * (∑ i ∈ Tk k m, x i ^ c2) - ∑ i ∈ Tk k m, x i ^ (c1 + c2)) *
            φ (∑ i ∈ Tk k m, x i)) (Ici 0) := by
        have hmS : Measurable (fun x : Fin (k + m) → ℝ =>
            (∑ i ∈ Tk k m, x i ^ c1) * (∑ i ∈ Tk k m, x i ^ c2) - ∑ i ∈ Tk k m, x i ^ (c1 + c2)) := by fun_prop
        refine intOn_Ici_box (C := |Mκ| * 4 * ((k : ℝ) * (k : ℝ) + (k : ℝ)) * |Cφ|) (R := 1 / 2)
          ((((simF_measurable κ _).mul (wS_measurable _ w)).mul hmS).mul (hφ.meas.comp (by fun_prop)))
          (fun x hx => ?_) (fun x _ hne i => ?_)
        · by_cases h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2
          · have hsim : simF κ x = pe κ (∑ i, x i) := ite_eq_left_iff.mpr fun hc => absurd h hc
            rw [hsim, abs_mul, abs_mul, abs_mul]
            have h1 := hMκ (∑ i, x i) ⟨sum_Ici_nonneg hx, h.2⟩; rw [Real.norm_eq_abs] at h1
            have h2 := wS_abs_le (Tk k m) w hx (by linarith [h.2])
            have hpow : ∀ c : ℕ, |∑ i ∈ Tk k m, x i ^ c| ≤ (k : ℝ) := fun c => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (h.1 i) c)]
              calc ∑ i ∈ Tk k m, x i ^ c ≤ ∑ _i ∈ Tk k m, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
                    pow_le_one₀ (h.1 i) ((Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans (by linarith [h.2]))
                _ = ((Tk k m).card : ℝ) := by simp
                _ = (k : ℝ) := by rw [card_Tk]
            have h3 : |(∑ i ∈ Tk k m, x i ^ c1) * (∑ i ∈ Tk k m, x i ^ c2) - ∑ i ∈ Tk k m, x i ^ (c1 + c2)|
                ≤ (k : ℝ) * (k : ℝ) + (k : ℝ) := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul]
              exact add_le_add (mul_le_mul (hpow c1) (hpow c2) (abs_nonneg _) (by positivity)) (hpow (c1 + c2))
            have h4 := hCφ _ (sum_nonneg_of_Ici hx (Tk k m))
            exact mul_le_mul
              (mul_le_mul (mul_le_mul (h1.trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
                h3 (abs_nonneg _) (by positivity))
              (h4.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
          · simp only [simF, h, ↓reduceIte, zero_mul, abs_zero]; positivity
        · have h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 := by
            by_contra h; exact hne (by simp only [simF, h, ↓reduceIte, zero_mul])
          have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
          linarith [h.2]
      rw [LamM2, setIntegral_Ici_append _ hInt]
      have hin : ∀ y ∈ Ici (0 : Fin k → ℝ), ∫ z in Ici (0 : Fin m → ℝ),
          simF κ (Fin.append y z) * wS (Tk k m) w (Fin.append y z) *
            ((∑ i ∈ Tk k m, (Fin.append y z) i ^ c1) * (∑ i ∈ Tk k m, (Fin.append y z) i ^ c2) -
              ∑ i ∈ Tk k m, (Fin.append y z) i ^ (c1 + c2)) *
            φ (∑ i ∈ Tk k m, Fin.append y z i) =
          ((∑ i : Fin k, y i ^ c1) * (∑ i : Fin k, y i ^ c2) - ∑ i : Fin k, y i ^ (c1 + c2)) *
            (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) := by
        intro y hy
        rw [Psi, ← mul_assoc, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
        have hyz := (append_mem_Ici y z).mpr ⟨hy, hz⟩
        have hpos : ∀ i, 0 ≤ Fin.append y z i := (mem_Ici_iff _).mp hyz
        rw [sum_Tk k m (fun i => Fin.append y z i ^ c1),
          sum_Tk k m (fun i => Fin.append y z i ^ c2),
          sum_Tk k m (fun i => Fin.append y z i ^ (c1 + c2)),
          sum_Tk k m (fun i => Fin.append y z i)]
        simp only [Fin.append_left]
        have hw' : wS (Tk k m) w (Fin.append y z) = wS (∅ : Finset (Fin m)) w z := by
          unfold wS
          rw [sum_Tk_compl, sum_Tk_compl k m (fun i => Fin.append y z i ^ 2), Finset.compl_empty]
          simp [Fin.append_right]
        have hF : simF κ (Fin.append y z) = kfun κ (∑ i, y i) (∑ i, z i) := by
          unfold simF kfun
          rw [sum_append]
          simp [hpos]
        rw [hw', hF]; ring
      rw [setIntegral_congr_fun measurableSet_Ici hin]
      have hPsi : ∀ s, 0 ≤ s → Psi κ m w s = if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0 := by
        intro s hs
        split_ifs with h
        · exact Psi_eq κ hκ m w hw hs h
        · exact Psi_zero_of_gt κ m w (not_le.mp h)
      obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
        (pe_continuous (simpPsi κ m w)).continuousOn
      set G : ℝ → ℝ := fun s => if 0 ≤ s then φ s * (if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0) else 0 with hG
      have hGm : Measurable G :=
        Measurable.ite measurableSet_Ici (hφ.meas.mul (Measurable.ite measurableSet_Iic
          (pe_continuous _).measurable measurable_const)) measurable_const
      have hGb : ∃ C, ∀ y, |G y| ≤ C := by
        refine ⟨|Cφ| * |Mp|, fun y => ?_⟩
        simp only [hG]
        split_ifs with h1 h2
        · rw [abs_mul]
          have := hMp y ⟨h1, h2⟩; rw [Real.norm_eq_abs] at this
          exact mul_le_mul ((hCφ y h1).trans (le_abs_self _)) (this.trans (le_abs_self _))
            (abs_nonneg _) (abs_nonneg _)
        · simp; positivity
        · simp; positivity
      have hGs : ∃ R, ∀ y, R < y → G y = 0 := ⟨1 / 2, fun y hy => by
        have h0 : (0 : ℝ) ≤ y := by linarith
        have h1 : ¬ y ≤ 1 / 2 := not_le.mpr hy
        simp only [hG, h0, h1, ↓reduceIte, mul_zero]⟩
      have htermInt : ∀ p : Fin k × Fin k,
          IntegrableOn (fun y : Fin k → ℝ => (y p.1 ^ c1 * y p.2 ^ c2) * G (∑ j, y j)) (Ici 0) := by
        intro p
        obtain ⟨CG, hCG⟩ := hGb
        refine intOn_Ici_box (C := |CG|) (R := 1 / 2)
          ((((measurable_pi_apply p.1).pow_const c1).mul ((measurable_pi_apply p.2).pow_const c2)).mul
            (hGm.comp (by fun_prop))) (fun y hy => ?_) (fun y hy hne j => ?_)
        · by_cases hs : ∑ j, y j ≤ 1 / 2
          · have hy1 : 0 ≤ y p.1 := (mem_Ici_iff y).mp hy p.1
            have hy2 : 0 ≤ y p.2 := (mem_Ici_iff y).mp hy p.2
            have hle1 : y p.1 ≤ 1 := (Finset.single_le_sum (fun j _ => (mem_Ici_iff y).mp hy j)
              (Finset.mem_univ p.1)).trans (by linarith)
            have hle2 : y p.2 ≤ 1 := (Finset.single_le_sum (fun j _ => (mem_Ici_iff y).mp hy j)
              (Finset.mem_univ p.2)).trans (by linarith)
            have hprod_le : y p.1 ^ c1 * y p.2 ^ c2 ≤ 1 :=
              mul_le_one₀ (pow_le_one₀ hy1 hle1) (pow_nonneg hy2 c2) (pow_le_one₀ hy2 hle2)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hy1 c1) (pow_nonneg hy2 c2))]
            calc (y p.1 ^ c1 * y p.2 ^ c2) * |G (∑ j, y j)|
                ≤ (y p.1 ^ c1 * y p.2 ^ c2) * |CG| :=
                  mul_le_mul_of_nonneg_left ((hCG _).trans (le_abs_self _))
                    (mul_nonneg (pow_nonneg hy1 c1) (pow_nonneg hy2 c2))
              _ ≤ 1 * |CG| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg CG)
              _ = |CG| := one_mul _
          · have hG0 : G (∑ j, y j) = 0 := by
              simp only [hG, sum_Ici_nonneg hy, hs, ↓reduceIte, mul_zero]
            rw [hG0, mul_zero, abs_zero]; exact abs_nonneg _
        · have hs : ∑ l, y l ≤ 1 / 2 := by
            by_contra h
            exact hne (by simp only [hG, sum_Ici_nonneg hy, h, ↓reduceIte, mul_zero])
          exact (Finset.single_le_sum (fun l _ => (mem_Ici_iff y).mp hy l) (Finset.mem_univ j)).trans hs
      have hDir : ∀ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∫ y in Ici (0 : Fin k → ℝ), (y p.1 ^ c1 * y p.2 ^ c2) * G (∑ j, y j) =
            ((c1.factorial : ℝ) * (c2.factorial : ℝ)) / ((c1 + c2 + k'' + 1).factorial : ℝ) *
              ∫ s in Ici (0 : ℝ), s ^ (c1 + c2 + k'' + 1) * G s := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        let α : Fin k → ℕ := fun j => if j = p.1 then c1 else if j = p.2 then c2 else 0
        have hD := Raw.dirichlet_sum (k'' + 1) α G hGm hGb hGs
        have hprod_y : ∀ y : Fin k → ℝ, ∏ j : Fin k, y j ^ α j = y p.1 ^ c1 * y p.2 ^ c2 := fun y => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
              ← Finset.mul_prod_erase (Finset.univ.erase p.1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
          have h1 : α p.1 = c1 := if_pos rfl
          have h2 : α p.2 = c2 := by simp [α, hne.symm]
          have hrest : ∏ j ∈ (Finset.univ.erase p.1).erase p.2, y j ^ α j = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hj2 : j ≠ p.2 := (Finset.mem_erase.mp hj).1
            have hj1 : j ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [α, hj1, hj2]
          rw [h1, h2, hrest, mul_one]
        have hfac : ∏ j : Fin k, ((α j).factorial : ℝ) = (c1.factorial : ℝ) * (c2.factorial : ℝ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
              ← Finset.mul_prod_erase (Finset.univ.erase p.1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
          have h1 : α p.1 = c1 := if_pos rfl
          have h2 : α p.2 = c2 := by simp [α, hne.symm]
          have hrest : ∏ j ∈ (Finset.univ.erase p.1).erase p.2, ((α j).factorial : ℝ) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hj2 : j ≠ p.2 := (Finset.mem_erase.mp hj).1
            have hj1 : j ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [α, hj1, hj2]
          rw [h1, h2, hrest, mul_one]
        have hsum_α : ∑ j : Fin k, α j = c1 + c2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1),
              ← Finset.add_sum_erase (Finset.univ.erase p.1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
          have h1 : α p.1 = c1 := if_pos rfl
          have h2 : α p.2 = c2 := by simp [α, hne.symm]
          have hrest : ∑ j ∈ (Finset.univ.erase p.1).erase p.2, α j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj2 : j ≠ p.2 := (Finset.mem_erase.mp hj).1
            have hj1 : j ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [α, hj1, hj2]
          rw [h1, h2, hrest, add_zero]
        have hD' : ∫ y in Ici (0 : Fin k → ℝ), (∏ j : Fin k, y j ^ α j) * G (∑ j : Fin k, y j) =
            (∏ j : Fin k, ((α j).factorial : ℝ)) / (((∑ j : Fin k, α j) + (k'' + 1)).factorial : ℝ) *
              ∫ s in Ici (0 : ℝ), s ^ ((∑ j : Fin k, α j) + (k'' + 1)) * G s := hD
        simp_rw [hprod_y] at hD'
        rw [hfac, hsum_α, ← add_assoc] at hD'
        exact hD'
      have hcard_off : (Finset.univ : Finset (Fin k)).offDiag.card = (k'' + 2) * (k'' + 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        change (k'' + 2) * (k'' + 2) - (k'' + 2) = (k'' + 2) * (k'' + 1)
        rw [show k'' + 2 = (k'' + 1) + 1 by omega, Nat.mul_succ, Nat.add_sub_cancel]
      have houter : ∫ y in Ici (0 : Fin k → ℝ),
          ((∑ i : Fin k, y i ^ c1) * (∑ i : Fin k, y i ^ c2) - ∑ i : Fin k, y i ^ (c1 + c2)) *
            (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) =
          (((k'' + 2) * (k'' + 1) * c1.factorial * c2.factorial : ℕ) : ℝ) /
            ((c1 + c2 + k'' + 1).factorial : ℝ) *
            ∫ s in Ici (0 : ℝ), s ^ (c1 + c2 + k'' + 1) * G s := by
        rw [setIntegral_congr_fun measurableSet_Ici
          (g := fun y => ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, (y p.1 ^ c1 * y p.2 ^ c2) * G (∑ j, y j))
          (fun y hy => by
            have hdp : (∑ i : Fin k, y i ^ c1) * (∑ i : Fin k, y i ^ c2) - ∑ i : Fin k, y i ^ (c1 + c2) =
                ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, y p.1 ^ c1 * y p.2 ^ c2 := by
              have h := sum_distinct_pairs_eq (Finset.univ : Finset (Fin k)) (fun i => y i ^ c1) (fun i => y i ^ c2)
              simpa only [← pow_add] using h
            rw [hdp, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [hG, sum_Ici_nonneg hy, ↓reduceIte]
            rw [hPsi _ (sum_Ici_nonneg hy)]),
          integral_finsetSum _ fun p _ => htermInt p]
        rw [Finset.sum_congr rfl fun p hp => hDir p hp, Finset.sum_const, hcard_off, nsmul_eq_mul]
        push_cast; ring
      rw [houter]
      show _ = ((1 : ℚ) : ℝ) * ∫ t in Ici 0,
        pf [(1 / 2, pmul (pmono (c1 + c2 + k'' + 1)
          ((((k'' + 2) * (k'' + 1) * Nat.factorial c1 * Nat.factorial c2 : ℕ) : ℚ) /
            ((Nat.factorial (c1 + c2 + k'' + 1) : ℕ) : ℚ)))
          (simpPsi κ (k'' + 2 + m - (k'' + 2)) w))] t * φ t
      rw [show k'' + 2 + m - (k'' + 2) = m by omega, Rat.cast_one, one_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
      have hs0 : (0 : ℝ) ≤ s := hs
      simp only [hG, hs0, ↓reduceIte, pf_cons, pf_nil, add_zero, MD.pc]
      by_cases h : s ≤ 1 / 2
      · have hq : s ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
        simp only [h, hq, and_self, ↓reduceIte, pe_pmul, pe_pmono]
        push_cast; ring
      · simp only [h, ↓reduceIte, hφ.supp s (not_le.mp h)]
        ring
theorem blockOKM2_A (κ : List ℚ) (hκ : κ.length ≤ 2) (n c1 c2 : ℕ) :
    BlockOKM2 (LD.A n κ) c1 c2 (simF κ (n := n)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => ?_⟩
  · have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    set k := S.card
    have key : ∀ (n' : ℕ) (hn : n' = k + m) (S' : Finset (Fin n')), S'.card = k →
        LamM2 (simF κ) S' c1 c2 w φ = bval (bdataM2 (LD.A n' κ) c1 c2 k w) φ := by
      intro n' hn S' hS'
      subst hn
      rw [lamM2_congr_card (simF κ) (simF_perm κ) S' (Tk k m) (by rw [hS', card_Tk]),
        lamM2_Tk κ hκ k m c1 c2 w hw φ hφ]
    exact key n hm S rfl
  · cases k with
    | zero => simp [bdataM2] at h
    | succ k' =>
      cases k' with
      | zero => simp [bdataM2] at h
      | succ k'' =>
        simp only [bdataM2, BD.r.injEq] at h
        rw [← h.2]
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]; norm_num
  · cases k with
    | zero => simp [bdataM2] at h
    | succ k' => cases k' <;> simp [bdataM2] at h
theorem DdG2_perm (P κ₁ κ₂ : Polynomial ℝ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    DdG2 P κ₁ κ₂ θ r (fun i => u (π i)) = DdG2 P κ₁ κ₂ θ r u := by
  unfold DdG2 mark2S
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j; simp only [Finset.mem_compl, Finset.mem_map_equiv]
  simp only [XS, hc, Finset.card_map, Finset.sum_map]
  rfl
theorem intOn_mul_DdG2 {P κ₁ κ₂ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * DdG2 P κ₁ κ₂ θ r u) (Ici 0) := by
  have hD := DdG2_continuousOn (κ₁ := κ₁) (κ₂ := κ₂) hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
    (hD.mono Icc_subset_Ici_self)
  refine integrableOn_Ici_of_bdd (C := C * M) (R := R)
    (hH.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) (fun x hx => ?_)
    (fun x hx => hR x (left_ne_zero_of_mul hx))
  have hxB : x ∈ Icc (0 : Fin r → ℝ) (fun _ => R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  have h1 := hM x hxB
  rw [Real.norm_eq_abs] at h1
  rw [abs_mul]
  exact mul_le_mul (hC x) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC x))
theorem DeltaG2_conc {P κ₁ κ₂ : Polynomial ℝ} {θ : ℝ} {K : Kern} {n : ℕ} (hK : Conc K n) :
    DeltaG2 P κ₁ κ₂ θ 1 K = (n.factorial : ℝ)⁻¹ * ∫ u in Ici (0 : Fin n → ℝ), K.f n u * DdG2 P κ₁ κ₂ θ n u := by
  unfold DeltaG2
  rw [tsum_eq_single n]
  · simp [Kern.dilate_one]
  · intro r hr
    simp [Kern.dilate_one, hK r hr]
theorem deltaG2_single_mul {P κ₁ κ₂ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    DeltaG2 P κ₁ κ₂ θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ *
        ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG2 P κ₁ κ₂ θ (n1 + n2) u := by
  rw [DeltaG2_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG2 P κ₁ κ₂ θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG2 P κ₁ κ₂ θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      simp only [h1, ↓reduceIte]
      rw [← setIntegral_Ici_perm (fun u => gF F1 F2 u * DdG2 P κ₁ κ₂ θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, h2, ↓reduceDIte, permS_left, permS_right, DdG2_perm]
    · simp [h1]
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG2 P κ₁ κ₂ θ (n1 + n2) u) (Ici 0) := by
    intro S
    by_cases h1 : S.card = n1
    · by_cases h2 : Sᶜ.card = n2
      · simp only [h1, h2, ↓reduceDIte]
        refine intOn_mul_DdG2 (κ₁ := κ₁) (κ₂ := κ₂) hP0 hθ
          ((hm1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
            (hm2.comp (Measurable.of_eval fun i => measurable_pi_apply _)))
          (C := C1 * C2) (R := R)
          (fun u => by rw [abs_mul]; exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC1 0)))
          (fun u hu i => ?_)
        have hA := hR1 _ (left_ne_zero_of_mul hu)
        have hB := hR2 _ (right_ne_zero_of_mul hu)
        by_cases hi : i ∈ S
        · obtain ⟨a, ha⟩ : ∃ a, S.orderEmbOfFin rfl a = i := by
            have : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this
          have := hA (Fin.cast h1 a); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [ha] at this
        · obtain ⟨b, hb⟩ : ∃ b, Sᶜ.orderEmbOfFin rfl b = i := by
            have : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hi
            exact this
          have := hB (Fin.cast h2 b); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [hb] at this
      · simp only [h2, ↓reduceDIte, mul_zero, zero_mul]; exact integrableOn_zero
    · simp only [h1, ↓reduceDIte, zero_mul]; exact integrableOn_zero
  rw [integral_finsetSum _ fun S _ => hint S, Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((Finset.univ : Finset (Finset (Fin (n1 + n2)))).filter fun S => S.card = n1).card =
      (n1 + n2).choose n1 := by
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcount, ← mul_assoc, Nat.choose_symm_add]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial n1 n2
  have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (n2.factorial : ℝ) ≠ 0 := by positivity
  have hf : ((n1 + n2).factorial : ℝ) ≠ 0 := by positivity
  have hc : (((n1 + n2).choose n2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← h]; push_cast
  field_simp
def tmM2_1 (m c1 c2 : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  (wS S1 w1 x * ((∑ i ∈ S1, x i ^ c1) * (∑ i ∈ S1, x i ^ c2) - ∑ i ∈ S1, x i ^ (c1 + c2))) *
    (wS S2 w2 y * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM2_2 (m c1 c2 : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  wS S1 w1 x *
    ((wS S2 w2 y * ((∑ i ∈ S2, y i ^ c1) * (∑ i ∈ S2, y i ^ c2) - ∑ i ∈ S2, y i ^ (c1 + c2))) *
      efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM12 (m c1 c2 : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  (wS S1 w1 x * ∑ i ∈ S1, x i ^ c1) *
    ((wS S2 w2 y * ∑ i ∈ S2, y i ^ c2) * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
theorem intOn_tmM2_1 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c1 c2 : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM2_1 m c1 c2 S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * ((4 * ((n1 : ℝ) * n1 + n1)) * (4 * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      ((((wS_measurable S1 w1).comp hmx).mul (by fun_prop)).mul
        (((wS_measurable S2 w2).comp hmy).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : ∀ c, |∑ i ∈ S1, xu u i ^ c| ≤ (n1 : ℝ) := fun c => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hx.1 i) c)]
        calc ∑ i ∈ S1, xu u i ^ c ≤ ∑ _i ∈ S1, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hx.1 i) (h1.coord hF.1 i).2
          _ = (S1.card : ℝ) := by simp
          _ ≤ (n1 : ℝ) := by exact_mod_cast (show S1.card ≤ n1 by simpa using Finset.card_le_univ S1)
      have hsc2 : |(∑ i ∈ S1, xu u i ^ c1) * (∑ i ∈ S1, xu u i ^ c2) - ∑ i ∈ S1, xu u i ^ (c1 + c2)|
          ≤ (n1 : ℝ) * n1 + n1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        exact add_le_add (mul_le_mul (hsc c1) (hsc c2) (abs_nonneg _) (by positivity)) (hsc (c1 + c2))
      rw [gF_eq, tmM2_1, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) hsc2 (abs_nonneg _) (by norm_num))
          (mul_le_mul (wS_abs_le S2 w2 hyI hy.2)
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by norm_num)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM2_2 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c1 c2 : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM2_2 m c1 c2 S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * ((4 * ((n2 : ℝ) * n2 + n2)) * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      (((wS_measurable S1 w1).comp hmx).mul
        ((((wS_measurable S2 w2).comp hmy).mul (by fun_prop)).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : ∀ c, |∑ i ∈ S2, yu u i ^ c| ≤ (n2 : ℝ) := fun c => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hy.1 i) c)]
        calc ∑ i ∈ S2, yu u i ^ c ≤ ∑ _i ∈ S2, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hy.1 i) (h2.coord hF.2 i).2
          _ = (S2.card : ℝ) := by simp
          _ ≤ (n2 : ℝ) := by exact_mod_cast (show S2.card ≤ n2 by simpa using Finset.card_le_univ S2)
      have hsc2 : |(∑ i ∈ S2, yu u i ^ c1) * (∑ i ∈ S2, yu u i ^ c2) - ∑ i ∈ S2, yu u i ^ (c1 + c2)|
          ≤ (n2 : ℝ) * n2 + n2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        exact add_le_add (mul_le_mul (hsc c1) (hsc c2) (abs_nonneg _) (by positivity)) (hsc (c1 + c2))
      rw [gF_eq, tmM2_2, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (wS_abs_le S1 w1 hxI hx.2)
          (mul_le_mul (mul_le_mul (wS_abs_le S2 w2 hyI hy.2) hsc2 (abs_nonneg _) (by norm_num))
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM12 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c1 c2 : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM12 m c1 c2 S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * ((4 * (n1 : ℝ)) * ((4 * (n2 : ℝ)) * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      ((((wS_measurable S1 w1).comp hmx).mul (by fun_prop)).mul
        ((((wS_measurable S2 w2).comp hmy).mul (by fun_prop)).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc1 : |∑ i ∈ S1, xu u i ^ c1| ≤ (n1 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hx.1 i) c1)]
        calc ∑ i ∈ S1, xu u i ^ c1 ≤ ∑ _i ∈ S1, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hx.1 i) (h1.coord hF.1 i).2
          _ = (S1.card : ℝ) := by simp
          _ ≤ (n1 : ℝ) := by exact_mod_cast (show S1.card ≤ n1 by simpa using Finset.card_le_univ S1)
      have hsc2 : |∑ i ∈ S2, yu u i ^ c2| ≤ (n2 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hy.1 i) c2)]
        calc ∑ i ∈ S2, yu u i ^ c2 ≤ ∑ _i ∈ S2, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hy.1 i) (h2.coord hF.2 i).2
          _ = (S2.card : ℝ) := by simp
          _ ≤ (n2 : ℝ) := by exact_mod_cast (show S2.card ≤ n2 by simpa using Finset.card_le_univ S2)
      rw [gF_eq, tmM12, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) hsc1 (abs_nonneg _) (by norm_num))
          (mul_le_mul (mul_le_mul (wS_abs_le S2 w2 hyI hy.2) hsc2 (abs_nonneg _) (by norm_num))
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by positivity)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem pair_termE_M2_1 {L1 L2 : LD} {n1 n2 c1 c2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM2 L1 c1 c2 F1) (h2 : LetterOKM2 L2 c1 c2 F2) (m : ℕ) (S1 : Finset (Fin n1))
    (S2 : Finset (Fin n2)) (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM2_1 m c1 c2 S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdataM2 L1 c1 c2 S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM2_1 h1.ok1.ok h2.ok1.ok m c1 c2 S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM2_1 m c1 c2 S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * ((∑ i ∈ S1, x i ^ c1) * (∑ i ∈ S1, x i ^ c2) - ∑ i ∈ S1, x i ^ (c1 + c2)) *
        inner2E (bdata L2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM2_1]
    rw [← bval_shiftE _ (h2.ok1.ok.bd _ _) (bdata_noR2 h2.ok1.noJ2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.ok1.ok.block.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.blockM2.2.1 _ _) (h1.blockM2.2.2 _ _) (h2.ok1.ok.bd _ _) (bdata_noR2 h2.ok1.noJ2 _ _),
    ← h1.blockM2.1 S1 w1 hw1 _ (adm_inner2E _ (h2.ok1.ok.bd _ _) (bdata_noR2 h2.ok1.noJ2 _ _) m), LamM2]
theorem pair_termE_M2_2 {L1 L2 : LD} {n1 n2 c1 c2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM2 L1 c1 c2 F1) (h2 : LetterOKM2 L2 c1 c2 F2) (m : ℕ) (S1 : Finset (Fin n1))
    (S2 : Finset (Fin n2)) (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM2_2 m c1 c2 S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdata L1 S1.card w1) (bdataM2 L2 c1 c2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM2_2 h1.ok1.ok h2.ok1.ok m c1 c2 S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM2_2 m c1 c2 S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * inner2E (bdataM2 L2 c1 c2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM2_2]
    rw [← bval_shiftE _ (h2.blockM2.2.1 _ _) (h2.blockM2.2.2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.blockM2.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), LamM2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.ok1.ok.bd _ _) (bdata_noR2 h1.ok1.noJ2 _ _) (h2.blockM2.2.1 _ _) (h2.blockM2.2.2 _ _),
    ← h1.ok1.ok.block.1 S1 w1 hw1 _ (adm_inner2E _ (h2.blockM2.2.1 _ _) (h2.blockM2.2.2 _ _) m), Lam]
theorem pair_termE_M12 {L1 L2 : LD} {n1 n2 c1 c2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c1 F1) (h2 : LetterOKM L2 c2 F2) (m : ℕ) (S1 : Finset (Fin n1))
    (S2 : Finset (Fin n2)) (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM12 m c1 c2 S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdataM L1 c1 S1.card w1) (bdataM L2 c2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM12 h1.ok h2.ok m c1 c2 S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM12 m c1 c2 S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * (∑ i ∈ S1, x i ^ c1) * inner2E (bdataM L2 c2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM12]
    rw [← bval_shiftE _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.blockM.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), LamM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.blockM.2.1 _ _) (h1.blockM.2.2 _ _) (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _),
    ← h1.blockM.1 S1 w1 hw1 _ (adm_inner2E _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m), LamM]
def xeComb (j : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  f j 1 0 + f j 0 1 - 1 / 2 * f j 0 0 + f j 2 2 + f (j + 1) 0 0 - f (j + 1) 2 0 - f (j + 1) 0 2
def oneComb (j cOut : ℕ) (f1 f2 : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  let fcj : ℝ := (cOut.factorial : ℝ) * (j.factorial : ℝ)
  fcj * (-f1 (cOut + j + 1) 0 0 + f1 (cOut + j + 1) 2 0 + f1 (cOut + j + 1) 0 2
         - f2 (cOut + j + 1) 0 0 + f2 (cOut + j + 1) 2 0 + f2 (cOut + j + 1) 0 2) +
  (((cOut : ℝ) - 1) / 2 * fcj) * (f1 (cOut + j + 2) 0 0 + f2 (cOut + j + 2) 0 0)
def TGM2 (j c1 c2 : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  let fj : ℝ := (j.factorial : ℝ)
  let fc12j : ℝ := (c1.factorial : ℝ) * (c2.factorial : ℝ) * (j.factorial : ℝ)
  fj * (xeComb j (fun m w1 w2 => tmM2_1 m c1 c2 S1 S2 x y w1 w2) +
        xeComb j (fun m w1 w2 => tmM2_2 m c1 c2 S1 S2 x y w1 w2) +
        xeComb j (fun m w1 w2 => tmM12 m c1 c2 S1 S2 x y w1 w2) +
        xeComb j (fun m w1 w2 => tmM12 m c2 c1 S1 S2 x y w1 w2)) -
  (oneComb j c2 (fun m w1 w2 => tmM1 m c1 S1 S2 x y w1 w2) (fun m w1 w2 => tmM2 m c1 S1 S2 x y w1 w2) +
   oneComb j c1 (fun m w1 w2 => tmM1 m c2 S1 S2 x y w1 w2) (fun m w1 w2 => tmM2 m c2 S1 S2 x y w1 w2)) +
  fc12j * tmE (c1 + c2 + j + 2) S1 S2 x y 0 0
theorem DdG2_split (j c1 c2 : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    DdG2 (Polynomial.X ^ j) (Polynomial.X ^ c1) (Polynomial.X ^ c2) (1 / 2) (n1 + n2) u =
      (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
        (-1 : ℝ) ^ (S1.card + S2.card) * TGM2 j c1 c2 S1 S2 (xu u) (yu u) := by
  unfold DdG2 mark2S
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S
  have hκ1 : ∑ i ∈ S, (Polynomial.X ^ c1).eval (u i) =
      ∑ i ∈ (splitE n1 n2 S).1, xu u i ^ c1 + ∑ i ∈ (splitE n1 n2 S).2, yu u i ^ c1 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_split S (fun i => u i ^ c1)
  have hκ2 : ∑ i ∈ S, (Polynomial.X ^ c2).eval (u i) =
      ∑ i ∈ (splitE n1 n2 S).1, xu u i ^ c2 + ∑ i ∈ (splitE n1 n2 S).2, yu u i ^ c2 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_split S (fun i => u i ^ c2)
  have hκ12 : ∑ i ∈ S, (Polynomial.X ^ c1).eval (u i) * (Polynomial.X ^ c2).eval (u i) =
      ∑ i ∈ (splitE n1 n2 S).1, xu u i ^ (c1 + c2) + ∑ i ∈ (splitE n1 n2 S).2, yu u i ^ (c1 + c2) := by
    have hpow : ∀ i, (Polynomial.X ^ c1).eval (u i) * (Polynomial.X ^ c2).eval (u i) = u i ^ (c1 + c2) :=
      fun i => by simp only [Polynomial.eval_pow, Polynomial.eval_X, ← pow_add]
    simp_rw [hpow]
    exact sum_split S (fun i => u i ^ (c1 + c2))
  rw [XS, Ptilde_eq_efun j hs0, Iprim_eq_efun j hs0,
    f1G_pow_eq j c1 hs0, f2G_pow_eq j c1 hs0, If1G_pow_eq j c1 hs0,
    f1G_pow_eq j c2 hs0, f2G_pow_eq j c2 hs0, If1G_pow_eq j c2 hs0,
    f12G_pow_eq j c1 c2 hs0, hκ1, hκ2, hκ12,
    card_split S, sum_split S u, sum_split Sᶜ u, sum_split Sᶜ (fun i => u i ^ 2), split_compl]
  simp only [TGM2, xeComb, oneComb, tmE, tmM1, tmM2, tmM2_1, tmM2_2, tmM12,
    wS_zero, wS_one, wS_two, xu, yu, Nat.factorial_succ]
  push_cast
  ring
private theorem int_xeComb {N : ℕ} {f : ℕ → ℕ → ℕ → (Fin N → ℝ) → ℝ}
    {d10 d11 d12 d20 d21 d22 : BD} (j : ℕ)
    (hi : ∀ m w1 w2, IntegrableOn (f m w1 w2) (Ici 0))
    (hv : ∀ m w1 w2, w1 < 3 → w2 < 3 →
      ∫ u in Ici 0, f m w1 w2 u =
        ((tensE m (if w1 = 0 then d10 else if w1 = 1 then d11 else d12)
                  (if w2 = 0 then d20 else if w2 = 1 then d21 else d22) : ℚ) : ℝ)) :
    IntegrableOn (fun u => xeComb j (fun m w1 w2 => f m w1 w2 u)) (Ici 0) ∧
    ∫ u in Ici 0, xeComb j (fun m w1 w2 => f m w1 w2 u) =
      ((termXE j d10 d11 d12 d20 d21 d22 : ℚ) : ℝ) := by
  have hI : IntegrableOn (fun u => xeComb j (fun m w1 w2 => f m w1 w2 u)) (Ici 0) :=
    ((((((hi j 1 0).add (hi j 0 1)).sub ((hi j 0 0).const_mul _)).add (hi j 2 2)).add
      (hi (j + 1) 0 0)).sub (hi (j + 1) 2 0)).sub (hi (j + 1) 0 2)
  refine ⟨hI, ?_⟩
  dsimp only [xeComb]
  rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
  · simp only [hv _ 1 0 (by omega) (by omega), hv _ 0 1 (by omega) (by omega),
      hv _ 0 0 (by omega) (by omega), hv _ 2 2 (by omega) (by omega),
      hv _ 2 0 (by omega) (by omega), hv _ 0 2 (by omega) (by omega),
      ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, termXE]
    push_cast; ring
  all_goals first
    | exact hi _ _ _
    | exact (hi _ _ _).const_mul _
    | exact (hi _ _ _).add (hi _ _ _)
    | exact ((hi _ _ _).add (hi _ _ _)).sub ((hi _ _ _).const_mul _)
    | exact (((hi _ _ _).add (hi _ _ _)).sub ((hi _ _ _).const_mul _)).add (hi _ _ _)
    | exact ((((hi _ _ _).add (hi _ _ _)).sub ((hi _ _ _).const_mul _)).add (hi _ _ _)).add (hi _ _ _)
    | exact (((((hi _ _ _).add (hi _ _ _)).sub ((hi _ _ _).const_mul _)).add (hi _ _ _)).add
        (hi _ _ _)).sub (hi _ _ _)
private theorem int_oneComb {N : ℕ} {f1 f2 : ℕ → ℕ → ℕ → (Fin N → ℝ) → ℝ}
    {u10 u12 b20 b22 b10 b12 u20 u22 : BD} (j cOut : ℕ)
    (hi1 : ∀ m w1 w2, IntegrableOn (f1 m w1 w2) (Ici 0))
    (hi2 : ∀ m w1 w2, IntegrableOn (f2 m w1 w2) (Ici 0))
    (hv1 : ∀ m w1 w2, (w1 = 0 ∨ w1 = 2) → (w2 = 0 ∨ w2 = 2) →
      ∫ u in Ici 0, f1 m w1 w2 u =
        ((tensE m (if w1 = 0 then u10 else u12) (if w2 = 0 then b20 else b22) : ℚ) : ℝ))
    (hv2 : ∀ m w1 w2, (w1 = 0 ∨ w1 = 2) → (w2 = 0 ∨ w2 = 2) →
      ∫ u in Ici 0, f2 m w1 w2 u =
        ((tensE m (if w1 = 0 then b10 else b12) (if w2 = 0 then u20 else u22) : ℚ) : ℝ)) :
    IntegrableOn (fun u => oneComb j cOut (fun m w1 w2 => f1 m w1 w2 u) (fun m w1 w2 => f2 m w1 w2 u)) (Ici 0) ∧
    ∫ u in Ici 0, oneComb j cOut (fun m w1 w2 => f1 m w1 w2 u) (fun m w1 w2 => f2 m w1 w2 u) =
      ((onePartAux u10 u12 b20 b22 b10 b12 u20 u22 j cOut : ℚ) : ℝ) := by
  have hA : IntegrableOn (fun u => -f1 (cOut + j + 1) 0 0 u + f1 (cOut + j + 1) 2 0 u +
      f1 (cOut + j + 1) 0 2 u - f2 (cOut + j + 1) 0 0 u + f2 (cOut + j + 1) 2 0 u + f2 (cOut + j + 1) 0 2 u) (Ici 0) :=
    (((((hi1 _ 0 0).neg.add (hi1 _ 2 0)).add (hi1 _ 0 2)).sub (hi2 _ 0 0)).add (hi2 _ 2 0)).add (hi2 _ 0 2)
  have hB : IntegrableOn (fun u => f1 (cOut + j + 2) 0 0 u + f2 (cOut + j + 2) 0 0 u) (Ici 0) :=
    (hi1 _ 0 0).add (hi2 _ 0 0)
  refine ⟨(hA.const_mul _).add (hB.const_mul _), ?_⟩
  dsimp only [oneComb]
  rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (hi1 _ 0 0) (hi2 _ 0 0),
    integral_add, integral_add, integral_sub, integral_add, integral_add, integral_neg]
  · simp only [hv1 _ 0 0 (Or.inl rfl) (Or.inl rfl), hv1 _ 2 0 (Or.inr rfl) (Or.inl rfl),
      hv1 _ 0 2 (Or.inl rfl) (Or.inr rfl), hv2 _ 0 0 (Or.inl rfl) (Or.inl rfl),
      hv2 _ 2 0 (Or.inr rfl) (Or.inl rfl), hv2 _ 0 2 (Or.inl rfl) (Or.inr rfl),
      ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, onePartAux]
    push_cast; ring
  all_goals first
    | exact hi1 _ _ _ | exact hi2 _ _ _ | exact (hi1 _ _ _).neg
    | exact (hi1 _ _ _).neg.add (hi1 _ _ _)
    | exact ((hi1 _ _ _).neg.add (hi1 _ _ _)).add (hi1 _ _ _)
    | exact (((hi1 _ _ _).neg.add (hi1 _ _ _)).add (hi1 _ _ _)).sub (hi2 _ _ _)
    | exact ((((hi1 _ _ _).neg.add (hi1 _ _ _)).add (hi1 _ _ _)).sub (hi2 _ _ _)).add (hi2 _ _ _)
theorem integral_TGM2 {L1 L2 : LD} {n1 n2 c1 c2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM2 L1 c1 c2 F1) (h2 : LetterOKM2 L2 c1 c2 F2) (j : ℕ)
    (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM2 j c1 c2 S1 S2 (xu u) (yu u)) (Ici 0) ∧
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * TGM2 j c1 c2 S1 S2 (xu u) (yu u) =
      ((termGM2 L1 L2 j c1 c2 S1.card S2.card : ℚ) : ℝ) := by
  have hmp1 := int_xeComb (f := fun m w1 w2 u => gF F1 F2 u * tmM2_1 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
    (d10 := bdataM2 L1 c1 c2 S1.card 0) (d11 := bdataM2 L1 c1 c2 S1.card 1) (d12 := bdataM2 L1 c1 c2 S1.card 2)
    (d20 := bdata L2 S2.card 0) (d21 := bdata L2 S2.card 1) (d22 := bdata L2 S2.card 2) j
    (fun m w1 w2 => intOn_tmM2_1 h1.ok1.ok h2.ok1.ok m c1 c2 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rw [pair_termE_M2_1 h1 h2 m S1 S2 w1 w2 hw1 hw2]
      interval_cases w1 <;> interval_cases w2 <;> rfl)
  have hmp2 := int_xeComb (f := fun m w1 w2 u => gF F1 F2 u * tmM2_2 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
    (d10 := bdata L1 S1.card 0) (d11 := bdata L1 S1.card 1) (d12 := bdata L1 S1.card 2)
    (d20 := bdataM2 L2 c1 c2 S2.card 0) (d21 := bdataM2 L2 c1 c2 S2.card 1) (d22 := bdataM2 L2 c1 c2 S2.card 2) j
    (fun m w1 w2 => intOn_tmM2_2 h1.ok1.ok h2.ok1.ok m c1 c2 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rw [pair_termE_M2_2 h1 h2 m S1 S2 w1 w2 hw1 hw2]
      interval_cases w1 <;> interval_cases w2 <;> rfl)
  have hm12 := int_xeComb (f := fun m w1 w2 u => gF F1 F2 u * tmM12 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
    (d10 := bdataM L1 c1 S1.card 0) (d11 := bdataM L1 c1 S1.card 1) (d12 := bdataM L1 c1 S1.card 2)
    (d20 := bdataM L2 c2 S2.card 0) (d21 := bdataM L2 c2 S2.card 1) (d22 := bdataM L2 c2 S2.card 2) j
    (fun m w1 w2 => intOn_tmM12 h1.ok1.ok h2.ok2.ok m c1 c2 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rw [pair_termE_M12 h1.ok1 h2.ok2 m S1 S2 w1 w2 hw1 hw2]
      interval_cases w1 <;> interval_cases w2 <;> rfl)
  have hm21 := int_xeComb (f := fun m w1 w2 u => gF F1 F2 u * tmM12 m c2 c1 S1 S2 (xu u) (yu u) w1 w2)
    (d10 := bdataM L1 c2 S1.card 0) (d11 := bdataM L1 c2 S1.card 1) (d12 := bdataM L1 c2 S1.card 2)
    (d20 := bdataM L2 c1 S2.card 0) (d21 := bdataM L2 c1 S2.card 1) (d22 := bdataM L2 c1 S2.card 2) j
    (fun m w1 w2 => intOn_tmM12 h1.ok2.ok h2.ok1.ok m c2 c1 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rw [pair_termE_M12 h1.ok2 h2.ok1 m S1 S2 w1 w2 hw1 hw2]
      interval_cases w1 <;> interval_cases w2 <;> rfl)
  have ho1 := int_oneComb
    (f1 := fun m w1 w2 u => gF F1 F2 u * tmM1 m c1 S1 S2 (xu u) (yu u) w1 w2)
    (f2 := fun m w1 w2 u => gF F1 F2 u * tmM2 m c1 S1 S2 (xu u) (yu u) w1 w2)
    (u10 := bdataM L1 c1 S1.card 0) (u12 := bdataM L1 c1 S1.card 2)
    (b20 := bdata L2 S2.card 0) (b22 := bdata L2 S2.card 2)
    (b10 := bdata L1 S1.card 0) (b12 := bdata L1 S1.card 2)
    (u20 := bdataM L2 c1 S2.card 0) (u22 := bdataM L2 c1 S2.card 2) j c2
    (fun m w1 w2 => intOn_tmM1 h1.ok1.ok h2.ok1.ok m c1 S1 S2 w1 w2)
    (fun m w1 w2 => intOn_tmM2 h1.ok1.ok h2.ok1.ok m c1 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        exact pair_termE_M1 h1.ok1 h2.ok1 m S1 S2 _ _ (by omega) (by omega))
    (fun m w1 w2 hw1 hw2 => by
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        exact pair_termE_M2 h1.ok1 h2.ok1 m S1 S2 _ _ (by omega) (by omega))
  have ho2 := int_oneComb
    (f1 := fun m w1 w2 u => gF F1 F2 u * tmM1 m c2 S1 S2 (xu u) (yu u) w1 w2)
    (f2 := fun m w1 w2 u => gF F1 F2 u * tmM2 m c2 S1 S2 (xu u) (yu u) w1 w2)
    (u10 := bdataM L1 c2 S1.card 0) (u12 := bdataM L1 c2 S1.card 2)
    (b20 := bdata L2 S2.card 0) (b22 := bdata L2 S2.card 2)
    (b10 := bdata L1 S1.card 0) (b12 := bdata L1 S1.card 2)
    (u20 := bdataM L2 c2 S2.card 0) (u22 := bdataM L2 c2 S2.card 2) j c1
    (fun m w1 w2 => intOn_tmM1 h1.ok2.ok h2.ok2.ok m c2 S1 S2 w1 w2)
    (fun m w1 w2 => intOn_tmM2 h1.ok2.ok h2.ok2.ok m c2 S1 S2 w1 w2)
    (fun m w1 w2 hw1 hw2 => by
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        exact pair_termE_M1 h1.ok2 h2.ok2 m S1 S2 _ _ (by omega) (by omega))
    (fun m w1 w2 hw1 hw2 => by
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        exact pair_termE_M2 h1.ok2 h2.ok2 m S1 S2 _ _ (by omega) (by omega))
  have hE := intOn_tmE h1.ok1.ok h2.ok1.ok (c1 + c2 + j + 2) S1 S2 0 0
  let a1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => xeComb j (fun m w1 w2 => gF F1 F2 u * tmM2_1 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
  let a2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => xeComb j (fun m w1 w2 => gF F1 F2 u * tmM2_2 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
  let a3 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => xeComb j (fun m w1 w2 => gF F1 F2 u * tmM12 m c1 c2 S1 S2 (xu u) (yu u) w1 w2)
  let a4 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => xeComb j (fun m w1 w2 => gF F1 F2 u * tmM12 m c2 c1 S1 S2 (xu u) (yu u) w1 w2)
  let o1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
      oneComb j c2 (fun m w1 w2 => gF F1 F2 u * tmM1 m c1 S1 S2 (xu u) (yu u) w1 w2)
                   (fun m w1 w2 => gF F1 F2 u * tmM2 m c1 S1 S2 (xu u) (yu u) w1 w2)
  let o2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
      oneComb j c1 (fun m w1 w2 => gF F1 F2 u * tmM1 m c2 S1 S2 (xu u) (yu u) w1 w2)
                   (fun m w1 w2 => gF F1 F2 u * tmM2 m c2 S1 S2 (xu u) (yu u) w1 w2)
  let fBoth : (Fin (n1 + n2) → ℝ) → ℝ := fun u => (j.factorial : ℝ) * (a1 u + a2 u + a3 u + a4 u)
  let fOne : (Fin (n1 + n2) → ℝ) → ℝ := fun u => o1 u + o2 u
  let fNone : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
      ((c1.factorial : ℝ) * (c2.factorial : ℝ) * (j.factorial : ℝ)) *
        (gF F1 F2 u * tmE (c1 + c2 + j + 2) S1 S2 (xu u) (yu u) 0 0)
  have heq : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM2 j c1 c2 S1 S2 (xu u) (yu u)) =
      fun u => fBoth u - fOne u + fNone u := by
    funext u; simp only [TGM2, fBoth, fOne, fNone, a1, a2, a3, a4, o1, o2, xeComb, oneComb]; ring
  have h12I : IntegrableOn (fun u => a1 u + a2 u) (Ici 0) := hmp1.1.add hmp2.1
  have h123I : IntegrableOn (fun u => a1 u + a2 u + a3 u) (Ici 0) := h12I.add hm12.1
  have h1234I : IntegrableOn (fun u => a1 u + a2 u + a3 u + a4 u) (Ici 0) := h123I.add hm21.1
  have hBothI : IntegrableOn fBoth (Ici 0) := h1234I.const_mul (j.factorial : ℝ)
  have hOneI : IntegrableOn fOne (Ici 0) := ho1.1.add ho2.1
  have hNoneI : IntegrableOn fNone (Ici 0) := hE.const_mul ((c1.factorial : ℝ) * (c2.factorial : ℝ) * (j.factorial : ℝ))
  refine ⟨by rw [heq]; exact (hBothI.sub hOneI).add hNoneI, ?_⟩
  have hvBoth : ∫ u in Ici 0, fBoth u = (j.factorial : ℝ) *
      (((termXE j (bdataM2 L1 c1 c2 S1.card 0) (bdataM2 L1 c1 c2 S1.card 1) (bdataM2 L1 c1 c2 S1.card 2)
            (bdata L2 S2.card 0) (bdata L2 S2.card 1) (bdata L2 S2.card 2) : ℚ) : ℝ) +
       ((termXE j (bdata L1 S1.card 0) (bdata L1 S1.card 1) (bdata L1 S1.card 2)
            (bdataM2 L2 c1 c2 S2.card 0) (bdataM2 L2 c1 c2 S2.card 1) (bdataM2 L2 c1 c2 S2.card 2) : ℚ) : ℝ) +
       ((termXE j (bdataM L1 c1 S1.card 0) (bdataM L1 c1 S1.card 1) (bdataM L1 c1 S1.card 2)
            (bdataM L2 c2 S2.card 0) (bdataM L2 c2 S2.card 1) (bdataM L2 c2 S2.card 2) : ℚ) : ℝ) +
       ((termXE j (bdataM L1 c2 S1.card 0) (bdataM L1 c2 S1.card 1) (bdataM L1 c2 S1.card 2)
            (bdataM L2 c1 S2.card 0) (bdataM L2 c1 S2.card 1) (bdataM L2 c1 S2.card 2) : ℚ) : ℝ)) := by
    dsimp only [fBoth]
    rw [integral_const_mul,
      integral_add (f := fun u => a1 u + a2 u + a3 u) (g := a4) h123I hm21.1,
      integral_add (f := fun u => a1 u + a2 u) (g := a3) h12I hm12.1,
      integral_add (f := a1) (g := a2) hmp1.1 hmp2.1,
      hmp1.2, hmp2.2, hm12.2, hm21.2]
  have hvOne : ∫ u in Ici 0, fOne u =
      ((onePartAux (bdataM L1 c1 S1.card 0) (bdataM L1 c1 S1.card 2) (bdata L2 S2.card 0) (bdata L2 S2.card 2)
          (bdata L1 S1.card 0) (bdata L1 S1.card 2) (bdataM L2 c1 S2.card 0) (bdataM L2 c1 S2.card 2) j c2 : ℚ) : ℝ) +
      ((onePartAux (bdataM L1 c2 S1.card 0) (bdataM L1 c2 S1.card 2) (bdata L2 S2.card 0) (bdata L2 S2.card 2)
          (bdata L1 S1.card 0) (bdata L1 S1.card 2) (bdataM L2 c2 S2.card 0) (bdataM L2 c2 S2.card 2) j c1 : ℚ) : ℝ) := by
    dsimp only [fOne]
    rw [integral_add (f := o1) (g := o2) ho1.1 ho2.1, ho1.2, ho2.2]
  have hvNone : ∫ u in Ici 0, fNone u =
      ((c1.factorial : ℝ) * (c2.factorial : ℝ) * (j.factorial : ℝ)) *
        ((tensE (c1 + c2 + j + 2) (bdata L1 S1.card 0) (bdata L2 S2.card 0) : ℚ) : ℝ) := by
    dsimp only [fNone]
    rw [integral_const_mul, pair_termE h1.ok1 h2.ok1 (c1 + c2 + j + 2) S1 S2 0 0 (by omega) (by omega)]
  rw [heq, integral_add (f := fun u => fBoth u - fOne u) (g := fNone) (hBothI.sub hOneI) hNoneI,
    integral_sub (f := fBoth) (g := fOne) hBothI hOneI, hvBoth, hvOne, hvNone]
  simp only [termGM2]; push_cast; ring
theorem deltaG2_eq_detGM2 {L1 L2 : LD} {n1 n2 c1 c2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM2 L1 c1 c2 F1) (h2 : LetterOKM2 L2 c1 c2 F2) (j : ℕ) (hj : 1 ≤ j) :
    DeltaG2 (Polynomial.X ^ j) (Polynomial.X ^ c1) (Polynomial.X ^ c2) (1 / 2) 1
        (Kern.single n1 F1 * Kern.single n2 F2) =
      (2 : ℝ) ^ j * ((detGM2 L1 L2 j c1 c2 : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.ok1.ok.bdd
  obtain ⟨C2, hC2⟩ := h2.ok1.ok.bdd
  have hP0 : (Polynomial.X ^ j : Polynomial ℝ).eval 0 = 0 := by simp [zero_pow (show j ≠ 0 by omega)]
  rw [deltaG2_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.ok1.ok.meas h2.ok1.ok.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.ok1.ok.coord hx i) (fun x hx i => h2.ok1.ok.coord hx i)]
  rw [setIntegral_congr_fun measurableSet_Ici
    (g := fun u => (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * TGM2 j c1 c2 S1 S2 (xu u) (yu u)))
    (fun u hu => by
      simp only
      rw [DdG2_split j c1 c2 hu, ← mul_assoc, mul_comm (gF F1 F2 u), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S2 _ => by ring)]
  rw [integral_const_mul,
    integral_finsetSum _ fun S1 _ => integrable_finsetSum _ fun S2 _ => (integral_TGM2 h1 h2 j S1 S2).1.const_mul _]
  simp_rw [integral_finsetSum _ fun S2 _ => (integral_TGM2 h1 h2 j _ S2).1.const_mul _,
    integral_const_mul, (integral_TGM2 h1 h2 j _ _).2]
  have hinner : ∀ k1, ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM2 L1 L2 j c1 c2 k1 S2.card : ℚ) : ℝ) =
      ∑ k2 ∈ Finset.range (n2 + 1), (n2.choose k2 : ℝ) * ((-1 : ℝ) ^ (k1 + k2) * ((termGM2 L1 L2 j c1 c2 k1 k2 : ℚ) : ℝ)) :=
    fun k1 => sum_by_card (fun k2 => (-1 : ℝ) ^ (k1 + k2) * ((termGM2 L1 L2 j c1 c2 k1 k2 : ℚ) : ℝ))
  have houter := sum_by_card (n := n1)
    (fun k1 => ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM2 L1 L2 j c1 c2 k1 S2.card : ℚ) : ℝ))
  rw [houter]
  simp_rw [hinner]
  simp only [detGM2, Rat.cast_mul, sumN_eq, h1.ok1.ok.deg, h2.ok1.ok.deg]
  push_cast
  rw [one_div, ← mul_assoc, mul_comm ((n1.factorial : ℝ) * n2.factorial)⁻¹, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => by ring
theorem letterOKM2_half (p : List ℚ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = pe p t) (c1 c2 : ℕ) :
    LetterOKM2 (LD.J [(1 / 2, p)]) c1 c2 (fun u : Fin 1 → ℝ => onHalf σ (u 0)) :=
  ⟨letterOKM_half p σ hσ c1, letterOKM_half p σ hσ c2, blockOKM2_J [(1 / 2, p)] c1 c2 (onHalf σ)⟩
theorem letterOKM2_simplex (d : ℕ) (κ : List ℚ) (hκ : κ.length ≤ 2) (K : (Fin d → ℝ) → ℝ)
    (hK : ∀ u, K u = pe κ (∑ i, u i)) (c1 c2 : ℕ) :
    LetterOKM2 (LD.A d κ) c1 c2 (onSimplex K) := by
  have e : onSimplex K = simF κ := funext fun u => by simp only [onSimplex, simF, hK]
  refine ⟨letterOKM_simplex d κ hκ K hK c1, letterOKM_simplex d κ hκ K hK c2, ?_⟩
  rw [e]
  exact blockOKM2_A κ hκ d c1 c2
theorem letterOKM2_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) (c1 c2 : ℕ) :
    LetterOKM2 (LD.J ps) c1 c2 (fun u : Fin 1 → ℝ => σ (u 0)) :=
  ⟨letterOKM_Jgen σ h hreg ps hps hps1 hσ c1, letterOKM_Jgen σ h hreg ps hps hps1 hσ c2,
   blockOKM2_J ps c1 c2 σ⟩
theorem letter_okM2 (i : ℕ) (hi : i < 28) (c1 c2 : ℕ) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOKM2 (ldOf20 kq i) c1 c2 F := by
  have h20 : ldOf20 kq i = ldOf kq i := by
    have hne : i ≠ 28 := by omega
    simp [ldOf20, hne]
  rw [h20]
  by_cases h8 : i < 8
  · interval_cases i
    · exact ⟨1, _, rfl, letterOKM2_half [1] _ (fun t => by simp [pe_cons]) c1 c2⟩
    · exact ⟨1, _, rfl, letterOKM2_half [0, 1] _ (fun t => by simp [pe_cons]) c1 c2⟩
    · exact ⟨1, _, rfl, letterOKM2_half [1, 2 / 3, -4 / 3] _ (fun t => by simp [pe_cons]; ring) c1 c2⟩
    · exact ⟨1, _, rfl, letterOKM2_half [0, 0, 0, 1] _ (fun t => by simp [pe_cons]; ring) c1 c2⟩
    · exact ⟨2, _, rfl, letterOKM2_simplex 2 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c1 c2⟩
    · exact ⟨3, _, rfl, letterOKM2_simplex 3 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c1 c2⟩
    · exact ⟨2, _, rfl, letterOKM2_simplex 2 [0, 1 / 2] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_two]; ring) c1 c2⟩
    · exact ⟨3, _, rfl, letterOKM2_simplex 3 [0, 1 / 3] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_three]; ring) c1 c2⟩
  · by_cases h27 : i < 27
    · have hge8 : 8 ≤ i := by omega
      have hm19 : B16.hm (i - 8) ≤ 19 := by unfold B16.hm; split_ifs <;> omega
      obtain ⟨hp1, hp2⟩ := hatPcs_ok _ hm19
      have hreg : (hatLetter 20 (B16.hm (i - 8))).Regular := by
        rw [← letterOf_hat hge8 h27]; exact letterOf_regular i
      refine ⟨1, fun u => hat 20 (B16.hm (i - 8)) (u 0), by rw [letterOf_hat hge8 h27]; rfl, ?_⟩
      rw [ldOf_hat hge8 h27]
      exact letterOKM2_Jgen _ _ hreg _ hp1 hp2 (fun t ht => hat_pf _ ht) c1 c2
    · have hi27 : i = 27 := by omega
      subst hi27
      refine ⟨1, fun u => (fun u => if 0 < u then (phiW B16.W16 1 0 0 u).re else 0) (u 0), rfl, ?_⟩
      exact letterOKM2_Jgen _ _ (letterOf_regular 27) [(1, kq)]
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num)
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num) (fun t ht => q_pf ht) c1 c2
theorem deltaG2_eq_detGW2 (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c1 c2 : ℕ) (hj : 1 ≤ j) :
    DeltaG2 (Polynomial.X ^ j) (Polynomial.X ^ c1) (Polynomial.X ^ c2) (1 / 2) 1 (wkern w) =
      (2 : ℝ) ^ j * ((detGW2 kq w j c1 c2 : ℚ) : ℝ) := by
  match w, hw, hl with
  | [], _, _ =>
    rw [wkern_nil, ← Kern.mul_one' 1, one_eq_single,
      deltaG2_eq_detGM2 (letterOKM2_E c1 c2) (letterOKM2_E c1 c2) j hj]
    rfl
  | [a], _, hlt =>
    obtain ⟨n, F, hk, hok⟩ := letter_okM2 a (hlt a (List.mem_singleton_self a)) c1 c2
    rw [wkern_cons, wkern_nil, hk, one_eq_single, deltaG2_eq_detGM2 hok (letterOKM2_E c1 c2) j hj]
    rfl
  | [a, b], _, hlt =>
    obtain ⟨n1, F1, hk1, hok1⟩ := letter_okM2 a (hlt a (by simp)) c1 c2
    obtain ⟨n2, F2, hk2, hok2⟩ := letter_okM2 b (hlt b (by simp)) c1 c2
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, deltaG2_eq_detGM2 hok1 hok2 j hj]
    rfl
theorem deltaG2_mono_eq_detGW2 (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c1 c2 : ℕ) (hj : 1 ≤ j) :
    DeltaG2 (monoTapPoly j (1 / 2)) (Polynomial.X ^ c1) (Polynomial.X ^ c2) (1 / 2) 1 (wkern w) =
      ((detGW2 kq w j c1 c2 : ℚ) : ℝ) := by
  unfold monoTapPoly
  rw [DeltaG2_smul, deltaG2_eq_detGW2 w hw hl j c1 c2 hj, ← mul_assoc, ← mul_pow]
  norm_num
end Distinct67.MarkedMixed
end
end Src_MomDetSoundG2
