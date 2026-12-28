/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the AA implementation equivalence lemmas and added definitional equality checks for matchers in separate modules. Added the row combination lemmas.
-/
import Raw979.AA

section Src_Distinct67_WPF_MomAASCheck
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
theorem factT_ok : ∀ m, m < 19 → fct factT m = m.factorial := by decide +kernel
theorem aaTabStep (u : List ℕ) (us : List (List ℕ)) (r : List (ℤ × ℕ)) (rs : List (List (ℤ × ℕ)))
    (first : rowOK factT lets flats oDen u (u :: us) r = true)
    (rest : tabOK factT lets flats oDen us rs = true) :
    tabOK factT lets flats oDen (u :: us) (r :: rs) = true := by
  change (rowOK factT lets flats oDen u (u :: us) r && tabOK factT lets flats oDen us rs) = true
  rw [Bool.and_eq_true]
  exact ⟨first, rest⟩
theorem rawW_length : rawW.length = 227 := by decide +kernel
theorem oDen_ne : oDen ≠ 0 := by decide +kernel
theorem aaHat_lowJ : (List.range 15).all (fun i => isJbC (rawW.getD i [])) = true := by decide +kernel
theorem aaHat_midJ : (List.range 146).all (fun k => isJbC (rawW.getD (45 + k) [])) = true := by decide +kernel
noncomputable section
def mulAdd13(s : ℤ) (xs : List ℤ) : List ℤ → List ℤ :=
  List.rec (motive := fun _ => List ℤ → List ℤ) id
    (fun x tail ih ys => List.casesOn (motive := fun _ => List ℤ) ys
      (Int.mul s x :: pScaleZ s tail)
      (fun y rest => Int.add (Int.mul s x) y :: ih rest)) xs

def conv13 (a b : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => List ℤ) []
    (fun x xs ih => cond (isZeroZ x && !xs.isEmpty) (0 :: ih)
      (mulAdd13 x b (0 :: ih))) a

theorem mulAdd13_eq (s : ℤ) (a b : List ℤ) :
    mulAdd13 s a b = pAddZ (pScaleZ s a) b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => exact congrArg (List.cons _) (ih ys)

theorem addLeftLen13 (a b : List ℤ) : a.length ≤ (pAddZ a b).length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases b with
    | nil => exact le_rfl
    | cons y ys => exact Nat.succ_le_succ (ih ys)

theorem zeroAdd13 (a b : List ℤ) (hle : a.length ≤ b.length) :
    pAddZ (pScaleZ 0 a) b = b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at hle
    | cons y ys =>
      change (0 * x + y) :: pAddZ (pScaleZ 0 xs) ys = _
      rw [zero_mul, zero_add, ih ys (Nat.le_of_succ_le_succ hle)]

theorem conv13_eq (a b : List ℤ) : conv13 a b = pMulZ a b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change cond (isZeroZ x && !xs.isEmpty) (0 :: conv13 xs b)
      (mulAdd13 x b (0 :: conv13 xs b)) = _
    rw [ih, mulAdd13_eq, pMulZ]
    cases h : (isZeroZ x && !xs.isEmpty)
    · rfl
    · have hz := (Bool.and_eq_true _ _).mp h
      have hx : x = 0 := by
        cases x <;> simp [isZeroZ] at hz ⊢
        exact hz.1
      subst x
      cases xs with
      | nil => simp at h
      | cons y ys =>
        symm
        apply zeroAdd13
        have hl := addLeftLen13 (pScaleZ y b) (0 :: pMulZ ys b)
        have hs : (pScaleZ y b).length = b.length := by
          clear hl ih
          induction b <;> simp [pScaleZ, *]
        rw [hs] at hl
        exact hl.trans (Nat.le_succ _)

def shift13 (p : List ℤ) : ℤ → List ℤ :=
  List.rec (motive := fun _ => ℤ → List ℤ) (fun x => [Int.neg x])
    (fun x _ ih prev => Int.sub (Int.mul 10 x) prev :: ih x) p

def step13 (c : ℤ) (p : List ℤ) : List ℤ :=
  List.casesOn (motive := fun _ => List ℤ) p [c, 0]
    (fun x xs => Int.add c (Int.mul 10 x) :: shift13 xs x)

def horner13 : List ℤ → List ℤ :=
  List.rec (motive := fun _ => List ℤ) [] (fun c _ ih => step13 c ih)

theorem shift13_eq (p : List ℤ) (x : ℤ) :
    shift13 p x = pAddZ (pScaleZ 10 p) (pMulZ [-1] (x :: p)) := by
  induction p generalizing x with
  | nil =>
    change [-x] = [-1 * x + 0]
    rw [neg_one_mul, add_zero]
  | cons y ys ih =>
    change (10 * y - x) :: shift13 ys y =
      (10 * y + (-1 * x + 0)) :: pAddZ (pScaleZ 10 ys) (pScaleZ (-1) (y :: ys))
    rw [neg_one_mul, add_zero, sub_eq_add_neg]
    congr 1
    convert ih y using 1
    change _ = pAddZ _ (pAddZ (pScaleZ (-1) (y :: ys)) [0])
    simp [pScaleZ, pAddZ, show ∀ p : List ℤ, pAddZ p [] = p by intro p; cases p <;> rfl]

theorem horner13_eq (p : List ℤ) : horner13 p = pCompTenSubZ p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    change step13 c (horner13 cs) = _
    rw [ih, pCompTenSubZ]
    cases pCompTenSubZ cs with
    | nil =>
      change [c, 0] = [c + 0, 0]
      rw [add_zero]
    | cons x xs =>
      change (c + 10 * x) :: shift13 xs x =
        (c + (10 * x + 0)) :: pAddZ (pScaleZ 10 xs) (pMulZ [-1] (x :: xs))
      rw [add_zero, shift13_eq]

def cellWeight13 (M c n : ℕ) : ℤ :=
  Int.ofNat (Nat.mul (Nat.div M n) (Nat.sub (Nat.pow (Nat.add c 1) n) (Nat.pow c n)))

def integrate13 (M c : ℕ) (q : List ℤ) : ℕ → ℤ × Bool :=
  List.rec (motive := fun _ => ℕ → ℤ × Bool) (fun _ => (0, true))
    (fun x _ ih k =>
      let n := Nat.add k 1
      let rest := ih n
      (Int.add (Int.mul (cellWeight13 M c n) x) rest.1, and (Nat.beq (Nat.mod M n) 0) rest.2)) q

theorem cellWeight13_eq (M c n : ℕ) :
    cellWeight13 M c n = ((M / n : ℕ) : ℤ) * (((c + 1 : ℕ) : ℤ) ^ n - (c : ℤ) ^ n) := by
  change (((M / n) * ((c + 1) ^ n - c ^ n) : ℕ) : ℤ) = _
  rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ c) n), Nat.cast_pow, Nat.cast_pow]

theorem integrate13_eq (M c : ℕ) (q : List ℤ) (k : ℕ) :
    integrate13 M c q k =
      let F := pAntiderivGoZ M k q
      ((((c + 1 : ℕ) : ℤ) ^ (k + 1)) * pEvalZ F.1 (c + 1) -
        (c : ℤ) ^ (k + 1) * pEvalZ F.1 c, F.2) := by
  induction q generalizing k with
  | nil =>
    change ((0, true) : ℤ × Bool) = (_ * 0 - _ * 0, true)
    simp
  | cons x xs ih =>
    change (cellWeight13 M c (k + 1) * x + (integrate13 M c xs (k + 1)).1,
      and (Nat.beq (Nat.mod M (k + 1)) 0) (integrate13 M c xs (k + 1)).2) = _
    rw [ih, cellWeight13_eq]
    apply Prod.ext
    · simp only [pAntiderivGoZ, pEvalZ]
      change ((M / (k + 1) : ℕ) : ℤ) * (((c + 1 : ℕ) : ℤ) ^ (k + 1) - (c : ℤ) ^ (k + 1)) * x +
        (((c + 1 : ℕ) : ℤ) ^ (k + 1 + 1) * pEvalZ (pAntiderivGoZ M (k + 1) xs).1 (c + 1) -
        (c : ℤ) ^ (k + 1 + 1) * pEvalZ (pAntiderivGoZ M (k + 1) xs).1 c) =
          ((c + 1 : ℕ) : ℤ) ^ (k + 1) *
            (((M / (k + 1) : ℕ) : ℤ) * x + (c + 1) * pEvalZ (pAntiderivGoZ M (k + 1) xs).1 (c + 1)) -
          (c : ℤ) ^ (k + 1) *
            (((M / (k + 1) : ℕ) : ℤ) * x + c * pEvalZ (pAntiderivGoZ M (k + 1) xs).1 c)
      push_cast
      ring
    · rfl

theorem integrate13_cell (M c : ℕ) (q : List ℤ) :
    integrate13 M c q 0 =
      let F := pAntiderivZ M q
      (Int.sub (pEvalZ F.1 (Int.ofNat (Nat.add c 1))) (pEvalZ F.1 (Int.ofNat c)), F.2) := by
  rw [integrate13_eq]
  change _ = (0 + ((c + 1 : ℕ) : ℤ) * pEvalZ (pAntiderivGoZ M 0 q).1 ((c + 1 : ℕ) : ℤ) -
    (0 + (c : ℤ) * pEvalZ (pAntiderivGoZ M 0 q).1 c), _)
  simp only [zero_add, Nat.cast_add, Nat.cast_one, pow_one]
  rfl

def pwMulZ13 (a b : List (List ℤ)) : List (List ℤ) :=
  (List.range 10).map fun c => conv13 (a.getD c []) (b.getD c [])
def pwInnerFullCellZ13 (e k : ℕ) (rs : List (List ℤ)) (qk : List ℤ) : List ℤ × Bool :=
  if qk.isEmpty then ([], true)
  else
    let fs := rs.map fun Rr => integrate13 M_ANTI1 k (pPowXZ e (conv13 Rr qk)) 0
    (fs.map Prod.fst, fs.all Prod.snd)
def pwInnerPartCellGoZ13 (e k : ℕ) (qk : List ℤ) : List (List ℤ) → List ℤ × Bool
  | [] => ([], true)
  | Rr :: rs =>
    let F := pAntiderivZ M_ANTI1 (pPowXZ e (conv13 Rr qk))
    let pU := pAddZ (horner13 F.1) [Int.neg (pEvalZ F.1 (Int.ofNat k))]
    let rest := pwInnerPartCellGoZ13 e k qk rs
    (pAddZ pU (0 :: rest.1), and F.2 rest.2)
def pwInnerPartCellZ13 (e k : ℕ) (rs : List (List ℤ)) (qk : List ℤ) : List ℤ × Bool :=
  if qk.isEmpty then ([], true) else pwInnerPartCellGoZ13 e k qk rs
def pwInnerZ13 (E : ℕ) (P : List ℤ) (SP : ℕ) (g2 : List (List ℤ)) (Sg : ℕ) : List (List ℤ) × ℕ × Bool :=
  match E with
  | 0 =>
    let v0 := pEvalZ (g2.getD 0 []) 0
    (List.replicate 10 (pScaleZ v0 P), Nat.mul Sg SP, true)
  | e + 1 =>
    let Dsc := Nat.mul (Nat.pow 20 (Nat.add e 1)) (factM e)
    let rs := pExpandAddZ P
    let allFulls := (List.range 9).map fun k => pwInnerFullCellZ13 e k rs (g2.getD k [])
    let cells := (List.range 10).map fun c =>
      let fulls := allFulls.take (Nat.sub 9 c)
      let part := pwInnerPartCellZ13 e (Nat.sub 9 c) rs (g2.getD (Nat.sub 9 c) [])
      (pAddZ (sumPolyListZ (fulls.map Prod.fst)) part.1,
       and (fulls.all Prod.snd) part.2)
    (cells.map Prod.fst, Nat.mul Dsc (Nat.mul M_ANTI1 (Nat.mul SP Sg)), cells.all Prod.snd)
def pwIntCellZ13 (e c : ℕ) (q : List ℤ) : ℤ × Bool :=
  if q.isEmpty then (0, true)
  else integrate13 M_ANTI2 c (pPowXZ e q) 0

def pwIntZ13 (E : ℕ) (pw : List (List ℤ)) (Spw : ℕ) (ok_pw : Bool) : ℤ × ℕ × Bool :=
  match E with
  | 0 => (pEvalZ (pw.getD 0 []) 0, Spw, and (not (Nat.beq Spw 0)) ok_pw)
  | e + 1 =>
    let Dsc := Nat.mul (Nat.pow 20 (Nat.add e 1)) (factM e)
    let cs := (List.range 10).map fun c => pwIntCellZ13 e c (pw.getD c [])
    (sumListZ (cs.map Prod.fst), Nat.mul Dsc (Nat.mul M_ANTI2 Spw),
     and (and (not (Nat.beq Spw 0)) ok_pw) (cs.all Prod.snd))
def dopHatZ13 (L1 : LD) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    (L3 : LD) (a4 : ArgH) (m0 m1 m2 m3 : ℕ) : ℤ × ℕ × Bool :=
  let p1 := ldPolyZ L1
  let p3 := ldPolyZ L3
  if m3 = 0 then
    let w4 := a4.pwZ
    let i1 := pwInnerZ13 (ceC m0) p1.1 SLD_Z w4.1 w4.2.1
    let i2 := pwInnerZ13 (ceC m1) p3.1 SLD_Z g2 Sg2
    pwIntZ13 (ceC m2) (pwMulZ13 i1.1 i2.1) (Nat.mul i1.2.1 i2.2.1)
      (and (and (and (and (and p1.2 p3.2) w4.2.2) ok_g2) i1.2.2) i2.2.2)
  else
    match a4 with
    | .ld L4 =>
      let p4 := ldPolyZ L4
      let w3 := ldPWZ L3
      let i1 := pwInnerZ13 (ceC m2) p1.1 SLD_Z w3.1 w3.2.1
      let i2 := pwInnerZ13 (ceC m3) p4.1 SLD_Z g2 Sg2
      pwIntZ13 (ceC m0) (pwMulZ13 i1.1 i2.1) (Nat.mul i1.2.1 i2.2.1)
        (and (and (and (and (and p1.2 p4.2) w3.2.2) ok_g2) i1.2.2) i2.2.2)
    | .hat m4 =>
      let w1 := ldPWZ L1
      let w3 := ldPWZ L3
      let t1 := pwIntZ13 (ceC m2) (pwMulZ13 w1.1 w3.1) (Nat.mul w1.2.1 w3.2.1) (and w1.2.2 w3.2.2)
      let t2 := pwIntZ13 (ceC m3) (pwMulZ13 (hatPWZ m4) g2) (Nat.mul 1 Sg2) ok_g2
      fMul t1 t2
def diagHatZ13 (L1 : LD) (d2 : ℕ) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    (L3 : LD) (a4 : ArgH) : ℤ × ℕ × Bool :=
  let d1 := L1.1
  let d3 := L3.1
  let s := sumFracList ((List.range (d1 + 1)).map fun j =>
    if j ≤ d3 ∧ d3 - j ≤ d2 then
      fScaleNat (Nat.mul (chooseM d1 j) (chooseM d2 (Nat.sub d3 j))) 1
        (dopHatZ13 L1 g2 Sg2 ok_g2 L3 a4 (Nat.sub d1 j) (Nat.sub d3 j) j (Nat.sub (Nat.add d2 j) d3))
    else fZero)
  fScaleNat 1 (Nat.mul (factM d1) (factM d2)) s
def offHatRightTermZ13 (L1 : LD) (m2 : ℕ) (L3 : LD) (a4 : ArgH) (f4opt : Option LD) : ℤ × ℕ × Bool :=
  match a4, f4opt with
  | .ld L4, some F4 => if L4.1 = 0 then fZero else diagHatZ13 L1 1 (hatPWZ m2) 1 true L3 (.ld F4)
  | .hat m4, _ => diagHatZ13 L1 1 (hatPWZ m2) 1 true L3 (.ld (hatFlatLD m4))
  | _, _ => fZero
def pairHatWordZ13 (a h : ℕ) (w' : List ℕ) : Option (ℤ × ℕ × Bool) :=
  if !(4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17) then none
  else
    let L1 := getLDC letsC (a + 1)
    let F1 := getLDC flatsC (a + 1)
    let m2 := h - 8
    let g2 := hatPWZ m2
    let F2 := ldPWZ (hatFlatLD m2)
    let r := L1.1 + 1
    match pairHatRhs w' with
    | none => none
    | some tup =>
      let L3 := tup.1
      let F3 := tup.2.1
      let a4 := tup.2.2.1
      let f4opt := tup.2.2.2
      let s := L3.1 + a4.deg
      if r = s then
        some (diagHatZ13 L1 1 g2 1 true L3 a4)
      else if r = s + 1 then
        let tA := diagHatZ13 L1 0 F2.1 F2.2.1 F2.2.2 L3 a4
        let tB := if L1.1 = 0 then fZero else diagHatZ13 F1 1 g2 1 true L3 a4
        some (fNeg (fAdd tA tB))
      else if s = r + 1 then
        let tA := offHatRightTermZ13 L1 m2 L3 a4 f4opt
        let tB := if L3.1 = 0 then fZero else diagHatZ13 L1 1 g2 1 true F3 a4
        some (fNeg (fAdd tA tB))
      else
        some fZero
def pairHatZ13 (w w' : List ℕ) : Option (ℤ × ℕ × Bool) :=
  match w with
  | [a, h] =>
    if 4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17 then pairHatWordZ13 a h w'
    else match w' with
      | [a', h'] => pairHatWordZ13 a' h' w
      | _ => none
  | _ =>
    match w' with
    | [a', h'] => pairHatWordZ13 a' h' w
    | _ => none
def pairHatOKFast13 (D : ℕ) (w w' : List ℕ) (e : ℤ × ℕ) : Bool :=
  match pairHatZ13 w w' with
  | some f =>
      and f.2.2
        (ieqH (Int.mul (Int.mul e.1 (Int.ofNat (Nat.pow 2 e.2))) (Int.ofNat f.2.1))
              (Int.mul f.1 (Int.ofNat D)))
  | none => false
def aaHatRowFast13 (D : ℕ) (w : List ℕ) : List (List ℕ) → List (ℤ × ℕ) → Bool
  | [], _ => true
  | w' :: ws, row =>
      and (pairHatOKFast13 D w w' (hdE row)) (aaHatRowFast13 D w ws (tlE row))
def aaHatRowsTop13 (D : ℕ) (wsHat : List (List ℕ)) :
    ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | _, [], _ => true
  | skip, w :: ws, rows =>
      and (aaHatRowFast13 D w wsHat ((hdR rows).drop skip))
          (aaHatRowsTop13 D wsHat (Nat.sub skip 1) ws (tlR rows))
def aaHatRowsBotN13 (D : ℕ) : ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => true
  | n + 1, w :: ws, rows =>
      and (aaHatRowFast13 D w (w :: ws) (hdR rows))
          (aaHatRowsBotN13 D n ws (tlR rows))
theorem pwMul13_eq : pwMulZ13 = pwMulZ := by
  funext a b
  simp only [pwMulZ13, pwMulZ, conv13_eq]

theorem full13_eq : pwInnerFullCellZ13 = pwInnerFullCellZ := by
  funext e k rs qk
  simp only [pwInnerFullCellZ13, pwInnerFullCellZ, conv13_eq, integrate13_cell,
    List.map_map, List.all_map, Function.comp_def]

theorem go13_eq : pwInnerPartCellGoZ13 = pwInnerPartCellGoZ := by
  funext e k qk rs
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    simp only [pwInnerPartCellGoZ13, pwInnerPartCellGoZ, conv13_eq, horner13_eq, ih]

theorem part13_eq : pwInnerPartCellZ13 = pwInnerPartCellZ := by
  funext e k rs qk
  simp only [pwInnerPartCellZ13, pwInnerPartCellZ, go13_eq]

theorem inner13_eq : pwInnerZ13 = pwInnerZ := by
  funext e p s g t
  simp only [pwInnerZ13, pwInnerZ, full13_eq, part13_eq] <;> rfl

theorem cell13_eq : pwIntCellZ13 = pwIntCellZ := by
  funext e c q
  simp only [pwIntCellZ13, pwIntCellZ, integrate13_cell]

theorem integral13_eq : pwIntZ13 = pwIntZ := by
  funext e p s ok
  simp only [pwIntZ13, pwIntZ, cell13_eq] <;> rfl

theorem dop13_eq : dopHatZ13 = dopHatZ := by
  funext a b c d e f g h i j
  simp only [dopHatZ13, dopHatZ, inner13_eq, integral13_eq, pwMul13_eq] <;> rfl

theorem diag13_eq : diagHatZ13 = diagHatZ := by
  funext a b c d e f g
  simp only [diagHatZ13, diagHatZ, dop13_eq]

theorem off13_eq : offHatRightTermZ13 = offHatRightTermZ := by
  funext a b c d e
  simp only [offHatRightTermZ13, offHatRightTermZ, diag13_eq] <;> rfl

theorem word13_eq : pairHatWordZ13 = pairHatWordZ := by
  funext a b c
  simp only [pairHatWordZ13, pairHatWordZ, off13_eq, diag13_eq] <;> rfl

theorem pair13_eq : pairHatZ13 = pairHatZ := by
  funext a b
  simp only [pairHatZ13, pairHatZ, word13_eq] <;> rfl

theorem pairOK13_eq : pairHatOKFast13 = pairHatOKFast := by
  funext d w v e
  simp only [pairHatOKFast13, pairHatOKFast, pair13_eq] <;> rfl

theorem row13_eq : aaHatRowFast13 = aaHatRowFast := by
  funext d w ws row
  induction ws generalizing row with
  | nil => rfl
  | cons _ _ ih => simp only [aaHatRowFast13, aaHatRowFast, pairOK13_eq, ih]

theorem top13_eq : aaHatRowsTop13 = aaHatRowsTop := by
  funext d hat skip ws rows
  induction ws generalizing skip rows with
  | nil => rfl
  | cons _ _ ih => simp only [aaHatRowsTop13, aaHatRowsTop, row13_eq, ih]

theorem bottom13_eq : aaHatRowsBotN13 = aaHatRowsBotN := by
  funext d n ws rows
  induction n generalizing ws rows with
  | zero => rfl
  | succ _ ih =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp only [aaHatRowsBotN13, aaHatRowsBotN, row13_eq, ih]
end
theorem aaTopStep (s : ℕ) (u : List ℕ) (us : List (List ℕ)) (r : List (ℤ × ℕ)) (rs : List (List (ℤ × ℕ)))
    (first : aaHatRowFast13 oDen u (rawW.drop 191) (r.drop s) = true)
    (rest : aaHatRowsTop13 oDen (rawW.drop 191) (s-1) us rs = true) :
    aaHatRowsTop13 oDen (rawW.drop 191) s (u :: us) (r :: rs) = true := by
  change (aaHatRowFast13 oDen u (rawW.drop 191) (r.drop s) &&
    aaHatRowsTop13 oDen (rawW.drop 191) (s-1) us rs) = true
  rw [Bool.and_eq_true]
  exact ⟨first, rest⟩

theorem aaBottomStep (n : ℕ) (u : List ℕ) (us : List (List ℕ)) (r : List (ℤ × ℕ)) (rs : List (List (ℤ × ℕ)))
    (first : aaHatRowFast13 oDen u (u :: us) r = true)
    (rest : aaHatRowsBotN13 oDen n us rs = true) :
    aaHatRowsBotN13 oDen (n+1) (u :: us) (r :: rs) = true := by
  change (aaHatRowFast13 oDen u (u :: us) r && aaHatRowsBotN13 oDen n us rs) = true
  rw [Bool.and_eq_true]
  exact ⟨first, rest⟩
end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAASCheck
