/- Second derivative mixed coefficients. Modified from the exact
   evaluation scheme in Knausgård's STVA217. See NOTICE.
   SPDX-License-Identifier: Apache-2.0 -/
import Identity979.FastLetters
noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


abbrev GridZ := ℕ → Fin 16 → Fin 16 → FracZ
abbrev CellsZ := List (FracZ × ℕ × Fin 16 × Fin 16)

def mainZ (m : ℕ) : CellsZ := [
  ((1,1),m,2,0), ((2,1),m,1,1), ((1,1),m,0,2),
  ((-2,3),m,3,0), ((-2,1),m,2,1), ((-2,1),m,1,2), ((-2,3),m,0,3),
  ((2,1),m,9,0), ((2,1),m,8,1), ((2,1),m,1,8), ((2,1),m,0,9),
  ((-1,1),m,12,0), ((-1,1),m,0,12), ((-1,3),m,0,0),
  ((1,1),m+1,2,0), ((2,1),m+1,1,1), ((1,1),m+1,0,2), ((-1,1),m+1,0,0)]

def extraZ (j c : ℕ) : CellsZ :=
  let a : ℤ := c
  [((1,1),c+j+1,2,0), ((2,1),c+j+1,1,1), ((1,1),c+j+1,0,2), ((-1,1),c+j+1,0,0),
    ((a-1,1),c+1+j+1,0,0), ((-(a-1)*(a+1),3),c+2+j+1,0,0)]

def view (l : CellsZ) : Cells := l.map fun z => (fzToQ z.1,z.2)

theorem main_ok (j : ℕ) : mainCells j = view (mainZ j) := by
  norm_num [mainCells, mainZ, view, fzToQ]

theorem extra_ok (j c : ℕ) : extraCells j c = view (extraZ j c) := by
  norm_num [extraCells, extraZ, view, fzToQ]

def sqZ (T : GridZ) (l : CellsZ) : FracZ :=
  List.rec (motive := fun _ => FracZ) fzZero
    (fun z _ ih => fzAdd (fzMul z.1 (T z.2.1 z.2.2.1 z.2.2.2)) ih) l

def entryZ (D1 D2 : ℕ → BDZ) : GridZ := fun m a b => tensEZ m (D1 a.val) (D2 b.val)

theorem sq_eq {f g : ℕ → BD} {f' g' : ℕ → BDZ}
    (hf : ∀ w, w < 16 → BDZRel (f w) (f' w)) (hg : ∀ w, w < 16 → BDZRel (g w) (g' w))
    (l : CellsZ) : sq (entryQ f g) (view l) = fzToQ (sqZ (entryZ f' g') l) := by
  induction l with
  | nil => exact fzToQ_zero.symm
  | cons z l ih =>
    rcases z with ⟨x,m,a,b⟩
    change fzToQ x * tensE m (f a.val) (g b.val) + sq (entryQ f g) (view l) =
      fzToQ (fzAdd (fzMul x (tensEZ m (f' a.val) (g' b.val))) (sqZ (entryZ f' g') l))
    rw [fzToQ_add, fzToQ_mul, tensE_eq_tensEZ m (hf _ a.isLt) (hg _ b.isLt), ih]

def fzFact (n : ℕ) : FracZ := (Int.ofNat (factF n), 1)
theorem fzFact_eq (n : ℕ) : fzToQ (fzFact n) = (n.factorial:ℚ) := by
  simp [fzToQ, fzFact, factF_eq]

def termGM_BDZ (fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ) (j c k1 k2 : ℕ) : FracZ :=
  let a := fb1 k1
  let b := fb2 k2
  let t := entryZ a b
  fzMul (fzFact j)
    (if c = 0 then sqZ t (mainZ j) else
      fzAdd (fzAdd (sqZ (entryZ (fm1 k1) b) (mainZ j))
        (sqZ (entryZ a (fm2 k2)) (mainZ j)))
        (fzMul (fzFact c) (sqZ t (extraZ j c))))

theorem termGM_eq_termGM_BDZ {L1 L2 : LD} {fb1 fm1 fb2 fm2 : ℕ → ℕ → BDZ} {c : ℕ}
    (hb1 : ∀ k w, w < 16 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm1 : ∀ k w, w < 16 → BDZRel (bdataM L1 c k w) (fm1 k w))
    (hb2 : ∀ k w, w < 16 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm2 : ∀ k w, w < 16 → BDZRel (bdataM L2 c k w) (fm2 k w))
    (j k1 k2 : ℕ) :
    termGM L1 L2 j c k1 k2 = fzToQ (termGM_BDZ fb1 fm1 fb2 fm2 j c k1 k2) := by
  dsimp only [termGM,termGM_BDZ]
  rw [fzToQ_mul, fzFact_eq, main_ok, extra_ok]
  by_cases h : c = 0
  · rw [if_pos h, if_pos h, sq_eq (hb1 _) (hb2 _)]
  · rw [if_neg h, if_neg h, fzToQ_add, fzToQ_add, fzToQ_mul, fzFact_eq,
      sq_eq (hm1 _) (hb2 _), sq_eq (hb1 _) (hm2 _), sq_eq (hb1 _) (hb2 _)]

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
    (hb1 : ∀ k w, w < 16 → BDZRel (bdata L1 k w) (fb1 k w))
    (hm1 : ∀ k w, w < 16 → BDZRel (bdataM L1 c k w) (fm1 k w))
    (hb2 : ∀ k w, w < 16 → BDZRel (bdata L2 k w) (fb2 k w))
    (hm2 : ∀ k w, w < 16 → BDZRel (bdataM L2 c k w) (fm2 k w)) (j : ℕ) :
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

def factorZ (i : ℕ) : FracZ := if i < 7 then (1,1) else (1,10)

def endpointZ (i k j c : ℕ) : FracZ :=
  let A := fast i c
  let B := fast k c
  fzMul (fzMul (fzMul (factorZ i) (factorZ k)) ((2:ℤ)^j,1))
    (detGM_BDZ A.deg B.deg A.baseZ A.markZ B.baseZ B.markZ j c)

theorem factor_eq (i : ℕ) : factor i = fzToQ (factorZ i) := by
  unfold factor factorZ
  split_ifs <;> norm_num [fzToQ]

theorem endpoint_eq_Z (i k j c : ℕ) (hi : i < 17) (hk : k < 17) :
    endpoint i k j c = fzToQ (endpointZ i k j c) := by
  obtain ⟨d1,hb1,hm1⟩ := fast_ok i c hi
  obtain ⟨d2,hb2,hm2⟩ := fast_ok k c hk
  have he : fzToQ ((2:ℤ)^j,1) = (2:ℚ)^j := by simp [fzToQ]
  dsimp only [endpoint, endpointZ]
  rw [fzToQ_mul, fzToQ_mul, fzToQ_mul, he, ← factor_eq, ← factor_eq,
    detGM_eq_detGM_BDZ d1 d2 hb1 hm1 hb2 hm2]


end Mixed979.Calc
end
