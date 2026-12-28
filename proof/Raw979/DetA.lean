/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the standard detector lemmas from chunk 27.
-/
import Raw979.Words

section Src_Distinct67_WPF_MomDetA
namespace Distinct67.WPF.MD
def peval (p : List ℚ) (x : ℚ) : ℚ := List.rec (motive := fun _ => ℚ) 0 (fun a _ ih => a + x * ih) p
def padd (a : List ℚ) : List ℚ → List ℚ :=
  List.rec (motive := fun _ => List ℚ → List ℚ) (fun b => b)
    (fun x _ ih b => List.casesOn (motive := fun _ => List ℚ) b (x :: ih []) (fun y b' => (x + y) :: ih b')) a
def pscale (c : ℚ) (b : List ℚ) : List ℚ := List.rec (motive := fun _ => List ℚ) [] (fun y _ ih => c * y :: ih) b
def pmul (a b : List ℚ) : List ℚ :=
  List.rec (motive := fun _ => List ℚ) [] (fun c _ ih => padd (pscale c b) (0 :: ih)) a
def ppow (p : List ℚ) (n : ℕ) : List ℚ := Nat.rec (motive := fun _ => List ℚ) [1] (fun _ ih => pmul ih p) n
def pshift (p : List ℚ) (c : ℚ) : List ℚ :=
  List.rec (motive := fun _ => List ℚ) [] (fun a _ ih => padd [a] (pmul [c, 1] ih)) p
def pmono (k : ℕ) (c : ℚ) : List ℚ := Nat.rec (motive := fun _ => List ℚ) [c] (fun _ ih => 0 :: ih) k
def pintM (p : List ℚ) (m : ℕ) (c : ℚ) : ℚ :=
  List.rec (motive := fun _ => ℕ → ℚ) (fun _ => 0)
    (fun a _ ih m => a * c ^ (m + 1) / ((m : ℚ) + 1) + ih (m + 1)) p m
inductive LD where
  | E : LD
  | J : List (ℚ × List ℚ) → LD
  | A : ℕ → List ℚ → LD
  | J2 : List (ℚ × List ℚ) → List (ℚ × List ℚ) → LD
def LD.deg : LD → ℕ
  | LD.E => 0
  | LD.J _ => 1
  | LD.A n _ => n
  | LD.J2 _ _ => 2
inductive BD where
  | a : ℚ → BD
  | r : ℚ → List (ℚ × List ℚ) → BD
  | r2 : ℚ → List (ℚ × List ℚ) → List (ℚ × List ℚ) → BD
def w0 (w : ℕ) : ℚ := Nat.casesOn (motive := fun _ => ℚ) w 1 fun w' => Nat.casesOn (motive := fun _ => ℚ) w' (1 / 2) fun _ => 0
def wJ (w : ℕ) : List ℚ :=
  Nat.casesOn (motive := fun _ => List ℚ) w [1] fun w' => Nat.casesOn (motive := fun _ => List ℚ) w' [1 / 2, -1, -1 / 2]
    fun _ => [0, 1]
def momJ (ps : List (ℚ × List ℚ)) (w : List ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => pintM (pmul x.2 w) 0 x.1 + ih) ps
def scalePcs (c : ℚ) (ps : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  List.rec (motive := fun _ => List (ℚ × List ℚ)) [] (fun x _ ih => (x.1, pscale c x.2) :: ih) ps
def momJ2 (ps1 ps2 : List (ℚ × List ℚ)) (w : ℕ) : ℚ :=
  let m10 := momJ ps1 (wJ 0)
  let m20 := momJ ps2 (wJ 0)
  Nat.casesOn (motive := fun _ => ℚ) w (2 * m10 * m20) fun w' =>
    Nat.casesOn (motive := fun _ => ℚ) w'
      (2 * (momJ ps1 (wJ 1) * m20 + m10 * momJ ps2 (wJ 1) - 1 / 2 * m10 * m20 +
        momJ ps1 (wJ 2) * momJ ps2 (wJ 2)))
      fun _ => 2 * (momJ ps1 (wJ 2) * m20 + m10 * momJ ps2 (wJ 2))
def simpI (κ : List ℚ) (E : ℕ) : List ℚ :=
  let k0 := peval κ 0
  let k1 := peval κ 1 - peval κ 0
  padd (pscale (1 / ((E : ℚ) + 1)) (pmul [k0, k1] (ppow [1 / 2, -1] (E + 1))))
    (pscale (k1 / ((E : ℚ) + 2)) (ppow [1 / 2, -1] (E + 2)))
def simpPsi (κ : List ℚ) (m w : ℕ) : List ℚ :=
  Nat.casesOn (motive := fun _ => List ℚ) m (pscale (w0 w) κ) fun m' =>
    let c := 1 / ((Nat.factorial m' : ℕ) : ℚ)
    Nat.casesOn (motive := fun _ => List ℚ) w (pscale c (simpI κ m'))
      (fun w' => Nat.casesOn (motive := fun _ => List ℚ) w'
        (padd (pscale c (padd (padd (pscale (1 / 2) (simpI κ m')) (pscale (-1) (simpI κ (m' + 1))))
            (pscale (1 / 2) (simpI κ (m' + 2)))))
          (pscale (-(2 * ((m' : ℚ) + 1)) / ((Nat.factorial (m' + 2) : ℕ) : ℚ)) (simpI κ (m' + 2))))
        (fun _ => pscale c (simpI κ (m' + 1))))
def bdata (L : LD) (k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L (BD.a (w0 w))
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a (momJ ps (wJ w))) (fun _ => BD.r (w0 w) ps))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a (peval (simpPsi κ n w) 0))
      (fun k' => BD.r 1 [(1 / 2, pmul (pmono k' (1 / ((Nat.factorial k' : ℕ) : ℚ))) (simpPsi κ (n - (k' + 1)) w))]))
    (fun ps1 ps2 => Nat.casesOn (motive := fun _ => BD) k (BD.a (momJ2 ps1 ps2 w))
      (fun k' => Nat.casesOn (motive := fun _ => BD) k'
        (BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2))
        (fun _ => BD.r2 (2 * w0 w) ps1 ps2)))
def borel (p : List ℚ) : List ℚ :=
  List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => []) (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) p 0
def sumM (d : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) : ℚ :=
  List.rec (motive := fun _ => ℕ → ℚ → ℚ) (fun _ _ => 0)
    (fun x _ ih n Mn => x * Mn + ih (n + 1) (Mn * d / ((n : ℚ) + 1))) Q n Mn
def Mq (j n : ℕ) (d : ℚ) : ℚ := (2 : ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ) * d ^ n / ((Nat.factorial n : ℕ) : ℚ)
def ge (gI : Bool) : ℕ := cond gI 1 0
def sumG (gI : Bool) (j : ℕ) (c : ℚ) (q : List ℚ) : ℚ :=
  if c < 1 / 2 then sumM (1 / 2 - c) (borel q) (j + 1 + ge gI) (Mq j (j + 1 + ge gI) (1 / 2 - c)) else 0
def g0q (gI : Bool) (j : ℕ) : ℚ := cond gI (1 / (2 * ((j : ℚ) + 1))) 1
def oneG (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1) + ih) ρ
def convG (gI : Bool) (j : ℕ) (c : ℚ) (q1 q2 : List ℚ) : ℚ :=
  if c < 1 / 2 then
    sumM (1 / 2 - c) (pmul (borel q1) (borel q2)) (j + 2 + ge gI) (Mq j (j + 2 + ge gI) (1 / 2 - c))
  else 0
def pairG (gI : Bool) (j : ℕ) (x y : ℚ × List ℚ) : ℚ :=
  convG gI j 0 x.2 y.2 - convG gI j x.1 (pshift x.2 x.1) y.2 - convG gI j y.1 x.2 (pshift y.2 y.1) +
    convG gI j (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)
def twoG (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + ih) ρ1
def conv3G (gI : Bool) (j : ℕ) (c : ℚ) (q1 q2 q3 : List ℚ) : ℚ :=
  if c < 1 / 2 then
    sumM (1 / 2 - c) (pmul (pmul (borel q1) (borel q2)) (borel q3)) (j + 3 + ge gI)
      (Mq j (j + 3 + ge gI) (1 / 2 - c))
  else 0
def pairGAt (gI : Bool) (j : ℕ) (c : ℚ) (x y : ℚ × List ℚ) (q3 : List ℚ) : ℚ :=
  conv3G gI j c x.2 y.2 q3 - conv3G gI j (c + x.1) (pshift x.2 x.1) y.2 q3 -
    conv3G gI j (c + y.1) x.2 (pshift y.2 y.1) q3 +
    conv3G gI j (c + x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1) q3
def tripleG (gI : Bool) (j : ℕ) (x y z : ℚ × List ℚ) : ℚ :=
  pairGAt gI j 0 x y z.2 - pairGAt gI j z.1 x y (pshift z.2 z.1)
def threeG (gI : Bool) (j : ℕ) (ρ1 ρ2 ρ3 : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih1 => List.rec (motive := fun _ => ℚ) 0
      (fun y _ ih2 => List.rec (motive := fun _ => ℚ) 0
        (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 + ih1) ρ1
def tens (gI : Bool) (j : ℕ) (d1 d2 : BD) : ℚ :=
  BD.casesOn (motive := fun _ => ℚ) d1
    (fun a1 => BD.casesOn (motive := fun _ => ℚ) d2 (fun a2 => a1 * a2 * g0q gI j)
      (fun s2 r2 => a1 * s2 * oneG gI j r2) (fun s2 r2a r2b => a1 * s2 * twoG gI j r2a r2b))
    (fun s1 r1 => BD.casesOn (motive := fun _ => ℚ) d2 (fun a2 => a2 * s1 * oneG gI j r1)
      (fun s2 r2 => s1 * s2 * twoG gI j r1 r2) (fun s2 r2a r2b => s1 * s2 * threeG gI j r2a r2b r1))
    (fun s1 r1a r1b => BD.casesOn (motive := fun _ => ℚ) d2 (fun a2 => a2 * s1 * twoG gI j r1a r1b)
      (fun s2 r2 => s1 * s2 * threeG gI j r1a r1b r2) (fun _ _ _ => 0))
def term7 (L1 L2 : LD) (j k1 k2 : ℕ) : ℚ :=
  tens false j (bdata L1 k1 1) (bdata L2 k2 0) + tens false j (bdata L1 k1 0) (bdata L2 k2 1)
    - 1 / 2 * tens false j (bdata L1 k1 0) (bdata L2 k2 0) + tens false j (bdata L1 k1 2) (bdata L2 k2 2)
    + tens true j (bdata L1 k1 0) (bdata L2 k2 0) - tens true j (bdata L1 k1 2) (bdata L2 k2 0)
    - tens true j (bdata L1 k1 0) (bdata L2 k2 2)
def sumN (N : ℕ) (F : ℕ → ℚ) : ℚ := Nat.rec (motive := fun _ => ℚ) 0 (fun k ih => ih + F k) N
def detQ (L1 L2 : LD) (j : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) * term7 L1 L2 j k1 k2
def hatPcs (m : ℕ) : List (ℚ × List ℚ) :=
  Nat.casesOn (motive := fun _ => List (ℚ × List ℚ)) m [(1 / 20, [1, -20])] fun m' =>
    Nat.casesOn (motive := fun _ => List (ℚ × List ℚ)) m' [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] fun _ =>
      [(((m : ℚ) - 1) / 20, [(m : ℚ) - 1, -20]), ((m : ℚ) / 20, [-2 * (m : ℚ), 40]), (((m : ℚ) + 1) / 20, [(m : ℚ) + 1, -20])]
def hnode (i : ℕ) : ℕ := if i < 9 then i else i + 1
def ldOf (kq : List ℚ) (i : ℕ) : LD :=
  if i = 0 then LD.J [(1 / 2, [1])] else if i = 1 then LD.J [(1 / 2, [0, 1])]
  else if i = 2 then LD.J [(1 / 2, [1, 2 / 3, -4 / 3])] else if i = 3 then LD.J [(1 / 2, [0, 0, 0, 1])]
  else if i = 4 then LD.A 2 [1] else if i = 5 then LD.A 3 [1] else if i = 6 then LD.A 2 [0, 1 / 2]
  else if i = 7 then LD.A 3 [0, 1 / 3] else if i < 27 then LD.J (hatPcs (hnode (i - 8))) else LD.J [(1, kq)]
def ldPair (kq : List ℚ) (a b : ℕ) : LD :=
  LD.casesOn (motive := fun _ => LD) (ldOf kq a) LD.E
    (fun ps1 => LD.casesOn (motive := fun _ => LD) (ldOf kq b) LD.E (fun ps2 => LD.J2 ps1 ps2) (fun _ _ => LD.E)
      (fun _ _ => LD.E))
    (fun _ _ => LD.E) (fun _ _ => LD.E)
def detW (kq : List ℚ) (w : List ℕ) (j : ℕ) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) w (detQ LD.E LD.E j) fun a w' =>
    List.casesOn (motive := fun _ => ℚ) w' (detQ (ldOf kq a) LD.E j) fun b w'' =>
      List.casesOn (motive := fun _ => ℚ) w'' (detQ (ldOf kq a) (ldOf kq b) j) fun c _ =>
        detQ (ldPair kq a b) (ldOf kq c) j
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetA
section Src_Distinct67_WPF_MomDetAData
namespace Distinct67.WPF.MD
def kq : List ℚ := [(701372126819953 / 696150000000000 : ℚ), (-(7576135681 / 10000000000 : ℚ)), (825003823 / 2500000000 : ℚ), (-(68352357913 / 3000000000 : ℚ)), (312376437789 / 1000000000 : ℚ), (-(62200119068723 / 25000000000 : ℚ)), (5772016083181 / 468750000 : ℚ), (-(694558790204367 / 17500000000 : ℚ)), (2673336622957 / 31250000 : ℚ), (-(223797552836657 / 1800000000 : ℚ)), (4708821807547 / 39062500 : ℚ), (-(188095996962287 / 2500000000 : ℚ)), (17577014 / 625 : ℚ), (-(1785800299891 / 325000000 : ℚ)), (0 : ℚ), (3124566215657 / 3750000000 : ℚ), (0 : ℚ), (-(12996672066863 / 17000000000 : ℚ)), (0 : ℚ), (7041435687 / 12500000 : ℚ), (0 : ℚ), (-(185983428059 / 656250000 : ℚ)), (0 : ℚ), (33461831 / 390625 : ℚ), (0 : ℚ), (-(114250591 / 9765625 : ℚ))]
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetAData
section Src_Distinct67_WPF_MomDSPoly
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MD
def lsum : List ℚ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: Q, h => (a : ℝ) * h 0 + lsum Q (fun i => h (i + 1))
@[simp] theorem lsum_nil (h : ℕ → ℝ) : lsum [] h = 0 := rfl
@[simp] theorem lsum_cons (a : ℚ) (Q : List ℚ) (h : ℕ → ℝ) :
    lsum (a :: Q) h = (a : ℝ) * h 0 + lsum Q (fun i => h (i + 1)) := rfl
theorem lsum_add_fun (Q : List ℚ) (h k : ℕ → ℝ) : lsum Q (fun i => h i + k i) = lsum Q h + lsum Q k := by
  induction Q generalizing h k with
  | nil => simp
  | cons a Q ih => simp only [lsum_cons, ih]; ring
theorem lsum_smul_fun (Q : List ℚ) (c : ℝ) (h : ℕ → ℝ) : lsum Q (fun i => c * h i) = c * lsum Q h := by
  induction Q generalizing h with
  | nil => simp
  | cons a Q ih => simp only [lsum_cons, ih]; ring
theorem lsum_zero_fun (Q : List ℚ) : lsum Q (fun _ => 0) = 0 := by
  have := lsum_smul_fun Q 0 (fun _ => 0)
  simpa using this
theorem lsum_congr (Q : List ℚ) {h k : ℕ → ℝ} (hk : ∀ i, h i = k i) : lsum Q h = lsum Q k := by
  rw [show h = k from funext hk]
theorem lsum_sum_fun {ι : Type*} (s : Finset ι) (Q : List ℚ) (h : ι → ℕ → ℝ) :
    lsum Q (fun i => ∑ a ∈ s, h a i) = ∑ a ∈ s, lsum Q (h a) := by
  induction Q generalizing h with
  | nil => simp
  | cons b Q ih =>
    simp only [lsum_cons, ih, Finset.sum_add_distrib, Finset.mul_sum]
theorem lsum_padd (a b : List ℚ) (h : ℕ → ℝ) : lsum (padd a b) h = lsum a h + lsum b h := by
  induction a generalizing b h with
  | nil => simp [padd]
  | cons x a ih =>
    cases b with
    | nil =>
      have e : padd (x :: a) [] = x :: padd a [] := rfl
      rw [e, lsum_cons, lsum_cons, ih]; simp
    | cons y b =>
      have e : padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
      rw [e, lsum_cons, lsum_cons, lsum_cons, ih]; push_cast; ring
theorem lsum_pscale (c : ℚ) (b : List ℚ) (h : ℕ → ℝ) : lsum (pscale c b) h = (c : ℝ) * lsum b h := by
  induction b generalizing h with
  | nil => simp [pscale]
  | cons y b ih =>
    have e : pscale c (y :: b) = c * y :: pscale c b := rfl
    rw [e, lsum_cons, lsum_cons, ih]; push_cast; ring
theorem lsum_pmul (a b : List ℚ) (h : ℕ → ℝ) :
    lsum (pmul a b) h = lsum a (fun i => lsum b (fun k => h (i + k))) := by
  induction a generalizing h with
  | nil => simp [pmul]
  | cons c a ih =>
    have e : pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
    rw [e, lsum_padd, lsum_pscale, lsum_cons, ih, lsum_cons]
    simp only [Rat.cast_zero, zero_mul, zero_add]
    congr 1
    refine lsum_congr a fun i => lsum_congr b fun k => ?_
    congr 1; ring
def pe (p : List ℚ) (x : ℝ) : ℝ := lsum p (fun i => x ^ i)
@[simp] theorem pe_nil (x : ℝ) : pe [] x = 0 := rfl
theorem pe_cons (a : ℚ) (p : List ℚ) (x : ℝ) : pe (a :: p) x = a + x * pe p x := by
  unfold pe
  rw [lsum_cons, pow_zero, mul_one, ← lsum_smul_fun]
  congr 1
  exact lsum_congr p fun i => by ring
theorem pe_padd (a b : List ℚ) (x : ℝ) : pe (padd a b) x = pe a x + pe b x := lsum_padd a b _
theorem pe_pscale (c : ℚ) (b : List ℚ) (x : ℝ) : pe (pscale c b) x = c * pe b x := lsum_pscale c b _
theorem pe_pmul (a b : List ℚ) (x : ℝ) : pe (pmul a b) x = pe a x * pe b x := by
  unfold pe
  rw [lsum_pmul]
  have h1 : ∀ i, lsum b (fun k => x ^ (i + k)) = (lsum b fun k => x ^ k) * x ^ i := fun i => by
    rw [mul_comm, ← lsum_smul_fun]; exact lsum_congr b fun k => by ring
  rw [lsum_congr a h1, lsum_smul_fun, mul_comm]
theorem pe_ppow (p : List ℚ) (n : ℕ) (x : ℝ) : pe (ppow p n) x = pe p x ^ n := by
  induction n with
  | zero => simp [ppow, pe]
  | succ n ih =>
    have e : ppow p (n + 1) = pmul (ppow p n) p := rfl
    rw [e, pe_pmul, ih, pow_succ]
theorem pe_pshift (p : List ℚ) (c : ℚ) (x : ℝ) : pe (pshift p c) x = pe p (x + c) := by
  induction p with
  | nil => simp [pshift]
  | cons a p ih =>
    have e : pshift (a :: p) c = padd [a] (pmul [c, 1] (pshift p c)) := rfl
    rw [e, pe_padd, pe_pmul, ih]
    simp only [pe_cons, pe_nil]
    push_cast; ring
theorem pe_pmono (k : ℕ) (c : ℚ) (x : ℝ) : pe (pmono k c) x = c * x ^ k := by
  induction k with
  | zero => simp [pmono, pe]
  | succ k ih =>
    have e : pmono (k + 1) c = 0 :: pmono k c := rfl
    rw [e, pe_cons, ih]; push_cast; ring
theorem peval_cast (p : List ℚ) (q : ℚ) : ((peval p q : ℚ) : ℝ) = pe p q := by
  induction p with
  | nil => simp [peval]
  | cons a p ih =>
    have e : peval (a :: p) q = a + q * peval p q := rfl
    rw [e, pe_cons]; push_cast; rw [ih]
theorem lsum_borel_aux (p : List ℚ) (m : ℕ) (h : ℕ → ℝ) :
    lsum ((List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
      (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) p) m) h =
      lsum p (fun i => ((Nat.factorial (m + i) : ℕ) : ℝ) * h i) := by
  induction p generalizing m h with
  | nil => rfl
  | cons a p ih =>
    show lsum (a * ((Nat.factorial m : ℕ) : ℚ) :: _) h = _
    rw [lsum_cons, lsum_cons, ih]
    push_cast
    congr 1
    · ring
    · exact lsum_congr p fun i => by rw [show m + 1 + i = m + (i + 1) by ring]
theorem lsum_borel (p : List ℚ) (h : ℕ → ℝ) :
    lsum (borel p) h = lsum p (fun i => ((Nat.factorial i : ℕ) : ℝ) * h i) := by
  rw [borel, lsum_borel_aux]
  exact lsum_congr p fun i => by rw [zero_add]
theorem sumM_eq (d : ℚ) (C : ℚ) (Q : List ℚ) (n : ℕ) :
    ((sumM d Q n (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) : ℚ) : ℝ) =
      lsum Q (fun i => (C : ℝ) * (d : ℝ) ^ (n + i) / ((Nat.factorial (n + i) : ℕ) : ℝ)) := by
  induction Q generalizing n with
  | nil => show ((0 : ℚ) : ℝ) = 0; simp
  | cons x Q ih =>
    have e : sumM d (x :: Q) n (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) =
        x * (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ)) +
          sumM d Q (n + 1) (C * d ^ n / ((Nat.factorial n : ℕ) : ℚ) * d / ((n : ℚ) + 1)) := rfl
    have e2 : C * d ^ n / ((Nat.factorial n : ℕ) : ℚ) * d / ((n : ℚ) + 1) =
        C * d ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast
      have : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; ring
    rw [e, e2]
    push_cast
    rw [ih, lsum_cons]
    simp only [add_zero]
    congr 1
    exact lsum_congr Q fun i => by rw [show n + 1 + i = n + (i + 1) by ring]
theorem pe_continuous (p : List ℚ) : Continuous (pe p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have e : pe (a :: p) = fun x => (a : ℝ) + x * pe p x := funext fun x => pe_cons a p x
    rw [e]; exact continuous_const.add (continuous_id.mul ih)
theorem intervalIntegrable_pe (p : List ℚ) (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => x ^ m * pe p x) volume a b :=
  ((continuous_pow m).mul (pe_continuous p)).intervalIntegrable a b
theorem pintM_eq (p : List ℚ) (m : ℕ) (c : ℚ) :
    ((pintM p m c : ℚ) : ℝ) = ∫ x in (0 : ℝ)..c, x ^ m * pe p x := by
  induction p generalizing m with
  | nil => simp [pintM]
  | cons a p ih =>
    have e : pintM (a :: p) m c = a * c ^ (m + 1) / ((m : ℚ) + 1) + pintM p (m + 1) c := rfl
    have e2 : (fun x : ℝ => x ^ m * pe (a :: p) x) = fun x => (a : ℝ) * x ^ m + x ^ (m + 1) * pe p x := by
      funext x; rw [pe_cons]; ring
    rw [e, e2, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, ← ih]
    · push_cast; ring
    · exact ((continuous_pow m).const_mul _).intervalIntegrable _ _
    · exact intervalIntegrable_pe p (m + 1) 0 c
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSPoly
section Src_Distinct67_WPF_MomDSComb
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
theorem intOn_Ici_of_bdd {F : ℝ → ℝ} (hm : Measurable F) {R C : ℝ}
    (hb : ∀ t, 0 ≤ t → t ≤ R → |F t| ≤ C) (hs : ∀ t, R < t → F t = 0) : IntegrableOn F (Ici 0) := by
  have h1 : IntegrableOn F (Icc 0 R) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable C ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact hb t ht.1 ht.2
  have h2 : IntegrableOn F (Ioi R) :=
    (integrableOn_zero).congr_fun (fun t ht => (hs t ht).symm) measurableSet_Ioi
  refine (h1.union h2).mono_set fun t ht => ?_
  by_cases h : t ≤ R
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr (not_le.mp h)
theorem intervalIntegrable_of_intOn {F : ℝ → ℝ} (hF : IntegrableOn F (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable F volume a b := by
  refine ⟨hF.mono_set fun t ht => ?_, hF.mono_set fun t ht => ?_⟩
  · exact le_trans ha (le_of_lt ht.1)
  · exact le_trans hb (le_of_lt ht.1)
theorem setIntegral_Ici_eq_interval {F : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hs : ∀ t, R < t → F t = 0) :
    ∫ t in Ici 0, F t = ∫ t in (0:ℝ)..R, F t := by
  rw [integral_Ici_eq_integral_Ioi, intervalIntegral.integral_of_le hR]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  intro t ⟨ht1, ht2⟩
  simp only [mem_Ioi, mem_Ioc, not_and, not_le] at ht1 ht2
  exact hs t (ht2 ht1)
def hp (N : ℕ) (x : ℝ) : ℝ := if x ≤ 1 / 2 then (1 / 2 - x) ^ N else 0
theorem hp_measurable (N : ℕ) : Measurable (hp N) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
theorem hp_abs_le {N : ℕ} {x : ℝ} (hx : 0 ≤ x) : |hp N x| ≤ 1 := by
  unfold hp; split_ifs with h
  · rw [abs_of_nonneg (pow_nonneg (by linarith) _)]; exact pow_le_one₀ (by linarith) (by linarith)
  · simp
theorem hp_zero_of_gt {N : ℕ} {x : ℝ} (hx : 1 / 2 < x) : hp N x = 0 := by
  unfold hp; rw [if_neg (not_le.mpr hx)]
theorem hp_succ_of_ge {N : ℕ} {x : ℝ} (hx : 1 / 2 ≤ x) : hp (N + 1) x = 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp [hp]
  · exact hp_zero_of_gt h
def beta (a N : ℕ) : ℝ := (a.factorial : ℝ) * N.factorial / (a + N + 1).factorial
theorem int_pow_hp (a N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, z ^ a * hp N (z + c) = beta a N * hp (a + N + 1) c := by
  by_cases h : c ≤ 1 / 2
  · rw [setIntegral_Ici_eq_interval (R := 1 / 2 - c) (by linarith)
      (fun t ht => by rw [hp_zero_of_gt (by linarith), mul_zero])]
    have e : ∫ z in (0:ℝ)..(1 / 2 - c), z ^ a * hp N (z + c) =
        ∫ z in (0:ℝ)..(1 / 2 - c), z ^ a * (1 / 2 - c - z) ^ N := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by linarith)] at hz
      simp only [hp, if_pos (show z + c ≤ 1 / 2 by linarith [hz.2])]
      congr 2; ring
    rw [e, MA.beta_nat, beta, hp, if_pos h]
  · push Not at h
    rw [hp, if_neg (not_le.mpr h), mul_zero]
    rw [setIntegral_Ici_eq_interval (R := 0) le_rfl (fun t ht => by rw [hp_zero_of_gt (by linarith), mul_zero])]
    simp
theorem intOn_cont_hp {G : ℝ → ℝ} (hG : Continuous G) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun z => G z * hp N (z + c)) (Ici 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hG.continuousOn
  refine intOn_Ici_of_bdd (hG.measurable.mul ((hp_measurable N).comp (measurable_id.add_const c)))
    (R := 1 / 2) (C := M) ?_ ?_
  · intro t ht0 ht1
    rw [abs_mul]
    have h1 := hM t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs] at h1
    have h2 := hp_abs_le (N := N) (show 0 ≤ t + c by linarith)
    calc |G t| * |hp N (t + c)| ≤ M * 1 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = M := mul_one M
  · intro t ht; rw [hp_zero_of_gt (by linarith), mul_zero]
theorem int_pe_hp_aux (q : List ℚ) (m N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, z ^ m * pe q z * hp N (z + c) =
      lsum q (fun a => beta (a + m) N * hp (a + m + N + 1) c) := by
  induction q generalizing m with
  | nil => simp
  | cons x q ih =>
    have e : (fun z => z ^ m * pe (x :: q) z * hp N (z + c)) =
        fun z => (x : ℝ) * (z ^ m * hp N (z + c)) + z ^ (m + 1) * pe q z * hp N (z + c) := by
      funext z; rw [pe_cons]; ring
    rw [e, integral_add, integral_const_mul, int_pow_hp _ _ hc, ih (m + 1), lsum_cons]
    · simp only [zero_add]
      congr 1
      exact lsum_congr q fun i => by rw [show i + 1 + m = i + (m + 1) by ring]
    · exact (intOn_cont_hp (continuous_pow m) N hc).const_mul _
    · exact intOn_cont_hp ((continuous_pow (m + 1)).mul (pe_continuous q)) N hc
theorem int_pe_hp (q : List ℚ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ici 0, pe q z * hp N (z + c) = lsum q (fun a => beta a N * hp (a + N + 1) c) := by
  have := int_pe_hp_aux q 0 N hc
  simp only [pow_zero, one_mul, add_zero] at this
  exact this
def pc (c : ℚ) (p : List ℚ) (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ (c : ℝ) then pe p t else 0
def pf : List (ℚ × List ℚ) → ℝ → ℝ
  | [], _ => 0
  | x :: ρ, t => pc x.1 x.2 t + pf ρ t
@[simp] theorem pf_nil (t : ℝ) : pf [] t = 0 := rfl
theorem pf_cons (x : ℚ × List ℚ) (ρ : List (ℚ × List ℚ)) (t : ℝ) : pf (x :: ρ) t = pc x.1 x.2 t + pf ρ t := rfl
theorem pc_measurable (c : ℚ) (p : List ℚ) : Measurable (pc c p) :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) (pe_continuous p).measurable measurable_const
theorem pc_bdd (c : ℚ) (p : List ℚ) : ∃ M, ∀ t, |pc c p t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn
    (pe_continuous p).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  unfold pc; split_ifs with h
  · have := hM t h; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · simp
theorem pf_measurable (ρ : List (ℚ × List ℚ)) : Measurable (pf ρ) := by
  induction ρ with
  | nil => exact measurable_const
  | cons x ρ ih =>
    have e : pf (x :: ρ) = fun t => pc x.1 x.2 t + pf ρ t := funext fun t => pf_cons x ρ t
    rw [e]; exact (pc_measurable _ _).add ih
theorem pf_bdd (ρ : List (ℚ × List ℚ)) : ∃ M, ∀ t, |pf ρ t| ≤ M := by
  induction ρ with
  | nil => exact ⟨0, fun t => by simp⟩
  | cons x ρ ih =>
    obtain ⟨M1, h1⟩ := pc_bdd x.1 x.2
    obtain ⟨M2, h2⟩ := ih
    exact ⟨M1 + M2, fun t => by rw [pf_cons]; exact (abs_add_le _ _).trans (add_le_add (h1 t) (h2 t))⟩
theorem intOn_pf_mul (ρ : List (ℚ × List ℚ)) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |φ t| ≤ C) (hs : ∀ t, 1 / 2 < t → φ t = 0) :
    IntegrableOn (fun t => pf ρ t * φ t) (Ici 0) := by
  obtain ⟨M, hM⟩ := pf_bdd ρ
  refine intOn_Ici_of_bdd ((pf_measurable ρ).mul hφ) (R := 1 / 2) (C := M * C) (fun t ht _ => ?_)
    (fun t ht => by rw [hs t ht, mul_zero])
  rw [abs_mul]; exact mul_le_mul (hM t) (hC t ht) (abs_nonneg _) ((abs_nonneg _).trans (hM t))
theorem intOn_pc_mul (c : ℚ) (p : List ℚ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |φ t| ≤ C) (hs : ∀ t, 1 / 2 < t → φ t = 0) :
    IntegrableOn (fun t => pc c p t * φ t) (Ici 0) := by
  have := intOn_pf_mul [(c, p)] hφ hC hs
  simpa [pf_cons] using this
theorem hp_shift_bdd (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : ∀ t, 0 ≤ t → |hp N (t + s)| ≤ 1 :=
  fun t ht => hp_abs_le (by linarith)
theorem hp_shift_supp (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : ∀ t, 1 / 2 < t → hp N (t + s) = 0 :=
  fun t ht => hp_zero_of_gt (by linarith)
theorem hp_shift_meas (N : ℕ) (s : ℝ) : Measurable fun t => hp N (t + s) :=
  (hp_measurable N).comp (measurable_id.add_const s)
theorem int_pc_hp (c : ℚ) (p : List ℚ) (hc : 0 ≤ (c : ℝ)) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pc c p t * hp N (t + s) =
      lsum p (fun a => beta a N * hp (a + N + 1) s) -
        lsum (pshift p c) (fun a => beta a N * hp (a + N + 1) (s + c)) := by
  set R : ℝ := 1 / 2 + c with hR
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  have hsupp : ∀ t, R < t → hp N (t + s) = 0 := fun t ht => hp_zero_of_gt (by rw [hR] at ht; linarith)
  have hI1 := intOn_pc_mul c p (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)
  have hI2 := intOn_cont_hp (pe_continuous p) N hs
  rw [setIntegral_Ici_eq_interval hR0 (fun t ht => by rw [hsupp t ht, mul_zero]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (c : ℝ))
      (intervalIntegrable_of_intOn hI1 le_rfl hc) (intervalIntegrable_of_intOn hI1 hc hR0)]
  have e1 : ∫ t in (0:ℝ)..c, pc c p t * hp N (t + s) = ∫ t in (0:ℝ)..c, pe p t * hp N (t + s) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc] at ht
    rw [pc, if_pos (show 0 ≤ t ∧ t ≤ (c:ℝ) from ht)]
  have e2 : ∫ t in (c:ℝ)..R, pc c p t * hp N (t + s) = 0 := by
    rw [intervalIntegral.integral_of_le (by rw [hR]; linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) (fun t ht => by
      show pc c p t * hp N (t + s) = 0
      rw [pc, if_neg (fun h : 0 ≤ t ∧ t ≤ (c:ℝ) => (not_le.mpr ht.1) h.2), zero_mul])]
    simp
  have e3 : ∫ t in (0:ℝ)..c, pe p t * hp N (t + s) =
      (∫ t in (0:ℝ)..R, pe p t * hp N (t + s)) - ∫ t in (c:ℝ)..R, pe p t * hp N (t + s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (c : ℝ))
      (intervalIntegrable_of_intOn hI2 le_rfl hc) (intervalIntegrable_of_intOn hI2 hc hR0)]
    ring
  have e4 : ∫ t in (0:ℝ)..R, pe p t * hp N (t + s) = lsum p (fun a => beta a N * hp (a + N + 1) s) := by
    rw [← setIntegral_Ici_eq_interval hR0 (fun t ht => by rw [hsupp t ht, mul_zero]), int_pe_hp p N hs]
  have e5 : ∫ t in (c:ℝ)..R, pe p t * hp N (t + s) =
      lsum (pshift p c) (fun a => beta a N * hp (a + N + 1) (s + c)) := by
    have h := intervalIntegral.integral_comp_add_right (fun t => pe p t * hp N (t + s)) (a := 0) (b := R - c)
      (c : ℝ)
    simp only [zero_add, sub_add_cancel] at h
    rw [← h, ← int_pe_hp (pshift p c) N (show 0 ≤ s + c by linarith)]
    rw [setIntegral_Ici_eq_interval (R := R - c) (by rw [hR]; linarith)
      (fun t ht => by rw [hp_zero_of_gt (by rw [hR] at ht; linarith), mul_zero])]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [pe_pshift]
    congr 2; ring
  rw [e1, e2, e3, e4, e5, add_zero]
def oneHv (N : ℕ) (s : ℝ) : List (ℚ × List ℚ) → ℝ
  | [] => 0
  | x :: ρ => (lsum x.2 (fun a => beta a N * hp (a + N + 1) s) -
      lsum (pshift x.2 x.1) (fun a => beta a N * hp (a + N + 1) (s + x.1))) + oneHv N s ρ
def PcsOK (ρ : List (ℚ × List ℚ)) : Prop := ∀ x ∈ ρ, 0 ≤ (x.1 : ℝ)
theorem int_pf_hp (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pf ρ t * hp N (t + s) = oneHv N s ρ := by
  induction ρ with
  | nil => simp [oneHv]
  | cons x ρ ih =>
    have e : (fun t => pf (x :: ρ) t * hp N (t + s)) =
        fun t => pc x.1 x.2 t * hp N (t + s) + pf ρ t * hp N (t + s) := by
      funext t; rw [pf_cons]; ring
    rw [e, integral_add, int_pc_hp x.1 x.2 (hρ x (List.mem_cons_self ..)) N hs,
      ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy))]
    · rfl
    · exact intOn_pc_mul _ _ (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)
    · exact intOn_pf_mul _ (hp_shift_meas N s) (hp_shift_bdd N hs) (hp_shift_supp N hs)
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSComb
section Src_Distinct67_WPF_MomDSCombQ
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def gN (gI : Bool) (j : ℕ) : ℕ := j + ge gI
def gK (gI : Bool) (j : ℕ) : ℝ := cond gI ((2:ℝ) ^ j / ((j:ℝ) + 1)) ((2:ℝ) ^ j)
def gfun (gI : Bool) (j : ℕ) (x : ℝ) : ℝ := gK gI j * hp (gN gI j) x
theorem gK_mul_fact (gI : Bool) (j : ℕ) : gK gI j * ((gN gI j).factorial : ℝ) = (2:ℝ) ^ j * (j.factorial : ℝ) := by
  cases gI
  · simp [gK, gN, ge]
  · simp only [gK, gN, ge, cond]
    rw [Nat.factorial_succ]; push_cast
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    field_simp
theorem lsum_sub_fun (Q : List ℚ) (h k : ℕ → ℝ) : lsum Q (fun i => h i - k i) = lsum Q h - lsum Q k := by
  have := lsum_add_fun Q h (fun i => -1 * k i)
  rw [lsum_smul_fun] at this
  rw [show (fun i => h i - k i) = fun i => h i + -1 * k i from funext fun i => by ring, this]; ring
theorem lsum_comm (p q : List ℚ) (H : ℕ → ℕ → ℝ) :
    lsum p (fun a => lsum q (fun b => H a b)) = lsum q (fun b => lsum p (fun a => H a b)) := by
  induction p generalizing H with
  | nil => simp [lsum_zero_fun]
  | cons x p ih =>
    simp only [lsum_cons]
    rw [ih, lsum_add_fun, lsum_smul_fun]
def labs : List ℚ → ℝ
  | [] => 0
  | a :: Q => |(a : ℝ)| + labs Q
theorem lsum_abs_le (Q : List ℚ) {h : ℕ → ℝ} {B : ℝ} (hB : ∀ i, |h i| ≤ B) : |lsum Q h| ≤ labs Q * B := by
  induction Q generalizing h with
  | nil => simp [labs]
  | cons a Q ih =>
    simp only [lsum_cons, labs]
    calc |(a : ℝ) * h 0 + lsum Q (fun i => h (i + 1))| ≤ |(a:ℝ)| * B + labs Q * B := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun i => hB (i + 1)))
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB 0) (abs_nonneg _)
      _ = (|(a:ℝ)| + labs Q) * B := by ring
structure Adm (φ : ℝ → ℝ) : Prop where
  meas : Measurable φ
  bdd : ∃ C, ∀ t, 0 ≤ t → |φ t| ≤ C
  supp : ∀ t, 1 / 2 < t → φ t = 0
theorem Adm.add {φ ψ : ℝ → ℝ} (h1 : Adm φ) (h2 : Adm ψ) : Adm fun t => φ t + ψ t := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  exact ⟨h1.meas.add h2.meas, ⟨C1 + C2, fun t ht => (abs_add_le _ _).trans (add_le_add (hC1 t ht) (hC2 t ht))⟩,
    fun t ht => by rw [h1.supp t ht, h2.supp t ht, add_zero]⟩
theorem Adm.const_mul {φ : ℝ → ℝ} (h : Adm φ) (c : ℝ) : Adm fun t => c * φ t := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨measurable_const.mul h.meas, ⟨|c| * C, fun t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg _)⟩,
    fun t ht => by rw [h.supp t ht, mul_zero]⟩
theorem adm_hp (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : Adm fun t => hp N (t + s) :=
  ⟨hp_shift_meas N s, ⟨1, hp_shift_bdd N hs⟩, hp_shift_supp N hs⟩
theorem adm_lsum (Q : List ℚ) {H : ℕ → ℝ → ℝ} (hH : ∀ b, Adm (H b)) {B : ℝ} (hB : ∀ b t, 0 ≤ t → |H b t| ≤ B) :
    Adm fun t => lsum Q (fun b => H b t) := by
  refine ⟨?_, ⟨labs Q * B, fun t ht => lsum_abs_le Q fun i => hB i t ht⟩, fun t ht => ?_⟩
  · induction Q generalizing H with
    | nil => exact measurable_const
    | cons a Q ih =>
      simp only [lsum_cons]
      exact (measurable_const.mul (hH 0).meas).add (ih (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht))
  · rw [lsum_congr Q (k := fun _ => 0) fun b => (hH b).supp t ht, lsum_zero_fun]
theorem intOn_pf_adm (ρ : List (ℚ × List ℚ)) {φ : ℝ → ℝ} (hφ : Adm φ) :
    IntegrableOn (fun t => pf ρ t * φ t) (Ici 0) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  exact intOn_pf_mul ρ hφ.meas hC hφ.supp
theorem integral_pf_lsum (ρ : List (ℚ × List ℚ)) (Q : List ℚ) {H : ℕ → ℝ → ℝ} (hH : ∀ b, Adm (H b)) {B : ℝ}
    (hB : ∀ b t, 0 ≤ t → |H b t| ≤ B) :
    ∫ t in Ici 0, pf ρ t * lsum Q (fun b => H b t) = lsum Q (fun b => ∫ t in Ici 0, pf ρ t * H b t) := by
  induction Q generalizing H with
  | nil => simp
  | cons a Q ih =>
    simp only [lsum_cons]
    have e : (fun t => pf ρ t * ((a : ℝ) * H 0 t + lsum Q (fun b => H (b + 1) t))) =
        fun t => (a : ℝ) * (pf ρ t * H 0 t) + pf ρ t * lsum Q (fun b => H (b + 1) t) := by
      funext t; ring
    rw [e, integral_add, integral_const_mul, ih (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht)]
    · exact (intOn_pf_adm ρ (hH 0)).const_mul _
    · exact intOn_pf_adm ρ (adm_lsum Q (fun b => hH (b + 1)) (fun b t ht => hB (b + 1) t ht))
theorem half_cast_le {c : ℚ} (h : c ≤ 1 / 2) : (c : ℝ) ≤ 1 / 2 := by
  have h' : ((c : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
  rwa [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h'
theorem half_cast_ge {c : ℚ} (h : 1 / 2 ≤ c) : 1 / 2 ≤ (c : ℝ) := by
  have h' : ((1 / 2 : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := Rat.cast_le.mpr h
  rwa [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h'
theorem sumG_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (q : List ℚ) :
    ((sumG gI j c q : ℚ) : ℝ) = gK gI j * lsum q (fun a => beta a (gN gI j) * hp (a + gN gI j + 1) c) := by
  unfold sumG
  split_ifs with h
  · have hc2 : (c : ℝ) ≤ 1 / 2 := half_cast_le h.le
    rw [show Mq j (j + 1 + ge gI) (1 / 2 - c) =
        ((2:ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)) * (1 / 2 - c) ^ (j + 1 + ge gI) /
          ((Nat.factorial (j + 1 + ge gI) : ℕ) : ℚ) from rfl, sumM_eq, lsum_borel, ← lsum_smul_fun]
    refine lsum_congr q fun i => ?_
    have hfact := gK_mul_fact gI j
    have e1 : j + 1 + ge gI + i = i + gN gI j + 1 := by simp only [gN]; ring
    rw [e1, hp, if_pos (by linarith), beta]
    push_cast
    rw [← hfact]
    have : ((i + gN gI j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · have hc2 : 1 / 2 ≤ (c : ℝ) := half_cast_ge (not_lt.mp h)
    rw [lsum_congr q (k := fun _ => 0) fun a => by rw [hp_succ_of_ge hc2, mul_zero], lsum_zero_fun]
    simp
theorem oneG_eq (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneG gI j ρ : ℚ) : ℝ) = gK gI j * oneHv (gN gI j) 0 ρ := by
  induction ρ with
  | nil => simp [oneG, oneHv]
  | cons x ρ ih =>
    have e : oneG gI j (x :: ρ) = sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1) + oneG gI j ρ := rfl
    rw [e]
    push_cast
    rw [ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy)), sumG_eq gI j 0 (by simp),
      sumG_eq gI j x.1 (hρ x (List.mem_cons_self ..))]
    simp only [oneHv, zero_add, Rat.cast_zero]
    ring
theorem oneG_int (gI : Bool) (j : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneG gI j ρ : ℚ) : ℝ) = ∫ t in Ici 0, pf ρ t * gfun gI j t := by
  rw [oneG_eq gI j ρ hρ, ← int_pf_hp ρ hρ (gN gI j) le_rfl, ← integral_const_mul]
  congr 1; funext t; simp only [gfun, add_zero]; ring
def kab (N a b : ℕ) : ℝ := beta b N * beta a (b + N + 1)
theorem convG_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (q1 q2 : List ℚ) :
    ((convG gI j c q1 q2 : ℚ) : ℝ) = gK gI j *
      lsum q1 (fun a => lsum q2 (fun b => kab (gN gI j) a b * hp (a + b + gN gI j + 2) c)) := by
  unfold convG
  split_ifs with h
  · have hc2 : (c : ℝ) ≤ 1 / 2 := half_cast_le h.le
    rw [show Mq j (j + 2 + ge gI) (1 / 2 - c) =
        ((2:ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)) * (1 / 2 - c) ^ (j + 2 + ge gI) /
          ((Nat.factorial (j + 2 + ge gI) : ℕ) : ℚ) from rfl, sumM_eq, lsum_pmul, lsum_borel, ← lsum_smul_fun]
    refine lsum_congr q1 fun a => ?_
    rw [lsum_borel, ← lsum_smul_fun, ← lsum_smul_fun]
    refine lsum_congr q2 fun b => ?_
    have hfact := gK_mul_fact gI j
    have e1 : j + 2 + ge gI + (a + b) = a + b + gN gI j + 2 := by simp only [gN]; ring
    rw [e1, hp, if_pos (by linarith), kab, beta, beta]
    push_cast
    rw [← hfact]
    have h1 : ((b + gN gI j + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((a + (b + gN gI j + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have e2 : a + (b + gN gI j + 1) + 1 = a + b + gN gI j + 2 := by ring
    rw [e2] at h2 ⊢
    field_simp
  · have hc2 : 1 / 2 ≤ (c : ℝ) := half_cast_ge (not_lt.mp h)
    rw [lsum_congr q1 (k := fun _ => 0) fun a => by
      rw [lsum_congr q2 (k := fun _ => 0) fun b => by rw [hp_succ_of_ge hc2, mul_zero], lsum_zero_fun],
      lsum_zero_fun]
    simp
def pairV (N : ℕ) (x y : ℚ × List ℚ) : ℝ :=
  let H := fun (C : ℝ) (q1 q2 : List ℚ) => lsum q1 (fun a => lsum q2 (fun b => kab N a b * hp (a + b + N + 2) C))
  H 0 x.2 y.2 - H x.1 (pshift x.2 x.1) y.2 - H y.1 x.2 (pshift y.2 y.1) + H (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)
theorem pairG_eq (gI : Bool) (j : ℕ) (x y : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (hy : 0 ≤ (y.1:ℝ)) :
    ((pairG gI j x y : ℚ) : ℝ) = gK gI j * pairV (gN gI j) x y := by
  unfold pairG
  push_cast
  rw [convG_eq gI j 0 (by simp), convG_eq gI j x.1 hx, convG_eq gI j y.1 hy,
    convG_eq gI j (x.1 + y.1) (by push_cast; linarith)]
  simp only [pairV, Rat.cast_zero, Rat.cast_add]
  ring
def twoV (N : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℝ := (ρ1.map fun x => (ρ2.map fun y => pairV N x y).sum).sum
theorem rowG_eq (gI : Bool) (j : ℕ) (x : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (ρ2 : List (ℚ × List ℚ))
    (h2 : PcsOK ρ2) :
    ((List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 : ℚ) : ℝ) =
      gK gI j * (ρ2.map fun y => pairV (gN gI j) x y).sum := by
  induction ρ2 with
  | nil => simp
  | cons y ρ2 ih2 =>
    show ((pairG gI j x y + List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 : ℚ) : ℝ) = _
    push_cast
    rw [pairG_eq gI j x y hx (h2 y (List.mem_cons_self ..)), ih2 (fun z hz => h2 z (List.mem_cons_of_mem _ hz))]
    simp only [List.map_cons, List.sum_cons]
    ring
theorem twoG_eq (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoG gI j ρ1 ρ2 : ℚ) : ℝ) = gK gI j * twoV (gN gI j) ρ1 ρ2 := by
  induction ρ1 with
  | nil => simp [twoG, twoV]
  | cons x ρ1 ih =>
    have e : twoG gI j (x :: ρ1) ρ2 =
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + twoG gI j ρ1 ρ2 := rfl
    rw [e]; push_cast
    rw [ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)), twoV, twoV, List.map_cons, List.sum_cons, mul_add,
      rowG_eq gI j x (h1 x (List.mem_cons_self ..)) ρ2 h2]
theorem inner_eq (gI : Bool) (j : ℕ) (ρ2 : List (ℚ × List ℚ)) (h2 : PcsOK ρ2) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t) = gK gI j * oneHv (gN gI j) s ρ2 := by
  rw [← int_pf_hp ρ2 h2 (gN gI j) hs, ← integral_const_mul]
  congr 1; funext t; simp only [gfun]; rw [add_comm s t]; ring
theorem beta_nonneg (a N : ℕ) : 0 ≤ beta a N := by unfold beta; positivity
theorem beta_le_one (a N : ℕ) : beta a N ≤ 1 := by
  unfold beta
  rw [div_le_one (by positivity)]
  have h1 := Nat.factorial_mul_factorial_dvd_factorial_add a N
  have h2 : (a + N).factorial ≤ (a + N + 1).factorial := Nat.factorial_le (Nat.le_succ _)
  have h3 := Nat.le_of_dvd (Nat.factorial_pos _) h1
  exact_mod_cast h3.trans h2
theorem hp_beta_bdd (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ b t, 0 ≤ t → |beta b N * hp (b + N + 1) (t + C)| ≤ 1 := by
  intro b t ht
  rw [abs_mul, abs_of_nonneg (beta_nonneg b N)]
  exact mul_le_one₀ (beta_le_one b N) (abs_nonneg _) (hp_abs_le (by linarith))
theorem adm_beta_hp (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (b : ℕ) : Adm fun t => beta b N * hp (b + N + 1) (t + C) :=
  (adm_hp _ hC).const_mul _
theorem int_pf_lsum_hp (ρ1 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (q : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∫ s in Ici 0, pf ρ1 s * lsum q (fun b => beta b N * hp (b + N + 1) (s + C)) =
      lsum q (fun b => beta b N * oneHv (b + N + 1) C ρ1) := by
  rw [integral_pf_lsum ρ1 q (adm_beta_hp N hC) (hp_beta_bdd N hC)]
  refine lsum_congr q fun b => ?_
  rw [← int_pf_hp ρ1 h1 _ hC, ← integral_const_mul]
  congr 1; funext s; ring
theorem lsum_beta_oneHv (q : List ℚ) (N : ℕ) (C : ℝ) (x : ℚ × List ℚ) (ρ1 : List (ℚ × List ℚ)) :
    lsum q (fun b => beta b N * oneHv (b + N + 1) C (x :: ρ1)) =
      (lsum x.2 (fun a => lsum q (fun b => kab N a b * hp (a + b + N + 2) C)) -
        lsum (pshift x.2 x.1) (fun a => lsum q (fun b => kab N a b * hp (a + b + N + 2) (C + x.1)))) +
      lsum q (fun b => beta b N * oneHv (b + N + 1) C ρ1) := by
  simp only [oneHv, mul_add, mul_sub]
  rw [lsum_add_fun, lsum_sub_fun]
  congr 2
  · rw [lsum_comm]
    refine lsum_congr q fun b => ?_
    rw [← lsum_smul_fun]
    refine lsum_congr x.2 fun a => ?_
    rw [kab, show a + (b + N + 1) + 1 = a + b + N + 2 by ring]; ring
  · rw [lsum_comm]
    refine lsum_congr q fun b => ?_
    rw [← lsum_smul_fun]
    refine lsum_congr _ fun a => ?_
    rw [kab, show a + (b + N + 1) + 1 = a + b + N + 2 by ring]; ring
theorem col_eq (N : ℕ) (y : ℚ × List ℚ) (ρ1 : List (ℚ × List ℚ)) :
    (ρ1.map fun x => pairV N x y).sum =
      lsum y.2 (fun b => beta b N * oneHv (b + N + 1) 0 ρ1) -
        lsum (pshift y.2 y.1) (fun b => beta b N * oneHv (b + N + 1) y.1 ρ1) := by
  induction ρ1 with
  | nil => simp [oneHv, lsum_zero_fun]
  | cons x ρ1 ih =>
    rw [List.map_cons, List.sum_cons, ih, lsum_beta_oneHv, lsum_beta_oneHv]
    simp only [pairV, zero_add]
    rw [show ((y.1 : ℝ) + x.1) = ((x.1 : ℚ) : ℝ) + y.1 by ring]
    ring
theorem list_sum_comm {α β : Type*} (l1 : List α) (l2 : List β) (F : α → β → ℝ) :
    (l1.map fun x => (l2.map fun y => F x y).sum).sum = (l2.map fun y => (l1.map fun x => F x y).sum).sum := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]
theorem adm_lsum_hp (q : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Adm fun s => lsum q (fun b => beta b N * hp (b + N + 1) (s + C)) :=
  adm_lsum q (fun b => adm_beta_hp N hC b) (hp_beta_bdd N hC)
theorem adm_oneHv (N : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) : Adm fun s => oneHv N s ρ := by
  induction ρ with
  | nil => exact ⟨measurable_const, ⟨0, fun t _ => by simp [oneHv]⟩, fun t _ => rfl⟩
  | cons x ρ ih =>
    have hA := adm_lsum_hp x.2 N (C := 0) le_rfl
    have hB := adm_lsum_hp (pshift x.2 x.1) N (hρ x (List.mem_cons_self ..))
    have := (hA.add (hB.const_mul (-1))).add (ih fun y hy => hρ y (List.mem_cons_of_mem _ hy))
    have e : (fun s => oneHv N s (x :: ρ)) = fun t =>
        (lsum x.2 (fun b => beta b N * hp (b + N + 1) (t + 0)) +
          -1 * lsum (pshift x.2 x.1) (fun b => beta b N * hp (b + N + 1) (t + x.1))) + oneHv N t ρ := by
      funext s; simp only [oneHv, add_zero]; ring
    rw [e]; exact this
theorem twoG_int (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoG gI j ρ1 ρ2 : ℚ) : ℝ) = ∫ s in Ici 0, pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t) := by
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun s => gK gI j * (pf ρ1 s * oneHv (gN gI j) s ρ2))
    (fun s hs => by simp only; rw [inner_eq gI j ρ2 h2 hs]; ring), integral_const_mul, twoG_eq gI j ρ1 ρ2 h1 h2]
  congr 1
  rw [twoV, list_sum_comm]
  induction ρ2 with
  | nil => simp [oneHv]
  | cons y ρ2 ih =>
    have h2' : PcsOK ρ2 := fun z hz => h2 z (List.mem_cons_of_mem _ hz)
    have hy : 0 ≤ (y.1 : ℝ) := h2 y (List.mem_cons_self ..)
    have e : (fun s => pf ρ1 s * oneHv (gN gI j) s (y :: ρ2)) = fun s =>
        (pf ρ1 s * lsum y.2 (fun b => beta b (gN gI j) * hp (b + gN gI j + 1) (s + 0)) -
          pf ρ1 s * lsum (pshift y.2 y.1) (fun b => beta b (gN gI j) * hp (b + gN gI j + 1) (s + y.1))) +
          pf ρ1 s * oneHv (gN gI j) s ρ2 := by
      funext s; simp only [oneHv, add_zero]; ring
    rw [e, integral_add, integral_sub, int_pf_lsum_hp ρ1 h1 _ _ le_rfl, int_pf_lsum_hp ρ1 h1 _ _ hy, ← ih h2',
      List.map_cons, List.sum_cons, col_eq]
    · exact intOn_pf_adm ρ1 (adm_lsum_hp _ _ le_rfl)
    · exact intOn_pf_adm ρ1 (adm_lsum_hp _ _ hy)
    · exact (intOn_pf_adm ρ1 (adm_lsum_hp _ _ le_rfl)).sub (intOn_pf_adm ρ1 (adm_lsum_hp _ _ hy))
    · exact intOn_pf_adm ρ1 (adm_oneHv _ ρ2 h2')
def kabc (N a b c : ℕ) : ℝ := kab N b c * beta a (b + c + N + 2)
theorem conv3G_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (q1 q2 q3 : List ℚ) :
    ((conv3G gI j c q1 q2 q3 : ℚ) : ℝ) = gK gI j *
      lsum q1 (fun a => lsum q2 (fun b => lsum q3 (fun d => kabc (gN gI j) a b d * hp (a + b + d + gN gI j + 3) c))) := by
  unfold conv3G
  split_ifs with h
  · have hc2 : (c : ℝ) ≤ 1 / 2 := half_cast_le h.le
    rw [show Mq j (j + 3 + ge gI) (1 / 2 - c) =
        ((2:ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)) * (1 / 2 - c) ^ (j + 3 + ge gI) /
          ((Nat.factorial (j + 3 + ge gI) : ℕ) : ℚ) from rfl, sumM_eq, lsum_pmul, lsum_pmul, lsum_borel,
      ← lsum_smul_fun]
    refine lsum_congr q1 fun a => ?_
    rw [lsum_borel, ← lsum_smul_fun, ← lsum_smul_fun]
    refine lsum_congr q2 fun b => ?_
    rw [lsum_borel, ← lsum_smul_fun, ← lsum_smul_fun, ← lsum_smul_fun]
    refine lsum_congr q3 fun d => ?_
    have hfact := gK_mul_fact gI j
    have e1 : j + 3 + ge gI + (a + b + d) = a + b + d + gN gI j + 3 := by simp only [gN]; ring
    rw [e1, hp, if_pos (by linarith), kabc, kab, beta, beta, beta]
    push_cast
    rw [← hfact]
    have h1 : ((d + gN gI j + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((b + (d + gN gI j + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((a + (b + d + gN gI j + 2) + 1).factorial : ℝ) ≠ 0 := by positivity
    have e2 : b + (d + gN gI j + 1) + 1 = b + d + gN gI j + 2 := by ring
    have e3 : a + (b + d + gN gI j + 2) + 1 = a + b + d + gN gI j + 3 := by ring
    rw [e2] at h2 ⊢
    rw [e3] at h3 ⊢
    field_simp
  · have hc2 : 1 / 2 ≤ (c : ℝ) := half_cast_ge (not_lt.mp h)
    rw [lsum_congr q1 (k := fun _ => 0) fun a => by
      rw [lsum_congr q2 (k := fun _ => 0) fun b => by
        rw [lsum_congr q3 (k := fun _ => 0) fun d => by rw [hp_succ_of_ge hc2, mul_zero], lsum_zero_fun],
        lsum_zero_fun], lsum_zero_fun]
    simp
def pairVAt (N : ℕ) (C : ℝ) (x y : ℚ × List ℚ) (q3 : List ℚ) : ℝ :=
  let H := fun (S : ℝ) (q1 q2 : List ℚ) =>
    lsum q1 (fun a => lsum q2 (fun b => lsum q3 (fun d => kabc N a b d * hp (a + b + d + N + 3) S)))
  H C x.2 y.2 - H (C + x.1) (pshift x.2 x.1) y.2 - H (C + y.1) x.2 (pshift y.2 y.1) +
    H (C + x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)
theorem pairGAt_eq (gI : Bool) (j : ℕ) (c : ℚ) (hc : 0 ≤ (c:ℝ)) (x y : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ))
    (hy : 0 ≤ (y.1:ℝ)) (q3 : List ℚ) :
    ((pairGAt gI j c x y q3 : ℚ) : ℝ) = gK gI j * pairVAt (gN gI j) c x y q3 := by
  unfold pairGAt
  push_cast
  rw [conv3G_eq gI j c hc, conv3G_eq gI j (c + x.1) (by push_cast; linarith),
    conv3G_eq gI j (c + y.1) (by push_cast; linarith),
    conv3G_eq gI j (c + x.1 + y.1) (by push_cast; linarith)]
  simp only [pairVAt, Rat.cast_add]
  ring
def tripleV (N : ℕ) (x y z : ℚ × List ℚ) : ℝ :=
  pairVAt N 0 x y z.2 - pairVAt N z.1 x y (pshift z.2 z.1)
theorem tripleG_eq (gI : Bool) (j : ℕ) (x y z : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (hy : 0 ≤ (y.1:ℝ))
    (hz : 0 ≤ (z.1:ℝ)) :
    ((tripleG gI j x y z : ℚ) : ℝ) = gK gI j * tripleV (gN gI j) x y z := by
  unfold tripleG
  push_cast
  rw [pairGAt_eq gI j 0 (by simp) x y hx hy z.2, pairGAt_eq gI j z.1 hz x y hx hy (pshift z.2 z.1)]
  simp only [tripleV, Rat.cast_zero]
  ring
def threeV (N : ℕ) (ρ1 ρ2 ρ3 : List (ℚ × List ℚ)) : ℝ :=
  (ρ1.map fun x => (ρ2.map fun y => (ρ3.map fun z => tripleV N x y z).sum).sum).sum
theorem row3G_eq (gI : Bool) (j : ℕ) (x y : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ)) (hy : 0 ≤ (y.1:ℝ))
    (ρ3 : List (ℚ × List ℚ)) (h3 : PcsOK ρ3) :
    ((List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 : ℚ) : ℝ) =
      gK gI j * (ρ3.map fun z => tripleV (gN gI j) x y z).sum := by
  induction ρ3 with
  | nil => simp
  | cons z ρ3 ih3 =>
    show ((tripleG gI j x y z + List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 : ℚ) : ℝ) = _
    push_cast
    rw [tripleG_eq gI j x y z hx hy (h3 z (List.mem_cons_self ..)), ih3 (fun w hw => h3 w (List.mem_cons_of_mem _ hw))]
    simp only [List.map_cons, List.sum_cons]
    ring
theorem mid3G_eq (gI : Bool) (j : ℕ) (x : ℚ × List ℚ) (hx : 0 ≤ (x.1:ℝ))
    (ρ2 ρ3 : List (ℚ × List ℚ)) (h2 : PcsOK ρ2) (h3 : PcsOK ρ3) :
    ((List.rec (motive := fun _ => ℚ) 0
        (fun y _ ih2 => List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 : ℚ) : ℝ) =
      gK gI j * (ρ2.map fun y => (ρ3.map fun z => tripleV (gN gI j) x y z).sum).sum := by
  induction ρ2 with
  | nil => simp
  | cons y ρ2 ih2 =>
    show ((List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 +
      List.rec (motive := fun _ => ℚ) 0
        (fun y _ ih2 => List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 : ℚ) : ℝ) = _
    push_cast
    rw [row3G_eq gI j x y hx (h2 y (List.mem_cons_self ..)) ρ3 h3, ih2 (fun w hw => h2 w (List.mem_cons_of_mem _ hw))]
    simp only [List.map_cons, List.sum_cons]
    ring
theorem threeG_eq (gI : Bool) (j : ℕ) (ρ1 ρ2 ρ3 : List (ℚ × List ℚ))
    (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) (h3 : PcsOK ρ3) :
    ((threeG gI j ρ1 ρ2 ρ3 : ℚ) : ℝ) = gK gI j * threeV (gN gI j) ρ1 ρ2 ρ3 := by
  induction ρ1 with
  | nil => simp [threeG, threeV]
  | cons x ρ1 ih =>
    have e : threeG gI j (x :: ρ1) ρ2 ρ3 =
        List.rec (motive := fun _ => ℚ) 0
          (fun y _ ih2 => List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 +
          threeG gI j ρ1 ρ2 ρ3 := rfl
    rw [e]; push_cast
    rw [ih (fun w hw => h1 w (List.mem_cons_of_mem _ hw)), threeV, threeV, List.map_cons, List.sum_cons, mul_add,
      mid3G_eq gI j x (h1 x (List.mem_cons_self ..)) ρ2 ρ3 h2 h3]
def pairHv (N : ℕ) (u : ℝ) (y z : ℚ × List ℚ) : ℝ :=
  let H := fun (C : ℝ) (q2 q3 : List ℚ) =>
    lsum q2 (fun b => lsum q3 (fun d => kab N b d * hp (b + d + N + 2) (u + C)))
  H 0 y.2 z.2 - H y.1 (pshift y.2 y.1) z.2 - H z.1 y.2 (pshift z.2 z.1) +
    H (y.1 + z.1) (pshift y.2 y.1) (pshift z.2 z.1)
def twoHv (N : ℕ) (u : ℝ) (ρ2 ρ3 : List (ℚ × List ℚ)) : ℝ :=
  (ρ2.map fun y => (ρ3.map fun z => pairHv N u y z).sum).sum
theorem col_shift_eq (N : ℕ) (u : ℝ) (z : ℚ × List ℚ) (ρ2 : List (ℚ × List ℚ)) :
    (ρ2.map fun y => pairHv N u y z).sum =
      lsum z.2 (fun d => beta d N * oneHv (d + N + 1) u ρ2) -
        lsum (pshift z.2 z.1) (fun d => beta d N * oneHv (d + N + 1) (u + z.1) ρ2) := by
  induction ρ2 with
  | nil => simp [oneHv, lsum_zero_fun]
  | cons y ρ2 ih =>
    rw [List.map_cons, List.sum_cons, ih, lsum_beta_oneHv, lsum_beta_oneHv]
    simp only [pairHv, add_zero]
    rw [show u + (z.1 : ℝ) + (y.1 : ℝ) = u + ((y.1 : ℝ) + (z.1 : ℝ)) by ring]
    ring
theorem int_pf_oneHv_shift (N : ℕ) (ρ2 ρ3 : List (ℚ × List ℚ)) (h2 : PcsOK ρ2) (h3 : PcsOK ρ3)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ v in Ici 0, pf ρ2 v * oneHv N (u + v) ρ3 = twoHv N u ρ2 ρ3 := by
  rw [twoHv, list_sum_comm]
  induction ρ3 with
  | nil => simp [oneHv]
  | cons z ρ3 ih =>
    have h3' : PcsOK ρ3 := fun w hw => h3 w (List.mem_cons_of_mem _ hw)
    have hz : 0 ≤ (z.1 : ℝ) := h3 z (List.mem_cons_self ..)
    have hA : Adm fun v => lsum z.2 (fun d => beta d N * hp (d + N + 1) (v + u)) := adm_lsum_hp _ _ hu
    have hB : Adm fun v => lsum (pshift z.2 z.1) (fun d => beta d N * hp (d + N + 1) (v + (u + z.1))) :=
      adm_lsum_hp _ _ (add_nonneg hu hz)
    have hR : Adm fun v => oneHv N (u + v) ρ3 := by
      have h0 := adm_oneHv N ρ3 h3'
      obtain ⟨C, hC⟩ := h0.bdd
      exact ⟨h0.meas.comp (measurable_const.add measurable_id), ⟨C, fun v hv => hC (u + v) (by linarith)⟩,
        fun v hv => h0.supp (u + v) (by linarith)⟩
    have e : (fun v => pf ρ2 v * oneHv N (u + v) (z :: ρ3)) = fun v =>
        (pf ρ2 v * lsum z.2 (fun d => beta d N * hp (d + N + 1) (v + u)) -
          pf ρ2 v * lsum (pshift z.2 z.1) (fun d => beta d N * hp (d + N + 1) (v + (u + z.1)))) +
          pf ρ2 v * oneHv N (u + v) ρ3 := by
      funext v
      have e1 : u + v = v + u := by ring
      have e2 : u + v + (z.1 : ℝ) = v + (u + z.1) := by ring
      simp only [oneHv]
      rw [e2, e1]; ring
    rw [e, integral_add, integral_sub, int_pf_lsum_hp ρ2 h2 _ N hu, int_pf_lsum_hp ρ2 h2 _ N (add_nonneg hu hz),
      ih h3', List.map_cons, List.sum_cons, col_shift_eq]
    · exact intOn_pf_adm ρ2 hA
    · exact intOn_pf_adm ρ2 hB
    · exact (intOn_pf_adm ρ2 hA).sub (intOn_pf_adm ρ2 hB)
    · exact intOn_pf_adm ρ2 hR
theorem kab_nonneg (N b d : ℕ) : 0 ≤ kab N b d := mul_nonneg (beta_nonneg _ _) (beta_nonneg _ _)
theorem kab_le_one (N b d : ℕ) : kab N b d ≤ 1 :=
  mul_le_one₀ (beta_le_one _ _) (beta_nonneg _ _) (beta_le_one _ _)
theorem adm_lsum2_hp (q2 q3 : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Adm fun u => lsum q2 (fun b => lsum q3 (fun d => kab N b d * hp (b + d + N + 2) (u + C))) := by
  refine adm_lsum q2 (fun b => ?_) (B := labs q3 * 1) (fun b u hu => ?_)
  · refine adm_lsum q3 (fun d => (adm_hp _ hC).const_mul _) (B := 1) (fun d u hu => ?_)
    rw [abs_mul, abs_of_nonneg (kab_nonneg N b d)]
    exact mul_le_one₀ (kab_le_one N b d) (abs_nonneg _) (hp_abs_le (by linarith))
  · exact lsum_abs_le q3 fun d => by
      rw [abs_mul, abs_of_nonneg (kab_nonneg N b d)]
      exact mul_le_one₀ (kab_le_one N b d) (abs_nonneg _) (hp_abs_le (by linarith))
theorem int_pf_lsum2_hp (ρ1 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (q2 q3 : List ℚ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∫ u in Ici 0, pf ρ1 u * lsum q2 (fun b => lsum q3 (fun d => kab N b d * hp (b + d + N + 2) (u + C))) =
      lsum q2 (fun b => lsum q3 (fun d => kab N b d * oneHv (b + d + N + 2) C ρ1)) := by
  rw [integral_pf_lsum ρ1 q2 (fun b => adm_lsum q3 (fun d => (adm_hp _ hC).const_mul _) (B := 1) (fun d u hu => by
        rw [abs_mul, abs_of_nonneg (kab_nonneg N b d)]
        exact mul_le_one₀ (kab_le_one N b d) (abs_nonneg _) (hp_abs_le (by linarith))))
      (B := labs q3 * 1) (fun b u hu => lsum_abs_le q3 fun d => by
        rw [abs_mul, abs_of_nonneg (kab_nonneg N b d)]
        exact mul_le_one₀ (kab_le_one N b d) (abs_nonneg _) (hp_abs_le (by linarith)))]
  refine lsum_congr q2 fun b => ?_
  rw [integral_pf_lsum ρ1 q3 (fun d => (adm_hp _ hC).const_mul _) (B := 1) (fun d u hu => by
    rw [abs_mul, abs_of_nonneg (kab_nonneg N b d)]
    exact mul_le_one₀ (kab_le_one N b d) (abs_nonneg _) (hp_abs_le (by linarith)))]
  refine lsum_congr q3 fun d => ?_
  rw [← int_pf_hp ρ1 h1 _ hC, ← integral_const_mul]
  congr 1; funext u; ring
theorem lsum2_kab_oneHv (q2 q3 : List ℚ) (N : ℕ) (C : ℝ) (x : ℚ × List ℚ) (ρ1 : List (ℚ × List ℚ)) :
    lsum q2 (fun b => lsum q3 (fun d => kab N b d * oneHv (b + d + N + 2) C (x :: ρ1))) =
      (lsum x.2 (fun a => lsum q2 (fun b => lsum q3 (fun d => kabc N a b d * hp (a + b + d + N + 3) C))) -
        lsum (pshift x.2 x.1) (fun a => lsum q2 (fun b => lsum q3 (fun d => kabc N a b d * hp (a + b + d + N + 3) (C + x.1))))) +
      lsum q2 (fun b => lsum q3 (fun d => kab N b d * oneHv (b + d + N + 2) C ρ1)) := by
  have step : ∀ (q : List ℚ) (S : ℝ),
      lsum q2 (fun b => lsum q3 (fun d => kab N b d * lsum q (fun a => beta a (b + d + N + 2) * hp (a + (b + d + N + 2) + 1) S))) =
        lsum q (fun a => lsum q2 (fun b => lsum q3 (fun d => kabc N a b d * hp (a + b + d + N + 3) S))) := by
    intro q S
    trans lsum q2 (fun b => lsum q (fun a => lsum q3 (fun d => kabc N a b d * hp (a + b + d + N + 3) S)))
    · refine lsum_congr q2 fun b => ?_
      rw [lsum_comm]
      refine lsum_congr q3 fun d => ?_
      rw [← lsum_smul_fun]
      refine lsum_congr q fun a => ?_
      rw [kabc, show a + (b + d + N + 2) + 1 = a + b + d + N + 3 by ring]; ring
    · rw [lsum_comm]
  simp only [oneHv, mul_add, mul_sub]
  simp_rw [lsum_add_fun, lsum_sub_fun]
  rw [step x.2 C, step (pshift x.2 x.1) (C + x.1)]
theorem int_pf_pairHv (ρ1 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (N : ℕ) (y z : ℚ × List ℚ)
    (hy : 0 ≤ (y.1 : ℝ)) (hz : 0 ≤ (z.1 : ℝ)) :
    ∫ u in Ici 0, pf ρ1 u * pairHv N u y z = (ρ1.map fun x => tripleV N x y z).sum := by
  have h00 := adm_lsum2_hp y.2 z.2 N (C := 0) le_rfl
  have h10 := adm_lsum2_hp (pshift y.2 y.1) z.2 N hy
  have h01 := adm_lsum2_hp y.2 (pshift z.2 z.1) N hz
  have h11 := adm_lsum2_hp (pshift y.2 y.1) (pshift z.2 z.1) N (add_nonneg hy hz)
  have e : (fun u => pf ρ1 u * pairHv N u y z) = fun u =>
      ((pf ρ1 u * lsum y.2 (fun b => lsum z.2 (fun d => kab N b d * hp (b + d + N + 2) (u + 0))) -
        pf ρ1 u * lsum (pshift y.2 y.1) (fun b => lsum z.2 (fun d => kab N b d * hp (b + d + N + 2) (u + y.1)))) -
        pf ρ1 u * lsum y.2 (fun b => lsum (pshift z.2 z.1) (fun d => kab N b d * hp (b + d + N + 2) (u + z.1)))) +
        pf ρ1 u * lsum (pshift y.2 y.1) (fun b => lsum (pshift z.2 z.1) (fun d => kab N b d * hp (b + d + N + 2) (u + (y.1 + z.1)))) := by
    funext u; simp only [pairHv]; ring
  rw [e, integral_add, integral_sub, integral_sub,
    int_pf_lsum2_hp ρ1 h1 _ _ N le_rfl, int_pf_lsum2_hp ρ1 h1 _ _ N hy,
    int_pf_lsum2_hp ρ1 h1 _ _ N hz, int_pf_lsum2_hp ρ1 h1 _ _ N (add_nonneg hy hz)]
  · clear e h00 h10 h01 h11 h1
    induction ρ1 with
    | nil => simp [oneHv, lsum_zero_fun]
    | cons x ρ1 ih =>
      rw [List.map_cons, List.sum_cons, ← ih,
        lsum2_kab_oneHv, lsum2_kab_oneHv, lsum2_kab_oneHv, lsum2_kab_oneHv]
      unfold tripleV pairVAt; dsimp only
      simp only [zero_add,
        show (y.1 : ℝ) + (x.1 : ℝ) = (x.1 : ℝ) + (y.1 : ℝ) by ring,
        show (z.1 : ℝ) + (x.1 : ℝ) = (x.1 : ℝ) + (z.1 : ℝ) by ring,
        show (y.1 : ℝ) + (z.1 : ℝ) + (x.1 : ℝ) = (z.1 : ℝ) + (x.1 : ℝ) + (y.1 : ℝ) by ring,
        show (z.1 : ℝ) + (y.1 : ℝ) = (y.1 : ℝ) + (z.1 : ℝ) by ring]
      abel
  · exact intOn_pf_adm ρ1 h00
  · exact intOn_pf_adm ρ1 h10
  · exact (intOn_pf_adm ρ1 h00).sub (intOn_pf_adm ρ1 h10)
  · exact intOn_pf_adm ρ1 h01
  · exact ((intOn_pf_adm ρ1 h00).sub (intOn_pf_adm ρ1 h10)).sub (intOn_pf_adm ρ1 h01)
  · exact intOn_pf_adm ρ1 h11
theorem adm_pairHv (N : ℕ) (y z : ℚ × List ℚ) (hy : 0 ≤ (y.1 : ℝ)) (hz : 0 ≤ (z.1 : ℝ)) :
    Adm fun u => pairHv N u y z := by
  have h00 := adm_lsum2_hp y.2 z.2 N (C := 0) le_rfl
  have h10 := adm_lsum2_hp (pshift y.2 y.1) z.2 N hy
  have h01 := adm_lsum2_hp y.2 (pshift z.2 z.1) N hz
  have h11 := adm_lsum2_hp (pshift y.2 y.1) (pshift z.2 z.1) N (add_nonneg hy hz)
  have e : (fun u => pairHv N u y z) = fun u =>
      ((lsum y.2 (fun b => lsum z.2 (fun d => kab N b d * hp (b + d + N + 2) (u + 0))) +
        -1 * lsum (pshift y.2 y.1) (fun b => lsum z.2 (fun d => kab N b d * hp (b + d + N + 2) (u + y.1)))) +
        -1 * lsum y.2 (fun b => lsum (pshift z.2 z.1) (fun d => kab N b d * hp (b + d + N + 2) (u + z.1)))) +
        lsum (pshift y.2 y.1) (fun b => lsum (pshift z.2 z.1) (fun d => kab N b d * hp (b + d + N + 2) (u + (y.1 + z.1)))) := by
    funext u; simp only [pairHv]; ring
  rw [e]; exact ((h00.add (h10.const_mul (-1))).add (h01.const_mul (-1))).add h11
theorem adm_list_sum {α : Type*} (l : List α) {F : α → ℝ → ℝ} (hF : ∀ a ∈ l, Adm (F a)) :
    Adm fun u => (l.map fun a => F a u).sum := by
  induction l with
  | nil => exact ⟨measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => rfl⟩
  | cons a l ih =>
    have e : (fun u => ((a :: l).map fun x => F x u).sum) = fun u => F a u + (l.map fun x => F x u).sum := by
      funext u; simp
    rw [e]; exact (hF a (List.mem_cons_self ..)).add (ih fun x hx => hF x (List.mem_cons_of_mem _ hx))
theorem integral_pf_list_sum {α : Type*} (ρ1 : List (ℚ × List ℚ)) (l : List α) {F : α → ℝ → ℝ}
    (hF : ∀ a ∈ l, Adm (F a)) :
    ∫ u in Ici 0, pf ρ1 u * (l.map fun a => F a u).sum =
      (l.map fun a => ∫ u in Ici 0, pf ρ1 u * F a u).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : (fun u => pf ρ1 u * ((a :: l).map fun x => F x u).sum) =
        fun u => pf ρ1 u * F a u + pf ρ1 u * (l.map fun x => F x u).sum := by
      funext u; simp [mul_add]
    rw [e, integral_add (intOn_pf_adm ρ1 (hF a (List.mem_cons_self ..)))
      (intOn_pf_adm ρ1 (adm_list_sum l fun x hx => hF x (List.mem_cons_of_mem _ hx))),
      ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
    simp
theorem threeG_int (gI : Bool) (j : ℕ) (ρ1 ρ2 ρ3 : List (ℚ × List ℚ))
    (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) (h3 : PcsOK ρ3) :
    ((threeG gI j ρ1 ρ2 ρ3 : ℚ) : ℝ) =
      ∫ u in Ici 0, pf ρ1 u * ∫ v in Ici 0, pf ρ2 v * ∫ t in Ici 0, pf ρ3 t * gfun gI j (u + v + t) := by
  have hin : ∀ u ∈ Ici (0 : ℝ),
      pf ρ1 u * (∫ v in Ici 0, pf ρ2 v * ∫ t in Ici 0, pf ρ3 t * gfun gI j (u + v + t)) =
      gK gI j * (pf ρ1 u * twoHv (gN gI j) u ρ2 ρ3) := by
    intro u hu
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun v => gK gI j * (pf ρ2 v * oneHv (gN gI j) (u + v) ρ3))
      (fun v hv => by simp only; rw [inner_eq gI j ρ3 h3 (add_nonneg hu hv)]; ring),
      integral_const_mul, int_pf_oneHv_shift (gN gI j) ρ2 ρ3 h2 h3 hu]
    ring
  rw [setIntegral_congr_fun measurableSet_Ici hin, integral_const_mul, threeG_eq gI j ρ1 ρ2 ρ3 h1 h2 h3]
  congr 1
  unfold twoHv threeV
  rw [integral_pf_list_sum ρ1 ρ2 (fun y hy => adm_list_sum ρ3 fun z hz => adm_pairHv _ y z (h2 y hy) (h3 z hz))]
  have hmap : ∀ y ∈ ρ2, (∫ u in Ici 0, pf ρ1 u * (ρ3.map fun z => pairHv (gN gI j) u y z).sum) =
      (ρ3.map fun z => (ρ1.map fun x => tripleV (gN gI j) x y z).sum).sum := by
    intro y hy
    rw [integral_pf_list_sum ρ1 ρ3 (fun z hz => adm_pairHv _ y z (h2 y hy) (h3 z hz))]
    congr 1
    exact List.map_congr_left fun z hz => int_pf_pairHv ρ1 h1 _ y z (h2 y hy) (h3 z hz)
  rw [List.map_congr_left hmap]
  have h12 : ∀ (l1 l2 l3 : List (ℚ × List ℚ)) (G : (ℚ × List ℚ) → (ℚ × List ℚ) → (ℚ × List ℚ) → ℝ),
      (l1.map fun x => (l2.map fun y => (l3.map fun z => G x y z).sum).sum).sum =
      (l2.map fun y => (l3.map fun z => (l1.map fun x => G x y z).sum).sum).sum := by
    intro l1 l2 l3 G
    rw [list_sum_comm l1 l2]
    congr 1
    exact List.map_congr_left fun y _ => list_sum_comm l1 l3 (fun x z => G x y z)
  exact h12 ρ1 ρ2 ρ3 (tripleV (gN gI j))
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSCombQ
section Src_Distinct67_WPF_MomDSInt
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def eA (d r : ℕ) : (Fin d → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (d + r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv)
theorem eA_apply (d r : ℕ) (x : (Fin d → ℝ) × (Fin r → ℝ)) : eA d r x = Fin.append x.1 x.2 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  | right j =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
theorem eA_mp (d r : ℕ) : MeasurePreserving (eA d r) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin r => ℝ))
theorem integral_append {d r : ℕ} {F : (Fin (d + r) → ℝ) → ℝ} (hF : Integrable F) :
    Integrable (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, F (Fin.append u v)) ∧
      ∫ w, F w = ∫ u : Fin d → ℝ, ∫ v : Fin r → ℝ, F (Fin.append u v) := by
  have hmp := eA_mp d r
  have hFe : Integrable (F ∘ eA d r) ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin r → ℝ))) :=
    (hmp.integrable_comp_emb (eA d r).measurableEmbedding).mpr hF
  have hcomp : (F ∘ eA d r) = fun x => F (Fin.append x.1 x.2) := by
    funext x; simp only [Function.comp_apply, eA_apply]
  rw [hcomp] at hFe
  refine ⟨hFe.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' F]
  simp_rw [eA_apply]
  exact integral_prod (fun x : (Fin d → ℝ) × (Fin r → ℝ) => F (Fin.append x.1 x.2)) hFe
theorem append_mem_Ici {k m : ℕ} (y : Fin k → ℝ) (z : Fin m → ℝ) :
    Fin.append y z ∈ Ici (0 : Fin (k + m) → ℝ) ↔ y ∈ Ici 0 ∧ z ∈ Ici 0 := by
  simp only [mem_Ici, Pi.le_def, Pi.zero_apply]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd m i), fun j => by simpa using h (Fin.natAdd k j)⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right j => simpa using h2 j
theorem setIntegral_Ici_append {k m : ℕ} (G : (Fin (k + m) → ℝ) → ℝ) (hG : IntegrableOn G (Ici 0)) :
    ∫ x in Ici 0, G x = ∫ y in Ici (0 : Fin k → ℝ), ∫ z in Ici (0 : Fin m → ℝ), G (Fin.append y z) := by
  rw [← integral_indicator measurableSet_Ici, (integral_append (hG.integrable_indicator measurableSet_Ici)).2,
    ← integral_indicator measurableSet_Ici]
  congr 1; funext y
  by_cases hy : y ∈ Ici (0 : Fin k → ℝ)
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ici]
    congr 1; funext z
    by_cases hz : z ∈ Ici (0 : Fin m → ℝ)
    · rw [indicator_of_mem ((append_mem_Ici y z).mpr ⟨hy, hz⟩), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz ((append_mem_Ici y z).mp h).2), indicator_of_notMem hz]
  · rw [indicator_of_notMem hy]
    rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)]
    rw [indicator_of_notMem (fun h => hy ((append_mem_Ici y z).mp h).1)]
    rfl
theorem setIntegral_Ici_perm {r : ℕ} (F : (Fin r → ℝ) → ℝ) (π : Equiv.Perm (Fin r)) :
    ∫ u in Ici (0 : Fin r → ℝ), F (fun i => u (π i)) = ∫ u in Ici (0 : Fin r → ℝ), F u := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) π.symm
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π.symm
  have he : ∀ u : Fin r → ℝ, e u = fun i => u (π i) := by
    intro u; funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin r => ℝ) π.symm u (π i)
    simpa using this
  have hmem : ∀ u : Fin r → ℝ, (fun i => u (π i)) ∈ Ici (0 : Fin r → ℝ) ↔ u ∈ Ici 0 := by
    intro u
    simp only [mem_Ici, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have : (fun u => (Ici (0 : Fin r → ℝ)).indicator (fun u => F (fun i => u (π i))) u) =
      fun u => (Ici (0 : Fin r → ℝ)).indicator F (e u) := by
    funext u
    rw [he]
    by_cases h : u ∈ Ici (0 : Fin r → ℝ)
    · rw [indicator_of_mem h, indicator_of_mem ((hmem u).mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hmem u).mp h'))]
  rw [this]
  exact hmp.integral_comp' (f := e) _
theorem exists_perm_of_card_eq {n : ℕ} (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π i ∈ T ↔ i ∈ S := by
  classical
  have e1 : { x // x ∈ S } ≃ { x // x ∈ T } := Fintype.equivOfCardEq (by simp [h])
  have hc : Fintype.card { x // ¬x ∈ S } = Fintype.card { x // ¬x ∈ T } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h]
  have e2 : { x // ¬x ∈ S } ≃ { x // ¬x ∈ T } := Fintype.equivOfCardEq hc
  refine ⟨Equiv.subtypeCongr e1 e2, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have : Equiv.subtypeCongr e1 e2 i = e1 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [this]; exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).2⟩
  · have : Equiv.subtypeCongr e1 e2 i = e2 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [this]; exact ⟨fun h' => absurd h' (e2 ⟨i, hi⟩).2, fun h' => absurd h' hi⟩
theorem setIntegral_Ici_fin0 (H : (Fin 0 → ℝ) → ℝ) : ∫ x in Ici (0 : Fin 0 → ℝ), H x = H 0 := by
  have : Ici (0 : Fin 0 → ℝ) = univ := eq_univ_of_forall fun x => by intro i; exact Fin.elim0 i
  rw [this, Measure.restrict_univ, MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]
theorem setIntegral_Ici_fin1 (H : (Fin 1 → ℝ) → ℝ) :
    ∫ x in Ici (0 : Fin 1 → ℝ), H x = ∫ t in Ici (0 : ℝ), H (fun _ => t) := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' ((Ici (0 : Fin 1 → ℝ)).indicator H)
  refine h.symm.trans ?_
  congr 1; funext t
  have e : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := rfl
  rw [e]
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (show (fun _ => t) ∈ Ici (0 : Fin 1 → ℝ) from fun _ => ht),
      indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
  · rw [indicator_of_notMem (show (fun _ => t) ∉ Ici (0 : Fin 1 → ℝ) from fun h => ht (h 0)),
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from ht)]
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSInt
section Src_Distinct67_WPF_MomDSBlock
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def wS {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : Fin n → ℝ) : ℝ :=
  if w = 0 then 1
  else if w = 1 then 1 / 2 - ∑ i ∈ Sᶜ, x i + (∑ i ∈ Sᶜ, x i) ^ 2 / 2 - ∑ i ∈ Sᶜ, x i ^ 2
  else ∑ i ∈ Sᶜ, x i
def Lam {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * φ (∑ i ∈ S, x i)
def bval : BD → (ℝ → ℝ) → ℝ
  | BD.a α, φ => (α : ℝ) * φ 0
  | BD.r s ρ, φ => (s : ℝ) * ∫ t in Ici 0, pf ρ t * φ t
  | BD.r2 s ρ1 ρ2, φ => (s : ℝ) * ∫ u in Ici 0, pf ρ1 u * ∫ v in Ici 0, pf ρ2 v * φ (u + v)
def BlockOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → Lam F S w φ = bval (bdata L S.card w) φ) ∧
    (∀ k w s ρ, bdata L k w = BD.r s ρ → PcsOK ρ) ∧
    (∀ k w s ρ1 ρ2, bdata L k w = BD.r2 s ρ1 ρ2 → PcsOK ρ1 ∧ PcsOK ρ2)
theorem w0_zero : w0 0 = 1 := rfl
theorem w0_one : w0 1 = 1 / 2 := rfl
theorem w0_two : w0 2 = 0 := rfl
theorem wJ_zero : wJ 0 = [1] := rfl
theorem wJ_one : wJ 1 = [1 / 2, -1, -1 / 2] := rfl
theorem wJ_two : wJ 2 = [0, 1] := rfl
theorem w0_cast (w : ℕ) (hw : w < 3) : ((w0 w : ℚ) : ℝ) = if w = 0 then 1 else if w = 1 then 1 / 2 else 0 := by
  interval_cases w <;> simp [w0_zero, w0_one, w0_two]
theorem wS_univ {n : ℕ} (w : ℕ) (hw : w < 3) (x : Fin n → ℝ) : wS Finset.univ w x = ((w0 w : ℚ) : ℝ) := by
  rw [w0_cast w hw]; simp [wS]
theorem intOn_Ici_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hb : ∀ x ∈ Ici (0 : Fin n → ℝ), |G x| ≤ C) (hs : ∀ x ∈ Ici (0 : Fin n → ℝ), G x ≠ 0 → ∀ i, x i ≤ R) :
    IntegrableOn G (Ici 0) := by
  have h1 : IntegrableOn ((Ici (0 : Fin n → ℝ)).indicator G) (Ici 0) := by
    refine integrableOn_Ici_of_bdd (C := max C 0) (R := R)
      (hG.indicator measurableSet_Ici).aestronglyMeasurable (fun x _ => ?_) (fun x hx => ?_)
    · by_cases h : x ∈ Ici (0 : Fin n → ℝ)
      · rw [indicator_of_mem h]; exact (hb x h).trans (le_max_left _ _)
      · rw [indicator_of_notMem h]; simp
    · have h : x ∈ Ici (0 : Fin n → ℝ) := by
        by_contra h; exact hx (indicator_of_notMem h _)
      rw [indicator_of_mem h] at hx
      exact fun i => ⟨h i, hs x h hx i⟩
  exact h1.congr_fun (fun x hx => indicator_of_mem hx _) measurableSet_Ici
theorem mem_Ici_iff {n : ℕ} (x : Fin n → ℝ) : x ∈ Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [mem_Ici, Pi.le_def]
theorem sum_nonneg_of_Ici {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ)) (S : Finset (Fin n)) :
    0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg fun i _ => (mem_Ici_iff x).mp hx i
theorem wS_measurable {n : ℕ} (S : Finset (Fin n)) (w : ℕ) : Measurable (wS S w) := by
  unfold wS
  split_ifs
  · exact measurable_const
  · fun_prop
  · fun_prop
theorem wS_abs_le {n : ℕ} (S : Finset (Fin n)) (w : ℕ) {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ))
    (hs : ∑ i, x i ≤ 1) : |wS S w x| ≤ 4 := by
  have h0 : ∀ i, 0 ≤ x i := (mem_Ici_iff x).mp hx
  have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
  have hX1 : ∑ i ∈ Sᶜ, x i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i).trans hs
  have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ1 : ∑ i ∈ Sᶜ, x i ^ 2 ≤ (∑ i ∈ Sᶜ, x i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x i * x j) (fun j _ => mul_nonneg (h0 i) (h0 j)) hi
  unfold wS
  split_ifs
  · norm_num
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> linarith
theorem blockOK_E : BlockOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => by simp [bdata] at h, fun k w s r1 r2 h => by simp [bdata] at h⟩
  have hS : S = Finset.univ := Subsingleton.elim _ _
  subst hS
  rw [Lam, setIntegral_Ici_fin0, wS_univ w hw]
  simp [bdata, bval]
theorem intOn_pf_cont (ps : List (ℚ × List ℚ)) {h : ℝ → ℝ} (hh : Continuous h) (hps : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) :
    IntegrableOn (fun t => pf ps t * h t) (Ici 0) := by
  obtain ⟨M, hM⟩ := pf_bdd ps
  obtain ⟨Mh, hMh⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine intOn_Ici_of_bdd ((pf_measurable ps).mul hh.measurable) (R := 1) (C := M * Mh) (fun t ht0 ht1 => ?_)
    (fun t ht => ?_)
  · rw [abs_mul]
    have := hMh t ⟨ht0, ht1⟩; rw [Real.norm_eq_abs] at this
    exact mul_le_mul (hM t) this (abs_nonneg _) ((abs_nonneg _).trans (hM t))
  · suffices pf ps t = 0 by rw [this, zero_mul]
    clear hM
    induction ps with
    | nil => rfl
    | cons x ps ih =>
      rw [pf_cons, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)), pc,
        if_neg (fun h => by linarith [h.2, hps x (List.mem_cons_self ..)]), add_zero]
theorem momJ_eq (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (q : List ℚ) :
    ((momJ ps q : ℚ) : ℝ) = ∫ t in Ici 0, pf ps t * pe q t := by
  induction ps with
  | nil => simp [momJ]
  | cons x ps ih =>
    have e : momJ (x :: ps) q = pintM (pmul x.2 q) 0 x.1 + momJ ps q := rfl
    have hx := hps x (List.mem_cons_self ..)
    have e2 : (fun t => pf (x :: ps) t * pe q t) = fun t => pc x.1 x.2 t * pe q t + pf ps t * pe q t := by
      funext t; rw [pf_cons]; ring
    rw [e, Rat.cast_add, ih (fun y hy => hps y (List.mem_cons_of_mem _ hy))
      (fun y hy => hps1 y (List.mem_cons_of_mem _ hy)), e2, integral_add, pintM_eq]
    · congr 1
      rw [setIntegral_Ici_eq_interval hx (fun t ht => by
        rw [pc, if_neg (fun h => not_le.mpr ht h.2), zero_mul])]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      simp only [pc, if_pos (show 0 ≤ t ∧ t ≤ (x.1 : ℝ) from ht), pe_pmul, pow_zero, one_mul]
    · have := intOn_pf_cont [x] (pe_continuous q) (fun y hy => by
        rw [List.mem_singleton] at hy; rw [hy]; exact hps1 x (List.mem_cons_self ..))
      simp only [pf_cons, pf_nil, add_zero] at this; exact this
    · exact intOn_pf_cont ps (pe_continuous q) (fun y hy => hps1 y (List.mem_cons_of_mem _ hy))
theorem wJ_eq (w : ℕ) (hw : w < 3) (t : ℝ) :
    wS (∅ : Finset (Fin 1)) w (fun _ => t) = pe (wJ w) t := by
  interval_cases w <;> simp [wS, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
theorem finset_fin1 (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  rcases Finset.eq_empty_or_nonempty S with h | ⟨i, hi⟩
  · exact Or.inl h
  · right; ext j
    simp only [Finset.mem_univ, iff_true]
    rwa [Subsingleton.elim j i]
theorem blockOK_J (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (σ : ℝ → ℝ)
    (hσ : ∀ t, 0 < t → σ t = pf ps t) : BlockOK (LD.J ps) (fun x : Fin 1 → ℝ => σ (x 0)) := by
  have hae : ∀ G : ℝ → ℝ, ∫ t in Ici 0, σ t * G t = ∫ t in Ici 0, pf ps t * G t := by
    intro G
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hσ t ht]
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdata] at h⟩
  · rw [Lam, setIntegral_Ici_fin1]
    rcases finset_fin1 S with rfl | rfl
    · simp only [Finset.sum_empty, Finset.card_empty]
      rw [show bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) from rfl, bval,
        momJ_eq ps hps hps1, ← hae, ← integral_mul_const]
      congr 1; funext t; rw [wJ_eq w hw]
    · rw [Finset.card_univ, Fintype.card_fin, show bdata (LD.J ps) 1 w = BD.r (w0 w) ps from rfl, bval, ← hae,
        ← integral_const_mul]
      congr 1; funext t
      rw [wS_univ w hw]
      have : ∑ i ∈ (Finset.univ : Finset (Fin 1)), (fun _ : Fin 1 => t) i = t := by simp
      rw [this]; ring
  · cases k with
    | zero => simp [bdata] at h
    | succ k =>
      simp only [bdata, BD.r.injEq] at h
      rw [← h.2]; exact hps
theorem pf_scalePcs (c : ℚ) (ps : List (ℚ × List ℚ)) (t : ℝ) :
    pf (scalePcs c ps) t = (c : ℝ) * pf ps t := by
  induction ps with
  | nil => simp [scalePcs]
  | cons x ps ih =>
    have e : scalePcs c (x :: ps) = (x.1, pscale c x.2) :: scalePcs c ps := rfl
    rw [e, pf_cons, pf_cons, ih, pc, pc]
    split_ifs
    · rw [pe_pscale]; ring
    · ring
theorem pf_append (l1 l2 : List (ℚ × List ℚ)) (t : ℝ) : pf (l1 ++ l2) t = pf l1 t + pf l2 t := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => rw [List.cons_append, pf_cons, pf_cons, ih]; ring
theorem pcsOK_scalePcs (c : ℚ) (ps : List (ℚ × List ℚ)) (h : PcsOK ps) : PcsOK (scalePcs c ps) := by
  induction ps with
  | nil => intro x hx; simp [scalePcs] at hx
  | cons a ps ih =>
    intro x hx
    have e : scalePcs c (a :: ps) = (a.1, pscale c a.2) :: scalePcs c ps := rfl
    rw [e, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h a (List.mem_cons_self ..)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
theorem pcsOK_append {l1 l2 : List (ℚ × List ℚ)} (h1 : PcsOK l1) (h2 : PcsOK l2) : PcsOK (l1 ++ l2) := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx
theorem pf_zero_gt1 (ps : List (ℚ × List ℚ)) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) {t : ℝ} (ht : 1 < t) : pf ps t = 0 := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    rw [pf_cons, ih (fun y hy => hps1 y (List.mem_cons_of_mem _ hy)), pc,
      if_neg (fun h => by linarith [h.2, hps1 x (List.mem_cons_self ..)]), add_zero]
theorem setIntegral_Ici_fin2 (G : (Fin 2 → ℝ) → ℝ) (hG : IntegrableOn G (Ici 0)) :
    ∫ x in Ici (0 : Fin 2 → ℝ), G x = ∫ u in Ici (0 : ℝ), ∫ v in Ici (0 : ℝ), G (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) := by
  rw [setIntegral_Ici_append (k := 1) (m := 1) G hG, setIntegral_Ici_fin1]
  refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
  rw [setIntegral_Ici_fin1]
theorem append_fin1_0 (u v : ℝ) : Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 2) = u :=
  Fin.append_left (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 1)
theorem append_fin1_1 (u v : ℝ) : Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (1 : Fin 2) = v :=
  Fin.append_right (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) (0 : Fin 1)
theorem finset_fin2 (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
theorem intOn_fin2_pf (ps1 ps2 : List (ℚ × List ℚ)) (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1)
    {H : (Fin 2 → ℝ) → ℝ} (hHm : Measurable H) {C : ℝ} (hHb : ∀ x ∈ Ici (0 : Fin 2 → ℝ), |H x| ≤ C) :
    IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * H x) (Ici 0) := by
  obtain ⟨M1, hM1⟩ := pf_bdd ps1
  obtain ⟨M2, hM2⟩ := pf_bdd ps2
  refine intOn_Ici_box (C := M1 * M2 * max C 0) (R := 1)
    ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul hHm)
    (fun x hx => ?_) (fun x _ hne i => ?_)
  · rw [abs_mul, abs_mul]
    have h1 := hM1 (x 0); have h2 := hM2 (x 1); have h3 := (hHb x hx).trans (le_max_left C 0)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3 (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
  · fin_cases i
    · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
    · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
theorem setIntegral_Ici_fin2_ae (ps1 ps2 : List (ℚ × List ℚ)) (σ1 σ2 : ℝ → ℝ)
    (hσ1 : ∀ t, 0 < t → σ1 t = pf ps1 t) (hσ2 : ∀ t, 0 < t → σ2 t = pf ps2 t)
    (G : (Fin 2 → ℝ) → ℝ) :
    ∫ x in Ici (0 : Fin 2 → ℝ), (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * G x =
      ∫ x in Ici (0 : Fin 2 → ℝ), (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * G x := by
  have h0 : ∀ i : Fin 2, MeasureTheory.volume {x : Fin 2 → ℝ | x i = 0} = 0 := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure ℝ)) i
    have hs : {x : Fin 2 → ℝ | x i = 0} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) i) ⁻¹' ({0} ×ˢ Set.univ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      rfl
    rw [hs]
    show (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = 0
    rw [hmp.measure_preimage (MeasurableSet.nullMeasurableSet ((measurableSet_singleton 0).prod MeasurableSet.univ)),
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ x ∂(volume.restrict (Ici (0 : Fin 2 → ℝ))), 0 < x 0 ∧ 0 < x 1 := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
      have h00 : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 := ae_iff.mpr (by simpa using h0 0)
      have h01 : ∀ᵐ x : Fin 2 → ℝ, x 1 ≠ 0 := ae_iff.mpr (by simpa using h0 1)
      exact h00.and h01
    filter_upwards [hne] with x ⟨hx0, hx1⟩ hxI
    exact ⟨lt_of_le_of_ne ((mem_Ici_iff x).mp hxI 0) hx0.symm, lt_of_le_of_ne ((mem_Ici_iff x).mp hxI 1) hx1.symm⟩
  refine setIntegral_congr_ae measurableSet_Ici ?_
  filter_upwards [ae_restrict_iff' measurableSet_Ici |>.mp hae] with x hx _
  obtain ⟨hpos0, hpos1⟩ := hx (by assumption)
  rw [hσ1 _ hpos0, hσ2 _ hpos1, hσ1 _ hpos1, hσ2 _ hpos0]
theorem int_prod_pf (ps1 ps2 : List (ℚ × List ℚ)) (h1 : PcsOK ps1) (h2 : PcsOK ps2)
    (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1) (q1 q2 : List ℚ) :
    ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (pe q1 (x 0) * pe q2 (x 1)) =
      ((momJ ps1 q1 : ℚ) : ℝ) * ((momJ ps2 q2 : ℚ) : ℝ) := by
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous q1).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous q2).continuousOn
  have hInt : IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe q1 (x 0) * pe q2 (x 1))) (Ici 0) := by
    obtain ⟨B1, hB1⟩ := pf_bdd ps1
    obtain ⟨B2, hB2⟩ := pf_bdd ps2
    refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
      ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
        (((pe_continuous q1).measurable.comp (measurable_pi_apply 0)).mul
          ((pe_continuous q2).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
    · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
      · have h0 := (mem_Ici_iff x).mp hx
        have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
        have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
          (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
          (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
      · push_neg at hle
        have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
          by_cases h0 : x 0 ≤ 1
          · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
          · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
        rw [hz, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
          (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
    · fin_cases i
      · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
      · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
  rw [setIntegral_Ici_fin2 _ hInt]
  have hin : ∀ u, ∫ v in Ici (0 : ℝ),
      pf ps1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
      pf ps2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
      (pe q1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
       pe q2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1)) =
      (pf ps1 u * pe q1 u) * ((momJ ps2 q2 : ℚ) : ℝ) := by
    intro u
    simp only [append_fin1_0, append_fin1_1]
    rw [momJ_eq ps2 h2 h2b, ← integral_const_mul]
    congr 1; funext v; ring
  simp_rw [hin]
  rw [integral_mul_const, ← momJ_eq ps1 h1 h1b]
theorem blockOK_J2 (ps1 ps2 : List (ℚ × List ℚ)) (h1 : PcsOK ps1) (h2 : PcsOK ps2)
    (h1b : ∀ x ∈ ps1, (x.1 : ℝ) ≤ 1) (h2b : ∀ x ∈ ps2, (x.1 : ℝ) ≤ 1)
    (σ1 σ2 : ℝ → ℝ) (hσ1 : ∀ t, 0 < t → σ1 t = pf ps1 t) (hσ2 : ∀ t, 0 < t → σ2 t = pf ps2 t) :
    BlockOK (LD.J2 ps1 ps2) (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => ?_⟩
  · have hS_eq : Lam (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) S w φ =
        ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) := by
      unfold Lam
      rw [show (fun x : Fin 2 → ℝ => (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * wS S w x * φ (∑ i ∈ S, x i)) =
          fun x => (σ1 (x 0) * σ2 (x 1) + σ1 (x 1) * σ2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) from funext fun x => by ring]
      exact setIntegral_Ici_fin2_ae ps1 ps2 σ1 σ2 hσ1 hσ2 _
    rw [hS_eq]
    obtain ⟨Cφ, hCφ⟩ := hφ.bdd
    have hHalf : ∀ (pa pb : List (ℚ × List ℚ)), (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
        IntegrableOn (fun x : Fin 2 → ℝ => pf pa (x 0) * pf pb (x 1) * (wS S w x * φ (∑ i ∈ S, x i))) (Ici 0) := by
      intro pa pb ha hb
      obtain ⟨Ba, hBa⟩ := pf_bdd pa
      obtain ⟨Bb, hBb⟩ := pf_bdd pb
      refine intOn_Ici_box (C := Ba * Bb * (8 * max Cφ 0)) (R := 1)
        ((((pf_measurable pa).comp (measurable_pi_apply 0)).mul ((pf_measurable pb).comp (measurable_pi_apply 1))).mul
          ((wS_measurable S w).mul (hφ.meas.comp (by fun_prop)))) (fun x hx => ?_) (fun x _ hne i => ?_)
      · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
        · have h0 := (mem_Ici_iff x).mp hx
          have hw8 : |wS S w x| ≤ 8 := by
            have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
            have hX2 : ∑ i ∈ Sᶜ, x i ≤ 2 := by
              calc ∑ i ∈ Sᶜ, x i ≤ ∑ i : Fin 2, x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
                _ = x 0 + x 1 := Fin.sum_univ_two x
                _ ≤ 2 := by linarith
            have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            have hQ2 : ∑ i ∈ Sᶜ, x i ^ 2 ≤ 2 := by
              calc ∑ i ∈ Sᶜ, x i ^ 2 ≤ ∑ i : Fin 2, x i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
                _ = x 0 ^ 2 + x 1 ^ 2 := Fin.sum_univ_two _
                _ ≤ 2 := by nlinarith [h0 0, h0 1, hle.1, hle.2]
            unfold wS; split_ifs
            · norm_num
            · rw [abs_le]; constructor <;> nlinarith
            · rw [abs_le]; constructor <;> linarith
          have hφb := (hCφ _ (sum_nonneg_of_Ici hx S)).trans (le_max_left Cφ 0)
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hBa _) (hBb _) (abs_nonneg _) ((abs_nonneg _).trans (hBa 0)))
            (mul_le_mul hw8 hφb (abs_nonneg _) (by norm_num)) (by positivity)
            (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
        · push_neg at hle
          have hz : pf pa (x 0) * pf pb (x 1) = 0 := by
            by_cases h0 : x 0 ≤ 1
            · rw [pf_zero_gt1 pb hb (hle h0), mul_zero]
            · rw [pf_zero_gt1 pa ha (not_le.mp h0), zero_mul]
          rw [hz, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
            (mul_nonneg (by norm_num) (le_max_right Cφ 0))
      · fin_cases i
        · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pa ha (not_le.mp hgt)]; ring)
        · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pb hb (not_le.mp hgt)]; ring)
    have hSwap : ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)) =
        ∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) *
          (wS S w (fun i => x (Equiv.swap 0 1 i)) * φ (∑ i ∈ S, x (Equiv.swap 0 1 i))) := by
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using
        (setIntegral_Ici_perm (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)))
          (Equiv.swap (0 : Fin 2) 1)).symm
    have hSplit : ∫ x in Ici (0 : Fin 2 → ℝ),
        (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i)) =
        (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (wS S w x * φ (∑ i ∈ S, x i))) +
        (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) := by
      have e : (fun x : Fin 2 → ℝ => (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS S w x * φ (∑ i ∈ S, x i))) =
          fun x => pf ps1 (x 0) * pf ps2 (x 1) * (wS S w x * φ (∑ i ∈ S, x i)) +
            pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i)) := by funext x; ring
      have h2' : IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) (Ici 0) := by
        have h' := hHalf ps2 ps1 h2b h1b
        have e' : (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS S w x * φ (∑ i ∈ S, x i))) =
            fun x => pf ps2 (x 0) * pf ps1 (x 1) * (wS S w x * φ (∑ i ∈ S, x i)) := by funext x; ring
        rwa [e']
      rw [e, integral_add (hHalf ps1 ps2 h1b h2b) h2']
    rcases finset_fin2 S with rfl | rfl | rfl | rfl
    ·
      rw [hSplit, hSwap]
      have hsym : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) = wS ∅ w x := by
        intro x; unfold wS; simp only [Finset.compl_empty, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
        split_ifs <;> ring
      simp_rw [Finset.sum_empty, hsym]
      rw [← two_mul, Finset.card_empty, show bdata (LD.J2 ps1 ps2) 0 w = BD.a (momJ2 ps1 ps2 w) from rfl, bval]
      have econst : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (wS ∅ w x * φ 0)) =
          fun x => (pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ w x) * φ 0 := by funext x; ring
      rw [econst, integral_mul_const, ← mul_assoc]
      congr 1
      interval_cases w
      ·
        have ew : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 0 x) =
            fun x => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)) := by
          funext x; simp [wS, wJ_zero, pe_cons]
        rw [ew, int_prod_pf ps1 ps2 h1 h2 h1b h2b, show momJ2 ps1 ps2 0 = 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) from rfl]
        push_cast; ring
      ·
        have ew : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) 1 x =
            pe (wJ 1) (x 0) * pe (wJ 0) (x 1) + pe (wJ 0) (x 0) * pe (wJ 1) (x 1) -
            1 / 2 * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)) + pe (wJ 2) (x 0) * pe (wJ 2) (x 1) := by
          intro x; simp [wS, Fin.sum_univ_two, wJ_zero, wJ_one, wJ_two, pe_cons]; ring
        have hI : ∀ a b : ℕ, IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ a) (x 0) * pe (wJ b) (x 1))) (Ici 0) := by
          intro a b
          obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ a)).continuousOn
          obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ b)).continuousOn
          obtain ⟨B1, hB1⟩ := pf_bdd ps1; obtain ⟨B2, hB2⟩ := pf_bdd ps2
          refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
            ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
              (((pe_continuous (wJ a)).measurable.comp (measurable_pi_apply 0)).mul
                ((pe_continuous (wJ b)).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
          · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
            · have h0 := (mem_Ici_iff x).mp hx
              have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
              have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
              rw [abs_mul, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
                (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
                (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
            · push_neg at hle
              have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
                by_cases h0 : x 0 ≤ 1
                · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
                · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
              rw [hz, zero_mul, abs_zero]
              exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
                (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
          · fin_cases i
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
        have ef : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 1 x) = fun x =>
            ((pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 1) (x 0) * pe (wJ 0) (x 1)) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 1) (x 1))) -
              1 / 2 * (pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 0) (x 1)))) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 2) (x 0) * pe (wJ 2) (x 1)) := by
          funext x; rw [ew]; ring
        rw [ef, integral_add, integral_sub, integral_add, integral_const_mul,
          int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          show momJ2 ps1 ps2 1 = 2 * (momJ ps1 (wJ 1) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 1) -
            1 / 2 * momJ ps1 (wJ 0) * momJ ps2 (wJ 0) + momJ ps1 (wJ 2) * momJ ps2 (wJ 2)) from rfl]
        · push_cast; ring
        · exact hI 1 0
        · exact hI 0 1
        · exact (hI 1 0).add (hI 0 1)
        · exact (hI 0 0).const_mul _
        · exact ((hI 1 0).add (hI 0 1)).sub ((hI 0 0).const_mul _)
        · exact hI 2 2
      ·
        have ew : ∀ x : Fin 2 → ℝ, wS (∅ : Finset (Fin 2)) 2 x =
            pe (wJ 2) (x 0) * pe (wJ 0) (x 1) + pe (wJ 0) (x 0) * pe (wJ 2) (x 1) := by
          intro x; simp [wS, Fin.sum_univ_two, wJ_zero, wJ_two, pe_cons]
        have hI : ∀ a b : ℕ, IntegrableOn (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ a) (x 0) * pe (wJ b) (x 1))) (Ici 0) := by
          intro a b
          obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ a)).continuousOn
          obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ b)).continuousOn
          obtain ⟨B1, hB1⟩ := pf_bdd ps1; obtain ⟨B2, hB2⟩ := pf_bdd ps2
          refine intOn_Ici_box (C := B1 * B2 * (max M1 0 * max M2 0)) (R := 1)
            ((((pf_measurable ps1).comp (measurable_pi_apply 0)).mul ((pf_measurable ps2).comp (measurable_pi_apply 1))).mul
              (((pe_continuous (wJ a)).measurable.comp (measurable_pi_apply 0)).mul
                ((pe_continuous (wJ b)).measurable.comp (measurable_pi_apply 1)))) (fun x hx => ?_) (fun x _ hne i => ?_)
          · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
            · have h0 := (mem_Ici_iff x).mp hx
              have e1 := hM1 (x 0) ⟨h0 0, hle.1⟩; rw [Real.norm_eq_abs] at e1
              have e2 := hM2 (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs] at e2
              rw [abs_mul, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 0)))
                (mul_le_mul (e1.trans (le_max_left M1 0)) (e2.trans (le_max_left M2 0)) (abs_nonneg _) (le_max_right M1 0))
                (by positivity) (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
            · push_neg at hle
              have hz : pf ps1 (x 0) * pf ps2 (x 1) = 0 := by
                by_cases h0 : x 0 ≤ 1
                · rw [pf_zero_gt1 ps2 h2b (hle h0), mul_zero]
                · rw [pf_zero_gt1 ps1 h1b (not_le.mp h0), zero_mul]
              rw [hz, zero_mul, abs_zero]
              exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hB1 0)) ((abs_nonneg _).trans (hB2 0)))
                (mul_nonneg (le_max_right M1 0) (le_max_right M2 0))
          · fin_cases i
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps1 h1b (not_le.mp hgt)]; ring)
            · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 ps2 h2b (not_le.mp hgt)]; ring)
        have ef : (fun x : Fin 2 → ℝ => pf ps1 (x 0) * pf ps2 (x 1) * wS ∅ 2 x) = fun x =>
            pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 2) (x 0) * pe (wJ 0) (x 1)) +
              pf ps1 (x 0) * pf ps2 (x 1) * (pe (wJ 0) (x 0) * pe (wJ 2) (x 1)) := by
          funext x; rw [ew]; ring
        rw [ef, integral_add (hI 2 0) (hI 0 2), int_prod_pf ps1 ps2 h1 h2 h1b h2b, int_prod_pf ps1 ps2 h1 h2 h1b h2b,
          show momJ2 ps1 ps2 2 = 2 * (momJ ps1 (wJ 2) * momJ ps2 (wJ 0) + momJ ps1 (wJ 0) * momJ ps2 (wJ 2)) from rfl]
        push_cast; ring
    ·
      rw [Finset.card_singleton, show bdata (LD.J2 ps1 ps2) 1 w =
          BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) from rfl, bval, Rat.cast_one, one_mul]
      have hcomp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      have hw0 : ∀ x : Fin 2 → ℝ, wS ({0} : Finset (Fin 2)) w x = pe (wJ w) (x 1) := by
        intro x; interval_cases w <;> simp [wS, hcomp, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
      have hterm : ∀ (pa pb : List (ℚ × List ℚ)), PcsOK pb → (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          ∫ x in Ici (0 : Fin 2 → ℝ), pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * ∫ u in Ici 0, pf pa u * φ u := by
        intro pa pb hpb hap hbp
        rw [setIntegral_Ici_fin2 _ (hHalf pa pb hap hbp)]
        have hin : ∀ u, ∫ v in Ici (0 : ℝ),
            pf pa (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
            pf pb (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
            (wS {0} w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
              φ (∑ i ∈ ({0} : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * (pf pa u * φ u) := by
          intro u
          simp only [Finset.sum_singleton, hw0, append_fin1_0, append_fin1_1]
          rw [momJ_eq pb hpb hbp, ← integral_mul_const]
          congr 1; funext v; ring
        simp_rw [hin]
        rw [integral_const_mul]
      rw [hSplit]
      have h2eq : (fun x : Fin 2 → ℝ => pf ps1 (x 1) * pf ps2 (x 0) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) =
          fun x => pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by
        funext x; ring
      rw [h2eq, hterm ps1 ps2 h2 h1b h2b, hterm ps2 ps1 h1 h2b h1b]
      have e : (fun t => pf (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) t * φ t) =
          fun t => ((momJ ps2 (wJ w) : ℚ) : ℝ) * (pf ps1 t * φ t) + ((momJ ps1 (wJ w) : ℚ) : ℝ) * (pf ps2 t * φ t) := by
        funext t; rw [pf_append, pf_scalePcs, pf_scalePcs]; ring
      rw [e, integral_add ((intOn_pf_adm ps1 hφ).const_mul _) ((intOn_pf_adm ps2 hφ).const_mul _),
        integral_const_mul, integral_const_mul]
    ·
      have hSwapS : ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) *
            (wS ({1} : Finset (Fin 2)) w x * φ (∑ i ∈ ({1} : Finset (Fin 2)), x i)) =
          ∫ x in Ici (0 : Fin 2 → ℝ),
            (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) *
              (wS ({0} : Finset (Fin 2)) w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by
        rw [← setIntegral_Ici_perm _ (Equiv.swap (0 : Fin 2) 1)]
        congr 1; funext x
        have hcomp1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
        have hcomp0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
        have hws : wS ({1} : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) = wS ({0} : Finset (Fin 2)) w x := by
          unfold wS; simp [hcomp1, hcomp0]
        simp only [Finset.sum_singleton, Equiv.swap_apply_left, Equiv.swap_apply_right, hws]
        ring
      rw [hSwapS, Finset.card_singleton, show bdata (LD.J2 ps1 ps2) 1 w =
          BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) from rfl, bval, Rat.cast_one, one_mul]
      have hcomp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      have hw0 : ∀ x : Fin 2 → ℝ, wS ({0} : Finset (Fin 2)) w x = pe (wJ w) (x 1) := by
        intro x; interval_cases w <;> simp [wS, hcomp, wJ_zero, wJ_one, wJ_two, pe_cons] <;> ring
      have hHalf0 : ∀ (pa pb : List (ℚ × List ℚ)), (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          IntegrableOn (fun x : Fin 2 → ℝ => pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) (Ici 0) := by
        intro pa pb ha hb
        obtain ⟨Ba, hBa⟩ := pf_bdd pa; obtain ⟨Bb, hBb⟩ := pf_bdd pb
        obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_continuous (wJ w)).continuousOn
        refine intOn_Ici_box (C := Ba * Bb * (max Mw 0 * max Cφ 0)) (R := 1)
          ((((pf_measurable pa).comp (measurable_pi_apply 0)).mul ((pf_measurable pb).comp (measurable_pi_apply 1))).mul
            ((wS_measurable {0} w).mul (hφ.meas.comp (by fun_prop)))) (fun x hx => ?_) (fun x _ hne i => ?_)
        · by_cases hle : x 0 ≤ 1 ∧ x 1 ≤ 1
          · have h0 := (mem_Ici_iff x).mp hx
            have e1 := hMw (x 1) ⟨h0 1, hle.2⟩; rw [Real.norm_eq_abs, ← hw0 x] at e1
            have e2 := (hCφ _ (sum_nonneg_of_Ici hx {0})).trans (le_max_left Cφ 0)
            rw [abs_mul, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hBa _) (hBb _) (abs_nonneg _) ((abs_nonneg _).trans (hBa 0)))
              (mul_le_mul (e1.trans (le_max_left Mw 0)) e2 (abs_nonneg _) (le_max_right Mw 0)) (by positivity)
              (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
          · push_neg at hle
            have hz : pf pa (x 0) * pf pb (x 1) = 0 := by
              by_cases h0 : x 0 ≤ 1
              · rw [pf_zero_gt1 pb hb (hle h0), mul_zero]
              · rw [pf_zero_gt1 pa ha (not_le.mp h0), zero_mul]
            rw [hz, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hBa 0)) ((abs_nonneg _).trans (hBb 0)))
              (mul_nonneg (le_max_right Mw 0) (le_max_right Cφ 0))
        · fin_cases i
          · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pa ha (not_le.mp hgt)]; ring)
          · by_contra hgt; dsimp at hgt; exact hne (by rw [pf_zero_gt1 pb hb (not_le.mp hgt)]; ring)
      have hterm0 : ∀ (pa pb : List (ℚ × List ℚ)), PcsOK pb → (∀ x ∈ pa, (x.1 : ℝ) ≤ 1) → (∀ x ∈ pb, (x.1 : ℝ) ≤ 1) →
          ∫ x in Ici (0 : Fin 2 → ℝ), pf pa (x 0) * pf pb (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * ∫ u in Ici 0, pf pa u * φ u := by
        intro pa pb hpb hap hbp
        rw [setIntegral_Ici_fin2 _ (hHalf0 pa pb hap hbp)]
        have hin : ∀ u, ∫ v in Ici (0 : ℝ),
            pf pa (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
            pf pb (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
            (wS {0} w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
              φ (∑ i ∈ ({0} : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
            ((momJ pb (wJ w) : ℚ) : ℝ) * (pf pa u * φ u) := by
          intro u
          simp only [Finset.sum_singleton, hw0, append_fin1_0, append_fin1_1]
          rw [momJ_eq pb hpb hbp, ← integral_mul_const]
          congr 1; funext v; ring
        simp_rw [hin]
        rw [integral_const_mul]
      have hSplit0 : ∫ x in Ici (0 : Fin 2 → ℝ),
          (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) =
          (∫ x in Ici (0 : Fin 2 → ℝ), pf ps1 (x 0) * pf ps2 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) +
          (∫ x in Ici (0 : Fin 2 → ℝ), pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) := by
        have e : (fun x : Fin 2 → ℝ => (pf ps1 (x 0) * pf ps2 (x 1) + pf ps1 (x 1) * pf ps2 (x 0)) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i))) =
            fun x => pf ps1 (x 0) * pf ps2 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) +
              pf ps2 (x 0) * pf ps1 (x 1) * (wS {0} w x * φ (∑ i ∈ ({0} : Finset (Fin 2)), x i)) := by funext x; ring
        rw [e, integral_add (hHalf0 ps1 ps2 h1b h2b) (hHalf0 ps2 ps1 h2b h1b)]
      rw [hSplit0, hterm0 ps1 ps2 h2 h1b h2b, hterm0 ps2 ps1 h1 h2b h1b]
      have e : (fun t => pf (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) t * φ t) =
          fun t => ((momJ ps2 (wJ w) : ℚ) : ℝ) * (pf ps1 t * φ t) + ((momJ ps1 (wJ w) : ℚ) : ℝ) * (pf ps2 t * φ t) := by
        funext t; rw [pf_append, pf_scalePcs, pf_scalePcs]; ring
      rw [e, integral_add ((intOn_pf_adm ps1 hφ).const_mul _) ((intOn_pf_adm ps2 hφ).const_mul _),
        integral_const_mul, integral_const_mul]
    ·
      rw [hSplit, hSwap]
      have hsym : ∀ x : Fin 2 → ℝ, wS (Finset.univ : Finset (Fin 2)) w (fun i => x (Equiv.swap 0 1 i)) *
          φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), x (Equiv.swap 0 1 i)) =
          wS Finset.univ w x * φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), x i) := by
        intro x; rw [wS_univ w hw, wS_univ w hw, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
      simp_rw [hsym]
      rw [← two_mul, Finset.card_univ, Fintype.card_fin,
        show bdata (LD.J2 ps1 ps2) 2 w = BD.r2 (2 * w0 w) ps1 ps2 from rfl, bval]
      rw [setIntegral_Ici_fin2 _ (hHalf ps1 ps2 h1b h2b)]
      have hin : ∀ u, ∫ v in Ici (0 : ℝ),
          pf ps1 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 0) *
          pf ps2 (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) 1) *
          (wS Finset.univ w (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) *
            φ (∑ i ∈ (Finset.univ : Finset (Fin 2)), Fin.append (fun _ : Fin 1 => u) (fun _ : Fin 1 => v) i)) =
          ((w0 w : ℚ) : ℝ) * (pf ps1 u * ∫ v in Ici 0, pf ps2 v * φ (u + v)) := by
        intro u
        simp only [wS_univ w hw, Fin.sum_univ_two, append_fin1_0, append_fin1_1]
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; funext v; ring
      simp_rw [hin]
      rw [integral_const_mul]; push_cast; ring
  · cases k with
    | zero => simp [bdata] at h
    | succ k' =>
      cases k' with
      | zero =>
        change BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) = BD.r s ρ at h
        injection h with _ h2'
        rw [← h2']
        exact pcsOK_append (pcsOK_scalePcs _ _ h1) (pcsOK_scalePcs _ _ h2)
      | succ _ =>
        change BD.r2 (2 * w0 w) ps1 ps2 = BD.r s ρ at h
        exact absurd h (by simp)
  · cases k with
    | zero => simp [bdata] at h
    | succ k' =>
      cases k' with
      | zero =>
        change BD.r 1 (scalePcs (momJ ps2 (wJ w)) ps1 ++ scalePcs (momJ ps1 (wJ w)) ps2) = BD.r2 s r1 r2 at h
        exact absurd h (by simp)
      | succ _ =>
        change BD.r2 (2 * w0 w) ps1 ps2 = BD.r2 s r1 r2 at h
        injection h with _ h1' h2'
        rw [← h1', ← h2']
        exact ⟨h1, h2⟩
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlock
section Src_Distinct67_WPF_MomDSBlockA
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def kfun (κ : List ℚ) (s r : ℝ) : ℝ := if s + r ≤ 1 / 2 then pe κ (s + r) else 0
theorem pe_affine (κ : List ℚ) (hκ : κ.length ≤ 2) (y : ℝ) :
    pe κ y = ((peval κ 0 : ℚ) : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * y := by
  match κ, hκ with
  | [], _ => simp [peval]
  | [a], _ => simp [peval, pe_cons]
  | [a, b], _ => simp [peval, pe_cons]; ring
theorem pe_simpI (κ : List ℚ) (E : ℕ) (s : ℝ) :
    pe (simpI κ E) s = 1 / ((E : ℝ) + 1) * ((peval κ 0 : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * s) *
      (1 / 2 - s) ^ (E + 1) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) / ((E : ℝ) + 2) * (1 / 2 - s) ^ (E + 2) := by
  simp only [simpI, pe_padd, pe_pscale, pe_pmul, pe_ppow, pe_cons, pe_nil]
  push_cast; ring
theorem kfun_bdd (κ : List ℚ) : ∃ M, 0 ≤ M ∧ ∀ s r, 0 ≤ s → 0 ≤ r → |kfun κ s r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (pe_continuous κ).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s r hs hr => ?_⟩
  unfold kfun; split_ifs with h
  · have := hM (s + r) ⟨by linarith, h⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · simp
theorem kfun_measurable (κ : List ℚ) (s : ℝ) : Measurable (kfun κ s) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ((pe_continuous κ).measurable.comp (by fun_prop))
    measurable_const
theorem kfun_zero_of_gt (κ : List ℚ) {s r : ℝ} (h : 1 / 2 < s + r) : kfun κ s r = 0 := by
  unfold kfun; rw [if_neg (not_le.mpr h)]
theorem simpI_eq (κ : List ℚ) (hκ : κ.length ≤ 2) (E : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ∫ r in Ici 0, r ^ E * kfun κ s r = pe (simpI κ E) s := by
  rw [setIntegral_Ici_eq_interval (R := 1 / 2 - s) (by linarith)
    (fun t ht => by rw [kfun_zero_of_gt κ (by linarith), mul_zero])]
  have e : ∫ r in (0:ℝ)..(1 / 2 - s), r ^ E * kfun κ s r =
      ∫ r in (0:ℝ)..(1 / 2 - s), ((((peval κ 0 : ℚ) : ℝ) + ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * s) * r ^ E +
        ((peval κ 1 - peval κ 0 : ℚ) : ℝ) * r ^ (E + 1)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith)] at hr
    simp only [kfun, if_pos (show s + r ≤ 1 / 2 by linarith [hr.2]), pe_affine κ hκ]
    ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, pe_simpI]
  · generalize ((peval κ 0 : ℚ) : ℝ) = A
    generalize ((peval κ 1 - peval κ 0 : ℚ) : ℝ) = B
    push_cast
    have h1 : ((E : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((E : ℝ) + 1 + 1) ≠ 0 := by positivity
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    field_simp
    ring
  · exact ((continuous_pow E).const_mul _).intervalIntegrable _ _
  · exact ((continuous_pow (E + 1)).const_mul _).intervalIntegrable _ _
def kphi (κ : List ℚ) (s : ℝ) (e : ℕ) (r : ℝ) : ℝ := if 0 ≤ r then r ^ e * kfun κ s r else 0
theorem kphi_meas (κ : List ℚ) (s : ℝ) (e : ℕ) : Measurable (kphi κ s e) :=
  Measurable.ite measurableSet_Ici ((measurable_id.pow_const e).mul (kfun_measurable κ s)) measurable_const
theorem kphi_bdd (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) (e : ℕ) : ∃ C, ∀ y, |kphi κ s e y| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := kfun_bdd κ
  refine ⟨M, fun y => ?_⟩
  unfold kphi; split_ifs with hy
  · by_cases h : s + y ≤ 1 / 2
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hy _)]
      have : y ^ e ≤ 1 := pow_le_one₀ hy (by linarith)
      calc y ^ e * |kfun κ s y| ≤ 1 * M := mul_le_mul this (hM s y hs hy) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [kfun_zero_of_gt κ (not_le.mp h)]; simp [hM0]
  · simp [hM0]
theorem kphi_supp (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) (e : ℕ) : ∀ y, 1 / 2 < y → kphi κ s e y = 0 := by
  intro y hy
  unfold kphi
  rw [if_pos (by linarith), kfun_zero_of_gt κ (by linarith), mul_zero]
theorem sum_Ici_nonneg {m : ℕ} {z : Fin m → ℝ} (hz : z ∈ Ici (0 : Fin m → ℝ)) : 0 ≤ ∑ i, z i :=
  Finset.sum_nonneg fun i _ => (mem_Ici_iff z).mp hz i
theorem dir_pow (κ : List ℚ) (d e : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ i, z i) * (∑ i, z i) ^ e =
      1 / (d.factorial : ℝ) * ∫ r in Ici 0, r ^ (d + e) * kfun κ s r := by
  have h := Raw.dirichlet_sum d (fun _ => 0) (kphi κ s e) (kphi_meas κ s e) (kphi_bdd κ hs e)
    ⟨1 / 2, kphi_supp κ hs e⟩
  simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one,
    Finset.sum_const_zero, zero_add] at h
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun z => kphi κ s e (∑ i, z i)) (fun z hz => by
    simp only [kphi, if_pos (sum_Ici_nonneg hz)]; ring), h,
    setIntegral_congr_fun measurableSet_Ici (f := fun y => y ^ d * kphi κ s e y)
      (g := fun r => r ^ (d + e) * kfun κ s r) (fun y hy => by
        simp only [kphi, if_pos (show (0:ℝ) ≤ y from hy), pow_add]; ring)]
  try ring
theorem dir_sq (κ : List ℚ) (d : ℕ) (i : Fin (d + 1)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ j, z j) * z i ^ 2 =
      2 / ((d + 2).factorial : ℝ) * ∫ r in Ici 0, r ^ (d + 2) * kfun κ s r := by
  have h := Raw.dirichlet_sum d (Pi.single i 2) (kphi κ s 0) (kphi_meas κ s 0) (kphi_bdd κ hs 0)
    ⟨1 / 2, kphi_supp κ hs 0⟩
  have hp : ∀ z : Fin (d + 1) → ℝ, ∏ j, z j ^ (Pi.single i 2 : Fin (d + 1) → ℕ) j = z i ^ 2 := by
    intro z
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
    simp
  have hf : ∏ j, (((Pi.single i 2 : Fin (d + 1) → ℕ) j).factorial : ℝ) = 2 := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
    simp
  have hs2 : ∑ j, (Pi.single i 2 : Fin (d + 1) → ℕ) j = 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
  simp only [hp, hf, hs2] at h
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun z => z i ^ 2 * kphi κ s 0 (∑ j, z j)) (fun z hz => by
    simp only [kphi, if_pos (sum_Ici_nonneg hz), pow_zero, one_mul]; ring), h,
    setIntegral_congr_fun measurableSet_Ici (f := fun y => y ^ (2 + d) * kphi κ s 0 y)
      (g := fun r => r ^ (d + 2) * kfun κ s r) (fun y hy => by
        simp only [kphi, if_pos (show (0:ℝ) ≤ y from hy), pow_zero, one_mul]; rw [add_comm 2 d])]
  rw [add_comm 2 d]
theorem wS_zero {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : wS S 0 x = 1 := by simp [wS]
theorem wS_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    wS S 1 x = 1 / 2 - ∑ i ∈ Sᶜ, x i + (∑ i ∈ Sᶜ, x i) ^ 2 / 2 - ∑ i ∈ Sᶜ, x i ^ 2 := by simp [wS]
theorem wS_two {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : wS S 2 x = ∑ i ∈ Sᶜ, x i := by simp [wS]
def Psi (κ : List ℚ) (m w : ℕ) (s : ℝ) : ℝ :=
  ∫ z in Ici (0 : Fin m → ℝ), kfun κ s (∑ i, z i) * wS (∅ : Finset (Fin m)) w z
theorem intOn_kfun_mul {m : ℕ} (κ : List ℚ) {s : ℝ} (hs : 0 ≤ s) {g : (Fin m → ℝ) → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ z ∈ Ici (0 : Fin m → ℝ), ∑ i, z i ≤ 1 / 2 → |g z| ≤ B) :
    IntegrableOn (fun z => kfun κ s (∑ i, z i) * g z) (Ici 0) := by
  obtain ⟨M, hM0, hM⟩ := kfun_bdd κ
  refine intOn_Ici_box (C := M * |B|) (R := 1 / 2) (((kfun_measurable κ s).comp (by fun_prop)).mul hg)
    (fun z hz => ?_) (fun z hz hne i => ?_)
  · by_cases h : s + ∑ i, z i ≤ 1 / 2
    · rw [abs_mul]
      exact mul_le_mul (hM s _ hs (sum_Ici_nonneg hz)) ((hB z hz (by linarith)).trans (le_abs_self B))
        (abs_nonneg _) hM0
    · rw [kfun_zero_of_gt κ (not_le.mp h)]; simp; positivity
  · have h : s + ∑ i, z i ≤ 1 / 2 := by
      by_contra h; exact hne (by rw [kfun_zero_of_gt κ (not_le.mp h), zero_mul])
    have h0 := (mem_Ici_iff z).mp hz
    have : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    linarith
theorem Psi_eq (κ : List ℚ) (hκ : κ.length ≤ 2) (m w : ℕ) (hw : w < 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Psi κ m w s = pe (simpPsi κ m w) s := by
  cases m with
  | zero =>
    rw [Psi, setIntegral_Ici_fin0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, kfun, if_pos hs1]
    rw [show (∅ : Finset (Fin 0)) = Finset.univ from Subsingleton.elim _ _, wS_univ w hw]
    show _ = pe (pscale (w0 w) κ) s
    rw [pe_pscale]; ring
  | succ d =>
    have hZ : ∀ z : Fin (d + 1) → ℝ, ∑ i ∈ (∅ : Finset (Fin (d + 1)))ᶜ, z i = ∑ i, z i := by
      intro z; rw [Finset.compl_empty]
    have hQ : ∀ z : Fin (d + 1) → ℝ, ∑ i ∈ (∅ : Finset (Fin (d + 1)))ᶜ, z i ^ 2 = ∑ i, z i ^ 2 := by
      intro z; rw [Finset.compl_empty]
    have hI : ∀ e, ∫ z in Ici (0 : Fin (d + 1) → ℝ), kfun κ s (∑ i, z i) * (∑ i, z i) ^ e =
        1 / (d.factorial : ℝ) * pe (simpI κ (d + e)) s := fun e => by rw [dir_pow κ d e hs0, simpI_eq κ hκ _ hs0 hs1]
    have hInt : ∀ e, IntegrableOn (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ i, z i) * (∑ i, z i) ^ e) (Ici 0) :=
      fun e => intOn_kfun_mul κ hs0 (by fun_prop) (B := 1) fun z hz h => by
        rw [abs_of_nonneg (pow_nonneg (sum_Ici_nonneg hz) _)]
        exact pow_le_one₀ (sum_Ici_nonneg hz) (by linarith)
    have hIntQ : ∀ i : Fin (d + 1), IntegrableOn (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ j, z j) * z i ^ 2) (Ici 0) :=
      fun i => intOn_kfun_mul κ hs0 (by fun_prop) (B := 1) fun z hz h => by
        have h0 := (mem_Ici_iff z).mp hz
        have : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h0 i]
    have hc : ((((Nat.factorial d : ℕ) : ℚ))⁻¹ : ℚ) = 1 / (d.factorial : ℚ) := by ring
    interval_cases w
    ·
      rw [Psi]
      simp only [wS_zero, mul_one]
      have := hI 0; simp only [pow_zero, mul_one, add_zero] at this
      rw [this]
      show _ = pe (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (simpI κ d)) s
      rw [pe_pscale]; push_cast; ring
    ·
      rw [Psi]
      have e : (fun z : Fin (d + 1) → ℝ => kfun κ s (∑ i, z i) * wS (∅ : Finset (Fin (d + 1))) 1 z) =
          fun z => (1 / 2 * (kfun κ s (∑ i, z i) * (∑ i, z i) ^ 0) - kfun κ s (∑ i, z i) * (∑ i, z i) ^ 1 +
            1 / 2 * (kfun κ s (∑ i, z i) * (∑ i, z i) ^ 2)) - ∑ i, kfun κ s (∑ j, z j) * z i ^ 2 := by
        funext z
        rw [wS_one, hZ, hQ, ← Finset.mul_sum]
        ring
      rw [e, integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun i _ => hIntQ i), hI 0, hI 1, hI 2]
      · simp only [dir_sq κ d _ hs0, simpI_eq κ hκ _ hs0 hs1, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        show _ = pe (padd (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (padd (padd (pscale (1 / 2) (simpI κ d))
          (pscale (-1) (simpI κ (d + 1)))) (pscale (1 / 2) (simpI κ (d + 2)))))
          (pscale (-(2 * ((d : ℚ) + 1)) / ((Nat.factorial (d + 2) : ℕ) : ℚ)) (simpI κ (d + 2)))) s
        simp only [pe_padd, pe_pscale, add_zero]
        push_cast; ring
      · exact (hInt 0).const_mul _
      · exact hInt 1
      · exact ((hInt 0).const_mul _).sub (hInt 1)
      · exact (hInt 2).const_mul _
      · exact (((hInt 0).const_mul _).sub (hInt 1)).add ((hInt 2).const_mul _)
      · exact integrable_finsetSum _ fun i _ => hIntQ i
    ·
      rw [Psi]
      simp only [wS_two, hZ]
      have := hI 1; simp only [pow_one] at this
      rw [this]
      show _ = pe (pscale (1 / ((Nat.factorial d : ℕ) : ℚ)) (simpI κ (d + 1))) s
      rw [pe_pscale]; push_cast; ring
theorem Psi_zero_of_gt (κ : List ℚ) (m w : ℕ) {s : ℝ} (hs : 1 / 2 < s) : Psi κ m w s = 0 := by
  rw [Psi]
  refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun z hz => ?_))
  show kfun κ s (∑ i, z i) * wS ∅ w z = 0
  rw [kfun_zero_of_gt κ (by linarith [sum_Ici_nonneg hz]), zero_mul]
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlockA
section Src_Distinct67_WPF_MomDSBlockA2
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
def simF (κ : List ℚ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 then pe κ (∑ i, x i) else 0
theorem simF_perm (κ : List ℚ) {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    simF κ (fun i => u (π i)) = simF κ u := by
  have h1 : ∑ i, u (π i) = ∑ i, u i := Equiv.sum_comp π u
  have h2 : (∀ i, 0 ≤ u (π i)) ↔ ∀ i, 0 ≤ u i :=
    ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  simp only [simF, h1, h2]
theorem simF_measurable (κ : List ℚ) (n : ℕ) : Measurable (simF κ (n := n)) := by
  have hs : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2} := by
    have : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2} =
        (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1 / 2} := by
      ext x; simp
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (by fun_prop) measurable_const)
  exact Measurable.ite hs ((pe_continuous κ).measurable.comp (by fun_prop)) measurable_const
theorem sum_perm_set {n : ℕ} {S T : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : ∀ i, π i ∈ T ↔ i ∈ S)
    (g : Fin n → ℝ) : ∑ i ∈ T, g (π.symm i) = ∑ j ∈ S, g j :=
  Finset.sum_equiv π.symm (fun i => by rw [← hπ (π.symm i)]; simp) (fun _ _ => rfl)
theorem sum_perm_compl {n : ℕ} {S T : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : ∀ i, π i ∈ T ↔ i ∈ S)
    (g : Fin n → ℝ) : ∑ i ∈ Tᶜ, g (π.symm i) = ∑ j ∈ Sᶜ, g j :=
  Finset.sum_equiv π.symm (fun i => by simp only [Finset.mem_compl]; rw [← hπ (π.symm i)]; simp)
    (fun _ _ => rfl)
theorem lam_congr_card {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (fun i => u (π i)) = F u) (S T : Finset (Fin n))
    (h : S.card = T.card) (w : ℕ) (φ : ℝ → ℝ) : Lam F S w φ = Lam F T w φ := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq S T h
  unfold Lam
  rw [← setIntegral_Ici_perm (fun x => F x * wS T w x * φ (∑ i ∈ T, x i)) π.symm]
  congr 1; funext u
  simp only
  rw [hF, sum_perm_set hπ u]
  congr 2
  unfold wS
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ 2)]
def Tk (k m : ℕ) : Finset (Fin (k + m)) := Finset.univ.filter fun i => (i : ℕ) < k
theorem sum_Tk (k m : ℕ) (g : Fin (k + m) → ℝ) : ∑ i ∈ Tk k m, g i = ∑ j : Fin k, g (Fin.castAdd m j) := by
  rw [Tk, Finset.sum_filter, Fin.sum_univ_add]
  simp
theorem sum_Tk_compl (k m : ℕ) (g : Fin (k + m) → ℝ) :
    ∑ i ∈ (Tk k m)ᶜ, g i = ∑ j : Fin m, g (Fin.natAdd k j) := by
  rw [Tk, Finset.compl_filter, Finset.sum_filter, Fin.sum_univ_add]
  simp
theorem card_Tk (k m : ℕ) : (Tk k m).card = k := by
  have := sum_Tk k m (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this
theorem sum_append {k m : ℕ} (y : Fin k → ℝ) (z : Fin m → ℝ) : ∑ i, Fin.append y z i = ∑ i, y i + ∑ j, z j := by
  rw [Fin.sum_univ_add]; simp
theorem lam_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m w : ℕ) (hw : w < 3) (φ : ℝ → ℝ) (hφ : Adm φ) :
    Lam (simF κ) (Tk k m) w φ = bval (bdata (LD.A (k + m) κ) k w) φ := by
  obtain ⟨Cφ, hCφ⟩ := hφ.bdd
  obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (pe_continuous κ).continuousOn
  have hInt : IntegrableOn (fun x => simF κ x * wS (Tk k m) w x * φ (∑ i ∈ Tk k m, x i)) (Ici 0) := by
    refine intOn_Ici_box (C := |Mκ| * 4 * |Cφ|) (R := 1 / 2)
      (((simF_measurable κ _).mul (wS_measurable _ w)).mul (hφ.meas.comp (by fun_prop))) (fun x hx => ?_)
      (fun x hx hne i => ?_)
    · by_cases h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2
      · rw [simF, if_pos h, abs_mul, abs_mul]
        have h1 := hMκ (∑ i, x i) ⟨sum_Ici_nonneg hx, h.2⟩; rw [Real.norm_eq_abs] at h1
        have h2 := wS_abs_le (Tk k m) w hx (by linarith [h.2])
        have h3 := hCφ _ (sum_nonneg_of_Ici hx (Tk k m))
        have := mul_le_mul (mul_le_mul (h1.trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
          (h3.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
        exact this
      · rw [simF, if_neg h]; simp; positivity
    · have h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 := by
        by_contra h; exact hne (by rw [simF, if_neg h]; ring)
      have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
      linarith [h.2]
  rw [Lam, setIntegral_Ici_append _ hInt]
  have hin : ∀ y ∈ Ici (0 : Fin k → ℝ), ∫ z in Ici (0 : Fin m → ℝ),
      simF κ (Fin.append y z) * wS (Tk k m) w (Fin.append y z) * φ (∑ i ∈ Tk k m, Fin.append y z i) =
      φ (∑ i, y i) * Psi κ m w (∑ i, y i) := by
    intro y hy
    rw [Psi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
    have hyz := (append_mem_Ici y z).mpr ⟨hy, hz⟩
    have hpos : ∀ i, 0 ≤ Fin.append y z i := (mem_Ici_iff _).mp hyz
    show simF κ (Fin.append y z) * wS (Tk k m) w (Fin.append y z) * φ (∑ i ∈ Tk k m, Fin.append y z i) = φ (∑ i, y i) * (kfun κ (∑ i, y i) (∑ i, z i) * wS ∅ w z)
    rw [sum_Tk, show (fun j => Fin.append y z (Fin.castAdd m j)) = y from funext fun j => Fin.append_left y z j]
    have hw' : wS (Tk k m) w (Fin.append y z) = wS (∅ : Finset (Fin m)) w z := by
      unfold wS
      rw [sum_Tk_compl, sum_Tk_compl k m (fun i => Fin.append y z i ^ 2), Finset.compl_empty]
      simp [Fin.append_right]
    have hF : simF κ (Fin.append y z) = kfun κ (∑ i, y i) (∑ i, z i) := by
      unfold simF kfun
      rw [sum_append]
      by_cases h : ∑ i, y i + ∑ i, z i ≤ 1 / 2
      · rw [if_pos ⟨hpos, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    rw [hw', hF]; ring
  rw [setIntegral_congr_fun measurableSet_Ici hin]
  have hPsi : ∀ s, 0 ≤ s → Psi κ m w s = if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0 := by
    intro s hs
    split_ifs with h
    · exact Psi_eq κ hκ m w hw hs h
    · exact Psi_zero_of_gt κ m w (not_le.mp h)
  cases k with
  | zero =>
    rw [setIntegral_Ici_fin0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hPsi 0 le_rfl, if_pos (by norm_num)]
    show _ = ((peval (simpPsi κ (0 + m) w) 0 : ℚ) : ℝ) * φ 0
    rw [Nat.zero_add, peval_cast]; push_cast; ring
  | succ k' =>
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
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
        exact mul_le_mul ((hCφ y h1).trans (le_abs_self _)) (this.trans (le_abs_self _)) (abs_nonneg _)
          (abs_nonneg _)
      · simp; positivity
      · simp; positivity
    have hGs : ∃ R, ∀ y, R < y → G y = 0 := ⟨1 / 2, fun y hy => by
      simp only [hG]; rw [if_pos (by linarith), if_neg (not_le.mpr hy), mul_zero]⟩
    have hD := Raw.dirichlet_sum k' (fun _ => 0) G hGm hGb hGs
    simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one,
      Finset.sum_const_zero, zero_add] at hD
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun y => G (∑ i, y i)) (fun y hy => by
      simp only [hG, if_pos (sum_Ici_nonneg hy)]; rw [hPsi _ (sum_Ici_nonneg hy)]), hD]
    show _ = ((1 : ℚ) : ℝ) * ∫ t in Ici 0, pf [(1 / 2, pmul (pmono k' (1 / ((Nat.factorial k' : ℕ) : ℚ)))
      (simpPsi κ (k' + 1 + m - (k' + 1)) w))] t * φ t
    rw [show k' + 1 + m - (k' + 1) = m by omega, Rat.cast_one, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
    have hs0 : (0:ℝ) ≤ s := hs
    simp only [hG, if_pos hs0, pf_cons, pf_nil, add_zero, pc]
    by_cases h : s ≤ 1 / 2
    · rw [if_pos h, if_pos ⟨hs0, by push_cast; linarith⟩, pe_pmul, pe_pmono]
      push_cast; ring
    · rw [if_neg h, if_neg (fun h' => h (by push_cast at h'; linarith [h'.2])), hφ.supp s (not_le.mp h)]
      ring
theorem blockOK_A (κ : List ℚ) (hκ : κ.length ≤ 2) (n : ℕ) : BlockOK (LD.A n κ) (simF κ (n := n)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdata] at h⟩
  · have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    set k := S.card with hkdef
    have key : ∀ (n' : ℕ) (hn : n' = k + m) (S' : Finset (Fin n')), S'.card = k →
        Lam (simF κ) S' w φ = bval (bdata (LD.A n' κ) k w) φ := by
      intro n' hn S' hS'
      subst hn
      rw [lam_congr_card (simF κ) (simF_perm κ) S' (Tk k m) (by rw [hS', card_Tk]), lam_Tk κ hκ k m w hw φ hφ]
    exact key n hm S rfl
  · cases k with
    | zero => simp [bdata] at h
    | succ k =>
      simp only [bdata, BD.r.injEq] at h
      rw [← h.2]
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]; norm_num
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSBlockA2
section Src_Distinct67_WPF_MomDSSym
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem single_mul_f (n1 n2 : ℕ) (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (Kern.single n1 F1 * Kern.single n2 F2).f r u =
      ∑ S : Finset (Fin r), (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i)))
        else 0) * (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) := by
  rw [Kern.mul_f]; rfl
theorem conc_single_mul (n1 n2 : ℕ) (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) :
    Conc (Kern.single n1 F1 * Kern.single n2 F2) (n1 + n2) := by
  intro r hr u
  rw [single_mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h1 : S.card = n1
  · by_cases h2 : Sᶜ.card = n2
    · exfalso
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      omega
    · rw [dif_neg h2, mul_zero]
  · rw [dif_neg h1, zero_mul]
theorem Dd_perm (P : Polynomial ℝ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    Dd P θ r (fun i => u (π i)) = Dd P θ r u := by
  unfold Dd
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_map_equiv]
  rw [hc, Finset.card_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
  rfl
def permS {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) :
    Equiv.Perm (Fin (n1 + n2)) :=
  Equiv.ofBijective (fun i => Fin.addCases (fun a => S.orderEmbOfFin rfl (Fin.cast h1.symm a))
      (fun b => Sᶜ.orderEmbOfFin rfl (Fin.cast h2.symm b)) i)
    (Finite.injective_iff_bijective.mp (by
      intro i j hij
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left] at hij
          have := (S.orderEmbOfFin rfl).injective hij
          simp only [Fin.cast_inj] at this; rw [this]
        | right b =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have h1' := Finset.orderEmbOfFin_mem S rfl (Fin.cast h1.symm a)
          have h2' := Finset.orderEmbOfFin_mem Sᶜ rfl (Fin.cast h2.symm b)
          rw [hij] at h1'
          exact absurd h1' (Finset.mem_compl.mp h2')
      | right a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have h1' := Finset.orderEmbOfFin_mem S rfl (Fin.cast h1.symm b)
          have h2' := Finset.orderEmbOfFin_mem Sᶜ rfl (Fin.cast h2.symm a)
          rw [← hij] at h1'
          exact absurd h1' (Finset.mem_compl.mp h2')
        | right b =>
          simp only [Fin.addCases_right] at hij
          have := (Sᶜ.orderEmbOfFin rfl).injective hij
          simp only [Fin.cast_inj] at this; rw [this]))
theorem permS_left {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) (a : Fin n1) :
    permS S h1 h2 (Fin.castAdd n2 a) = S.orderEmbOfFin rfl (Fin.cast h1.symm a) := by
  simp [permS]
theorem permS_right {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) (b : Fin n2) :
    permS S h1 h2 (Fin.natAdd n1 b) = Sᶜ.orderEmbOfFin rfl (Fin.cast h2.symm b) := by
  simp [permS]
def gF {n1 n2 : ℕ} (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (u : Fin (n1 + n2) → ℝ) : ℝ :=
  F1 (fun i => u (Fin.castAdd n2 i)) * F2 (fun j => u (Fin.natAdd n1 j))
theorem intOn_mul_Dd {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * Dd P θ r u) (Ici 0) := by
  have hD := Dd_continuousOn hP0 hθ r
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
theorem delta_single_mul {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    Delta P θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ * ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd P θ (n1 + n2) u := by
  rw [Delta_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd P θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd P θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      rw [if_pos h1, ← setIntegral_Ici_perm (fun u => gF F1 F2 u * Dd P θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, dif_pos h1, dif_pos h2, permS_left, permS_right, Dd_perm]
    · rw [if_neg h1]
      simp [dif_neg h1]
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd P θ (n1 + n2) u) (Ici 0) := by
    intro S
    by_cases h1 : S.card = n1
    · by_cases h2 : Sᶜ.card = n2
      · simp only [dif_pos h1, dif_pos h2]
        refine intOn_mul_Dd hP0 hθ ((hm1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
          (hm2.comp (Measurable.of_eval fun i => measurable_pi_apply _))) (C := C1 * C2) (R := R)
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
      · simp only [dif_neg h2, mul_zero, zero_mul]; exact integrableOn_zero
    · simp only [dif_neg h1, zero_mul]; exact integrableOn_zero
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
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSSym
section Src_Distinct67_WPF_MomDSMain
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem gN_false (j : ℕ) : gN false j = j := rfl
theorem gN_true (j : ℕ) : gN true j = j + 1 := rfl
theorem Ptilde_eq (j : ℕ) {a : ℝ} (ha : 0 ≤ a) : Ptilde (Polynomial.X ^ j) (1 / 2) a = gfun false j a := by
  simp only [Ptilde, gfun, gK, gN_false, hp, cond]
  by_cases h : a ≤ 1 / 2
  · rw [if_pos ⟨ha, h⟩, if_pos h]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [← mul_pow]; congr 1; ring
  · rw [if_neg (fun h' => h h'.2), if_neg h, mul_zero]
theorem Iprim_eq (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, Ptilde (Polynomial.X ^ j) (1 / 2) t = gfun true j a := by
  simp only [gfun, gK, gN_true, cond]
  by_cases h : a ≤ 1 / 2
  · rw [hp, if_pos h]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc a (1 / 2)) measurableSet_Ioi Ioc_subset_Ioi_self
      (fun t ⟨ht1, ht2⟩ => by
        simp only [mem_Ioi, mem_Ioc, not_and, not_le] at ht1 ht2
        simp only [Ptilde]; rw [if_neg (fun h' => by linarith [h'.2, ht2 ht1])])]
    rw [← intervalIntegral.integral_of_le h]
    have hd : ∀ t ∈ uIcc a (1 / 2), HasDerivAt (fun t : ℝ => -((2:ℝ) ^ j / ((j:ℝ) + 1)) * (1 / 2 - t) ^ (j + 1))
        ((1 - t / (1 / 2)) ^ j) t := by
      intro t _
      have h0 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
      have h2 := (h0.pow (j + 1)).const_mul (-((2:ℝ) ^ j / ((j:ℝ) + 1)))
      refine h2.congr_deriv ?_
      have : ((j:ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [show (1 - t / (1 / 2)) = 2 * (1 / 2 - t) by ring, mul_pow]
      field_simp
      try ring
    rw [intervalIntegral.integral_congr (g := fun t => (1 - t / (1 / 2)) ^ j) (fun t ht => by
      rw [uIcc_of_le h] at ht
      simp only [Ptilde, Polynomial.eval_pow, Polynomial.eval_X]
      rw [if_pos (show 0 ≤ t ∧ t ≤ (1:ℝ) / 2 from ⟨ha.trans ht.1, ht.2⟩)]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => (1 - x / (1 / 2)) ^ j).intervalIntegrable _ _)]
    simp only [sub_self, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, neg_mul,
      neg_neg]
  · rw [hp, if_neg h, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    simp only [Ptilde]; rw [if_neg (fun h' => by linarith [h'.2, (show a < t from ht)])]
theorem natAdd_ne_castAdd {n1 n2 : ℕ} (x : Fin n2) (i : Fin n1) : Fin.natAdd n1 x ≠ Fin.castAdd n2 i := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem castAdd_ne_natAdd {n1 n2 : ℕ} (x : Fin n2) (i : Fin n1) : Fin.castAdd n2 i ≠ Fin.natAdd n1 x :=
  fun h => natAdd_ne_castAdd x i h.symm
def splitE (n1 n2 : ℕ) : Finset (Fin (n1 + n2)) ≃ Finset (Fin n1) × Finset (Fin n2) where
  toFun S := (Finset.univ.filter fun i => Fin.castAdd n2 i ∈ S, Finset.univ.filter fun j => Fin.natAdd n1 j ∈ S)
  invFun p := p.1.map (Fin.castAddEmb n2) ∪ p.2.map (Fin.natAddEmb n1)
  left_inv S := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [natAdd_ne_castAdd]
    | right j => simp [castAdd_ne_natAdd]
  right_inv p := by
    ext i <;> simp [natAdd_ne_castAdd, castAdd_ne_natAdd]
theorem sum_split {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (g : Fin (n1 + n2) → ℝ) :
    ∑ i ∈ S, g i = ∑ i ∈ (splitE n1 n2 S).1, g (Fin.castAdd n2 i) + ∑ j ∈ (splitE n1 n2 S).2, g (Fin.natAdd n1 j) := by
  simp only [splitE, Equiv.coe_fn_mk]
  rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_add (f := fun i => if i ∈ S then g i else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem split_compl {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) :
    splitE n1 n2 Sᶜ = ((splitE n1 n2 S).1ᶜ, (splitE n1 n2 S).2ᶜ) := by
  simp only [splitE, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor <;> ext i <;> simp
theorem card_split {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) :
    S.card = (splitE n1 n2 S).1.card + (splitE n1 n2 S).2.card := by
  have := sum_split S (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this
def xu {n1 n2 : ℕ} (u : Fin (n1 + n2) → ℝ) : Fin n1 → ℝ := fun i => u (Fin.castAdd n2 i)
def yu {n1 n2 : ℕ} (u : Fin (n1 + n2) → ℝ) : Fin n2 → ℝ := fun j => u (Fin.natAdd n1 j)
def tm (j : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) (x : Fin n1 → ℝ) (y : Fin n2 → ℝ)
    (w1 w2 : ℕ) (gI : Bool) : ℝ :=
  wS S1 w1 x * (wS S2 w2 y * gfun gI j (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def T7 (j : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  tm j S1 S2 x y 1 0 false + tm j S1 S2 x y 0 1 false - 1 / 2 * tm j S1 S2 x y 0 0 false +
    tm j S1 S2 x y 2 2 false + tm j S1 S2 x y 0 0 true - tm j S1 S2 x y 2 0 true - tm j S1 S2 x y 0 2 true
theorem Dd_split (j : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    Dd (Polynomial.X ^ j) (1 / 2) (n1 + n2) u =
      ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (S1.card + S2.card) * T7 j S1 S2 (xu u) (yu u) := by
  unfold Dd
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S
  rw [Ptilde_eq j hs0, Iprim_eq j hs0, card_split S, sum_split S u, sum_split Sᶜ u,
    sum_split Sᶜ (fun i => u i ^ 2), split_compl]
  simp only [T7, tm, wS_zero, wS_one, wS_two, xu, yu]
  ring
theorem gfun_abs_le (gI : Bool) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : |gfun gI j x| ≤ |gK gI j| := by
  rw [gfun, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp_abs_le hx)
theorem gfun_measurable (gI : Bool) (j : ℕ) : Measurable (gfun gI j) :=
  measurable_const.mul (hp_measurable _)
theorem adm_gfun_shift (gI : Bool) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) : Adm fun t => gfun gI j (c + t) := by
  have := (adm_hp (gN gI j) hc).const_mul (gK gI j)
  simpa only [gfun, add_comm c] using this
def inner2 (d2 : BD) (gI : Bool) (j : ℕ) (s : ℝ) : ℝ :=
  match d2 with
  | BD.a α => (α : ℝ) * gfun gI j s
  | BD.r s2 ρ => (s2 : ℝ) * (gK gI j * oneHv (gN gI j) s ρ)
  | BD.r2 _ _ _ => 0
theorem bval_shift (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    bval d2 (fun t => gfun gI j (c + t)) = inner2 d2 gI j c := by
  cases d2 with
  | a α => simp [bval, inner2]
  | r s2 ρ => simp only [bval, inner2]; rw [inner_eq gI j ρ (hd s2 ρ rfl) hc]
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem adm_inner2 (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) : Adm (inner2 d2 gI j) := by
  cases d2 with
  | a α =>
    have := ((adm_hp (gN gI j) (le_refl (0:ℝ))).const_mul (gK gI j)).const_mul (α : ℝ)
    have e : inner2 (BD.a α) gI j = fun t => (α : ℝ) * (gK gI j * hp (gN gI j) (t + 0)) := by
      funext t; simp only [inner2, gfun, add_zero]
    rw [e]; exact this
  | r s2 ρ =>
    have := ((adm_oneHv (gN gI j) ρ (hd s2 ρ rfl)).const_mul (gK gI j)).const_mul (s2 : ℝ)
    have e : inner2 (BD.r s2 ρ) gI j = fun t => (s2 : ℝ) * (gK gI j * oneHv (gN gI j) t ρ) := rfl
    rw [e]; exact this
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem gfun_zero (gI : Bool) (j : ℕ) : gfun gI j 0 = ((g0q gI j : ℚ) : ℝ) := by
  cases gI
  · simp only [gfun, gK, gN_false, hp, cond, g0q]; rw [if_pos (by norm_num)]
    rw [← mul_pow]; norm_num
  · simp only [gfun, gK, gN_true, hp, cond, g0q]; rw [if_pos (by norm_num)]
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [pow_succ, sub_zero]
    field_simp
    rw [← mul_pow]; norm_num
theorem bval_inner2 (d1 d2 : BD) (h1 : ∀ s ρ, d1 = BD.r s ρ → PcsOK ρ)
    (h12 : ∀ s r1 r2, d1 = BD.r2 s r1 r2 → PcsOK r1 ∧ PcsOK r2)
    (h2 : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (h2no : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) : bval d1 (inner2 d2 gI j) = ((tens gI j d1 d2 : ℚ) : ℝ) := by
  cases d1 with
  | a α1 =>
    cases d2 with
    | a α2 => simp only [bval, inner2, tens]; rw [gfun_zero]; push_cast; ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [oneG_eq gI j ρ2 (h2 s2 ρ2 rfl)]; ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r s1 ρ1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [oneG_int gI j ρ1 (h1 s1 ρ1 rfl)]
      rw [show (fun t => pf ρ1 t * ((α2 : ℝ) * gfun gI j t)) = fun t => (α2 : ℝ) * (pf ρ1 t * gfun gI j t) from
        funext fun t => by ring, integral_const_mul]
      ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [twoG_int gI j ρ1 ρ2 (h1 s1 ρ1 rfl) (h2 s2 ρ2 rfl),
        setIntegral_congr_fun measurableSet_Ici (g := fun s => (s2 : ℝ) * (pf ρ1 s * (gK gI j * oneHv (gN gI j) s ρ2)))
          (fun s hs => by simp only; ring),
        integral_const_mul,
        setIntegral_congr_fun measurableSet_Ici (f := fun s => pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t))
          (g := fun s => pf ρ1 s * (gK gI j * oneHv (gN gI j) s ρ2))
          (fun s hs => by simp only; rw [inner_eq gI j ρ2 (h2 s2 ρ2 rfl) hs])]
      ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r2 s1 r1a r1b =>
    obtain ⟨ha, hb⟩ := h12 s1 r1a r1b rfl
    cases d2 with
    | a α2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [twoG_int gI j r1a r1b ha hb]
      have hin : ∀ u, (∫ v in Ici 0, pf r1b v * ((α2 : ℝ) * gfun gI j (u + v))) =
          (α2 : ℝ) * (∫ v in Ici 0, pf r1b v * gfun gI j (u + v)) := fun u => by
        rw [← integral_const_mul]; congr 1; funext v; ring
      simp_rw [hin]
      rw [show (fun u => pf r1a u * ((α2 : ℝ) * ∫ v in Ici 0, pf r1b v * gfun gI j (u + v))) =
          fun u => (α2 : ℝ) * (pf r1a u * ∫ v in Ici 0, pf r1b v * gfun gI j (u + v)) from funext fun u => by ring,
        integral_const_mul]
      ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [threeG_int gI j r1a r1b ρ2 ha hb (h2 s2 ρ2 rfl)]
      have hin : ∀ u ∈ Ici (0 : ℝ),
          pf r1a u * (∫ v in Ici 0, pf r1b v * ((s2 : ℝ) * (gK gI j * oneHv (gN gI j) (u + v) ρ2))) =
          (s2 : ℝ) * (pf r1a u * ∫ v in Ici 0, pf r1b v * ∫ t in Ici 0, pf ρ2 t * gfun gI j (u + v + t)) := by
        intro u hu
        rw [setIntegral_congr_fun measurableSet_Ici
          (g := fun v => (s2 : ℝ) * (pf r1b v * ∫ t in Ici 0, pf ρ2 t * gfun gI j (u + v + t)))
          (fun v hv => by simp only; rw [inner_eq gI j ρ2 (h2 s2 ρ2 rfl) (add_nonneg hu hv)]; ring),
          integral_const_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ici hin, integral_const_mul]
      ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
structure LetterOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  deg : L.deg = n
  block : BlockOK L F
  meas : Measurable F
  bdd : ∃ C, ∀ x, |F x| ≤ C
  supp : ∀ x, F x ≠ 0 → (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
theorem LetterOK.bd {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) (k w : ℕ) :
    ∀ s ρ, bdata L k w = BD.r s ρ → PcsOK ρ := fun s ρ hd => h.block.2.1 k w s ρ hd
theorem LetterOK.bd2 {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) (k w : ℕ) :
    ∀ s r1 r2, bdata L k w = BD.r2 s r1 r2 → PcsOK r1 ∧ PcsOK r2 := fun s r1 r2 hd => h.block.2.2 k w s r1 r2 hd
def LD.noJ2 : LD → Prop
  | LD.J2 _ _ => False
  | _ => True
theorem bdata_noR2 {L : LD} (hL : L.noJ2) (k w : ℕ) : ∀ s r1 r2, bdata L k w ≠ BD.r2 s r1 r2 := by
  cases L with
  | E => intro s r1 r2; simp [bdata]
  | J ps => intro s r1 r2; cases k <;> simp [bdata]
  | A n κ => intro s r1 r2; cases k <;> simp [bdata]
  | J2 _ _ => exact absurd hL id
theorem LetterOK.coord {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) {x : Fin n → ℝ} (hx : F x ≠ 0)
    (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨h0, hs⟩ := h.supp x hx
  exact ⟨h0 i, (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans hs⟩
theorem gF_eq {n1 n2 : ℕ} (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (u : Fin (n1 + n2) → ℝ) :
    gF F1 F2 u = F1 (xu u) * F2 (yu u) := rfl
theorem intOn_term {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (gI : Bool) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tm j S1 S2 (xu u) (yu u) w1 w2 gI) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * (4 * |gK gI j|))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul (((wS_measurable S1 w1).comp hmx).mul
      (((wS_measurable S2 w2).comp hmy).mul ((gfun_measurable gI j).comp (by fun_prop))))) (fun u hu => ?_)
    (fun u hu hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have e1 := (hC1 (xu u)).trans (le_abs_self C1)
      have e2 := (hC2 (yu u)).trans (le_abs_self C2)
      have e3 := wS_abs_le S1 w1 hxI hx.2
      have e4 := wS_abs_le S2 w2 hyI hy.2
      have e5 := gfun_abs_le gI j (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2))
      rw [gF_eq, tm, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul e3 (mul_le_mul e4 e5 (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num))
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
theorem pair_term {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (h2no : L2.noJ2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) (gI : Bool) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tm j S1 S2 (xu u) (yu u) w1 w2 gI =
      ((tens gI j (bdata L1 S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_term h1 h2 j S1 S2 w1 w2 gI)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tm j S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 gI =
      F1 x * wS S1 w1 x * inner2 (bdata L2 S2.card w2) gI j (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tm]
    rw [← bval_shift _ (h2.bd _ _) (bdata_noR2 h2no _ _) gI j (sum_nonneg_of_Ici hx S1),
      ← h2.block.1 S2 w2 hw2 _ (adm_gfun_shift gI j (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2 _ _ (h1.bd _ _) (h1.bd2 _ _) (h2.bd _ _) (bdata_noR2 h2no _ _),
    ← h1.block.1 S1 w1 hw1 _ (adm_inner2 _ (h2.bd _ _) (bdata_noR2 h2no _ _) gI j), Lam]
theorem sumN_eq (N : ℕ) (F : ℕ → ℚ) : ((sumN N F : ℚ) : ℝ) = ∑ k ∈ Finset.range N, ((F k : ℚ) : ℝ) := by
  induction N with
  | zero => simp [sumN]
  | succ N ih =>
    show ((sumN N F + F N : ℚ) : ℝ) = _
    rw [Rat.cast_add, ih, Finset.sum_range_succ]
theorem sum_by_card {n : ℕ} (f : ℕ → ℝ) :
    ∑ S : Finset (Fin n), f S.card = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
theorem delta_eq_detQ {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (h2no : L2.noJ2) (t : ℕ) :
    Delta (tap t) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) = ((detQ L1 L2 (t + 1) : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hP0 : (tap t).eval 0 = 0 := by simp [tap]
  rw [delta_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.meas h2.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.coord hx i) (fun x hx i => h2.coord hx i)]
  set j := t + 1 with hj
  have htap : tap t = Polynomial.X ^ j := rfl
  rw [htap, setIntegral_congr_fun measurableSet_Ici (g := fun u => ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * T7 j S1 S2 (xu u) (yu u))) (fun u hu => by
        simp only; rw [Dd_split j hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S2 _ => ?_
        ring)]
  have hI := intOn_term h1 h2 j
  have hT7 : ∀ S1 S2, IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) (Ici 0) := by
    intro S1 S2
    have e : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) = fun u =>
        gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 1 0 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 1 false -
          1 / 2 * (gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 false) +
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 2 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 true -
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 0 true - gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 2 true := by
      funext u; simp only [T7]; ring
    rw [e]
    exact ((((((hI S1 S2 1 0 false).add (hI S1 S2 0 1 false)).sub ((hI S1 S2 0 0 false).const_mul _)).add
      (hI S1 S2 2 2 false)).add (hI S1 S2 0 0 true)).sub (hI S1 S2 2 0 true)).sub (hI S1 S2 0 2 true)
  have hT7v : ∀ S1 S2, ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * T7 j S1 S2 (xu u) (yu u) =
      ((term7 L1 L2 j S1.card S2.card : ℚ) : ℝ) := by
    intro S1 S2
    have e : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) = fun u =>
        gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 1 0 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 1 false -
          1 / 2 * (gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 false) +
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 2 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 true -
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 0 true - gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 2 true := by
      funext u; simp only [T7]; ring
    rw [e, integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (1:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (1:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (2:ℕ) < 3) (by norm_num : (2:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (2:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (2:ℕ) < 3)]
      simp only [term7]; push_cast; ring
    all_goals first
      | exact hI S1 S2 _ _ _
      | exact (hI S1 S2 _ _ _).const_mul _
      | exact (hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)
      | exact ((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)
      | exact (((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add (hI S1 S2 _ _ _)
      | exact ((((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add
          (hI S1 S2 _ _ _)).add (hI S1 S2 _ _ _)
      | exact (((((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add
          (hI S1 S2 _ _ _)).add (hI S1 S2 _ _ _)).sub (hI S1 S2 _ _ _)
  rw [integral_finsetSum _ fun S1 _ => integrable_finsetSum _ fun S2 _ => (hT7 S1 S2).const_mul _]
  simp_rw [integral_finsetSum _ fun S2 _ => (hT7 _ S2).const_mul _, integral_const_mul, hT7v]
  have hinner : ∀ k1, ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((term7 L1 L2 j k1 S2.card : ℚ) : ℝ) =
      ∑ k2 ∈ Finset.range (n2 + 1), (n2.choose k2 : ℝ) * ((-1 : ℝ) ^ (k1 + k2) * ((term7 L1 L2 j k1 k2 : ℚ) : ℝ)) :=
    fun k1 => sum_by_card (fun k2 => (-1 : ℝ) ^ (k1 + k2) * ((term7 L1 L2 j k1 k2 : ℚ) : ℝ))
  have houter := sum_by_card (n := n1)
    (fun k1 => ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((term7 L1 L2 j k1 S2.card : ℚ) : ℝ))
  rw [houter]
  simp_rw [hinner]
  simp only [detQ, Rat.cast_mul, sumN_eq, h1.deg, h2.deg]
  push_cast
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  ring
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSMain
section Src_Distinct67_WPF_MomDSLetters
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem one_eq_single : (1 : Kern) = Kern.single 0 (fun _ => 1) := by
  ext r u
  rw [Kern.one_f]
  simp only [Kern.single]
  by_cases h : r = 0
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]
theorem letterOK_E : LetterOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) where
  deg := rfl
  block := blockOK_E
  meas := measurable_const
  bdd := ⟨1, fun _ => by simp⟩
  supp := fun x _ => ⟨fun i => Fin.elim0 i, by simp⟩
theorem letterOK_half (p : List ℚ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = pe p t) :
    LetterOK (LD.J [(1 / 2, p)]) (fun u : Fin 1 → ℝ => onHalf σ (u 0)) where
  deg := rfl
  block := by
    refine blockOK_J [(1 / 2, p)] (fun x hx => ?_) (fun x hx => ?_) (onHalf σ) (fun t ht => ?_)
    · rw [List.mem_singleton] at hx; rw [hx]; norm_num
    · rw [List.mem_singleton] at hx; rw [hx]; norm_num
    · simp only [pf_cons, pf_nil, add_zero, pc, onHalf, hσ]
      by_cases h : t ≤ 1 / 2
      · rw [if_pos ⟨ht, h⟩, if_pos ⟨ht.le, by norm_num; linarith⟩]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (by norm_num at h'; linarith [h'.2]))]
  meas := by
    have : Measurable (onHalf σ) := by
      unfold onHalf
      refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) ?_ measurable_const
      rw [show σ = pe p from funext hσ]; exact (pe_continuous p).measurable
    exact this.comp (measurable_pi_apply 0)
  bdd := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous p).continuousOn
    refine ⟨max M 0, fun u => ?_⟩
    simp only [onHalf]
    split_ifs with h
    · have := hM (u 0) ⟨h.1.le, h.2⟩; rw [Real.norm_eq_abs, ← hσ] at this; exact this.trans (le_max_left _ _)
    · simp
  supp := by
    intro u hu
    simp only [onHalf] at hu
    split_ifs at hu with h
    · refine ⟨fun i => ?_, ?_⟩
      · rw [Subsingleton.elim i 0]; exact h.1.le
      · simp only [Fin.sum_univ_one]; linarith [h.2]
    · exact absurd rfl hu
theorem letterOK_simplex (d : ℕ) (κ : List ℚ) (hκ : κ.length ≤ 2) (K : (Fin d → ℝ) → ℝ)
    (hK : ∀ u, K u = pe κ (∑ i, u i)) : LetterOK (LD.A d κ) (onSimplex K) := by
  have e : onSimplex K = simF κ := by
    funext u; simp only [onSimplex, simF, hK]
  rw [e]
  refine ⟨rfl, blockOK_A κ hκ d, simF_measurable κ d, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous κ).continuousOn
    refine ⟨max M 0, fun u => ?_⟩
    simp only [simF]
    split_ifs with h
    · have := hM (∑ i, u i) ⟨Finset.sum_nonneg fun i _ => h.1 i, h.2⟩
      rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · simp
  · intro u hu
    simp only [simF] at hu
    split_ifs at hu with h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact absurd rfl hu
theorem letter_ok (i : ℕ) (hi : i < 8) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOK (ldOf kq i) F := by
  interval_cases i
  · exact ⟨1, _, rfl, letterOK_half [1] _ fun t => by simp [pe_cons]⟩
  · exact ⟨1, _, rfl, letterOK_half [0, 1] _ fun t => by simp [pe_cons]⟩
  · exact ⟨1, _, rfl, letterOK_half [1, 2 / 3, -4 / 3] _ fun t => by simp [pe_cons]; ring⟩
  · exact ⟨1, _, rfl, letterOK_half [0, 0, 0, 1] _ fun t => by simp [pe_cons]; ring⟩
  · exact ⟨2, _, rfl, letterOK_simplex 2 [1] (by norm_num) _ fun u => by simp [pe_cons]⟩
  · exact ⟨3, _, rfl, letterOK_simplex 3 [1] (by norm_num) _ fun u => by simp [pe_cons]⟩
  · exact ⟨2, _, rfl, letterOK_simplex 2 [0, 1 / 2] (by norm_num) _ fun u => by
      simp [pe_cons, Fin.sum_univ_two]; ring⟩
  · exact ⟨3, _, rfl, letterOK_simplex 3 [0, 1 / 3] (by norm_num) _ fun u => by
      simp [pe_cons, Fin.sum_univ_three]; ring⟩
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSLetters
section Src_Distinct67_WPF_MomDSLettersJ
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw B16
theorem letterOK_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) :
    LetterOK (LD.J ps) (fun u : Fin 1 → ℝ => σ (u 0)) := by
  obtain ⟨_, hh1, hfr, hsupp⟩ := hreg
  refine ⟨rfl, blockOK_J ps hps hps1 σ hσ, hfr.meas, hfr.bdd, fun u hu => ?_⟩
  obtain ⟨h0, h1⟩ := hsupp (u 0) hu
  refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact h0, ?_⟩
  simp only [Fin.sum_univ_one]; linarith
theorem pf3 (a b c : ℚ) (p q r : List ℚ) (t : ℝ) :
    pf [(a, p), (b, q), (c, r)] t = pc a p t + pc b q t + pc c r t := by
  simp only [pf_cons, pf_nil]; ring
theorem hat_pf (m : ℕ) {t : ℝ} (ht : 0 < t) : hat 20 m t = pf (hatPcs m) t := by
  match m with
  | 0 =>
    have e : hatPcs 0 = [(1 / 20, [1, -20])] := rfl
    rw [e]
    simp only [hat, if_pos rfl, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    by_cases h : t ≤ 1 / 20
    · rw [if_pos ⟨ht, by norm_num; linarith⟩, if_pos ⟨ht.le, h⟩]; ring
    · rw [if_neg (fun h' => h (by norm_num at h'; linarith [h'.2])), if_neg (fun h' => h h'.2)]
  | 1 =>
    have e : hatPcs 1 = [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] := rfl
    rw [e]
    simp only [hat, one_ne_zero, if_false, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    rcases le_or_gt t (1 / 20) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_or_gt t (2 / 20) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, abs_of_pos (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith),
          max_eq_left (by linarith)]
        ring
  | m' + 2 =>
    have e : hatPcs (m' + 2) = [((((m' + 2 : ℕ) : ℚ) - 1) / 20, [((m' + 2 : ℕ) : ℚ) - 1, -20]),
        (((m' + 2 : ℕ) : ℚ) / 20, [-2 * ((m' + 2 : ℕ) : ℚ), 40]),
        ((((m' + 2 : ℕ) : ℚ) + 1) / 20, [((m' + 2 : ℕ) : ℚ) + 1, -20])] := rfl
    rw [e, pf3]
    simp only [hat, show m' + 2 ≠ 0 by omega, if_false, pc, pe_cons, pe_nil]
    push_cast
    set M : ℝ := (m' : ℝ) + 2 with hM
    have hM2 : 2 ≤ M := by rw [hM]; linarith [(Nat.cast_nonneg m' : (0:ℝ) ≤ m')]
    rcases le_or_gt t ((M - 1) / 20) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, if_pos ⟨ht.le, by linarith⟩,
        abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_or_gt t (M / 20) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, if_pos ⟨ht.le, by linarith⟩,
          abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_or_gt t ((M + 1) / 20) with h3 | h3
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_pos ⟨ht.le, h3⟩, abs_of_pos (by linarith), max_eq_right (by linarith)]
          ring
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith), max_eq_left (by linarith)]
          ring
theorem hatPcs_ok (m : ℕ) (hm : m ≤ 19) : PcsOK (hatPcs m) ∧ ∀ x ∈ hatPcs m, (x.1 : ℝ) ≤ 1 := by
  match m with
  | 0 => refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatPcs] at hx <;> rw [hx] <;> norm_num
  | 1 =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatPcs] at hx <;> rcases hx with hx | hx <;> rw [hx] <;>
      norm_num
  | m' + 2 =>
    have hm' : (m' : ℝ) ≤ 17 := by exact_mod_cast (show m' ≤ 17 by omega)
    have h0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [hatPcs, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx <;> rcases hx with hx | hx | hx <;> rw [hx] <;> push_cast <;> linarith
theorem letterOf_hat {i : ℕ} (h1 : 8 ≤ i) (h2 : i < 27) : letterOf i = hatLetter 20 (hm (i - 8)) := by
  unfold letterOf L16
  simp only [Nat.mod_eq_of_lt (show i < 28 by omega)]
  rw [if_neg (by omega), if_pos h2]
theorem ldOf_hat {i : ℕ} (h1 : 8 ≤ i) (h2 : i < 27) : ldOf kq i = LD.J (hatPcs (hm (i - 8))) := by
  unfold ldOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
  rfl
theorem pe_kq (t : ℝ) : pe kq t = ∑ n ∈ Finset.range 26, MJ.kcoef n * t ^ n := by
  simp only [kq, pe_cons, pe_nil, Finset.sum_range_succ, Finset.sum_range_zero, MJ.kcoef]
  push_cast
  ring
theorem q_pf {t : ℝ} (ht : 0 < t) :
    (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) t = pf [(1, kq)] t := by
  simp only [if_pos ht, pf_cons, pf_nil, add_zero, pc]
  by_cases h1 : t ≤ 1
  · rw [MJ.phi00_eq ht.le h1, if_pos ⟨ht.le, by exact_mod_cast h1⟩, pe_kq]
  · rw [phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos ht]; exact not_le.mp h1),
      if_neg (fun h => h1 (by exact_mod_cast h.2))]
    simp
theorem letter_okJ (i : ℕ) (hi : i < 28) (hJ : i < 4 ∨ 8 ≤ i) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOK (ldOf kq i) F := by
  rcases hJ with h | h
  · exact letter_ok i (by omega)
  · by_cases h27 : i < 27
    · have hm19 : hm (i - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
      obtain ⟨hp1, hp2⟩ := hatPcs_ok _ hm19
      have hreg : (hatLetter 20 (hm (i - 8))).Regular := by rw [← letterOf_hat h h27]; exact letterOf_regular i
      refine ⟨1, fun u => hat 20 (hm (i - 8)) (u 0), by rw [letterOf_hat h h27]; rfl, ?_⟩
      rw [ldOf_hat h h27]
      exact letterOK_Jgen _ _ hreg _ hp1 hp2 fun t ht => hat_pf _ ht
    · have hi27 : i = 27 := by omega
      subst hi27
      refine ⟨1, fun u => (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) (u 0), rfl, ?_⟩
      exact letterOK_Jgen _ _ (letterOf_regular 27) [(1, kq)]
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num)
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num) fun t ht => q_pf ht
theorem ldOf_noJ2 (i : ℕ) : (ldOf kq i).noJ2 := by
  unfold ldOf; split_ifs <;> trivial
theorem single1_mul_single1 (σ1 σ2 : ℝ → ℝ) :
    Kern.single 1 (fun u : Fin 1 → ℝ => σ1 (u 0)) * Kern.single 1 (fun u : Fin 1 → ℝ => σ2 (u 0)) =
      Kern.single 2 (fun u : Fin 2 → ℝ => σ1 (u 0) * σ2 (u 1) + σ1 (u 1) * σ2 (u 0)) := by
  ext r u
  by_cases hr : r = 2
  · subst hr
    rw [single_mul_f]
    simp only [Kern.single, ↓reduceDIte]
    have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
    have h01 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have h10 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have he0 : ∀ (n : ℕ) (h : ({0} : Finset (Fin 2)).card = n) (i : Fin n),
        ({0} : Finset (Fin 2)).orderEmbOfFin h i = 0 := fun _ h i =>
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({0} : Finset (Fin 2)) h i)
    have he1 : ∀ (n : ℕ) (h : ({1} : Finset (Fin 2)).card = n) (i : Fin n),
        ({1} : Finset (Fin 2)).orderEmbOfFin h i = 1 := fun _ h i =>
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset (Fin 2)) h i)
    simp only [Finset.card_empty, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      Nat.zero_ne_one, Nat.reduceEqDiff, ↓reduceDIte, zero_mul, zero_add, add_zero, h01, h10,
      he0, he1, Fin.cast_refl, id_eq]
  · rw [conc_single_mul 1 1 _ _ r hr u]
    simp [Kern.single, hr]
theorem letter_okJ2 (a b : ℕ) (ha1 : 8 ≤ a) (ha2 : a < 27) (hb1 : 8 ≤ b) (hb2 : b < 27)
    (hlen : hm (a - 8) + 1 + (hm (b - 8) + 1) ≤ 20) :
    ∃ F : (Fin 2 → ℝ) → ℝ, (letterOf a).kern * (letterOf b).kern = Kern.single 2 F ∧
      LetterOK (ldPair kq a b) F := by
  have hma : hm (a - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
  have hmb : hm (b - 8) ≤ 19 := by unfold hm; split_ifs <;> omega
  obtain ⟨hp1a, hp2a⟩ := hatPcs_ok _ hma
  obtain ⟨hp1b, hp2b⟩ := hatPcs_ok _ hmb
  have hrega : (hatLetter 20 (hm (a - 8))).Regular := by rw [← letterOf_hat ha1 ha2]; exact letterOf_regular a
  have hregb : (hatLetter 20 (hm (b - 8))).Regular := by rw [← letterOf_hat hb1 hb2]; exact letterOf_regular b
  obtain ⟨_, _, hfra, hsuppa⟩ := hrega
  obtain ⟨_, _, hfrb, hsuppb⟩ := hregb
  set σa := hat 20 (hm (a - 8))
  set σb := hat 20 (hm (b - 8))
  have hmσa : Measurable σa := by
    have e : σa = (fun u : Fin 1 → ℝ => σa (u 0)) ∘ (fun (t : ℝ) (_ : Fin 1) => t) := rfl
    rw [e]; exact hfra.meas.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  have hmσb : Measurable σb := by
    have e : σb = (fun u : Fin 1 → ℝ => σb (u 0)) ∘ (fun (t : ℝ) (_ : Fin 1) => t) := rfl
    rw [e]; exact hfrb.meas.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  obtain ⟨Ca, hCa⟩ := hfra.bdd
  obtain ⟨Cb, hCb⟩ := hfrb.bdd
  refine ⟨fun u => σa (u 0) * σb (u 1) + σa (u 1) * σb (u 0), ?_, ?_⟩
  · rw [letterOf_hat ha1 ha2, letterOf_hat hb1 hb2]; exact single1_mul_single1 σa σb
  · have hld : ldPair kq a b = LD.J2 (hatPcs (hm (a - 8))) (hatPcs (hm (b - 8))) := by
      unfold ldPair; rw [ldOf_hat ha1 ha2, ldOf_hat hb1 hb2]
    rw [hld]
    refine ⟨rfl, blockOK_J2 _ _ hp1a hp1b hp2a hp2b σa σb (fun t ht => hat_pf _ ht) (fun t ht => hat_pf _ ht),
      ?_, ?_, ?_⟩
    · exact ((hmσa.comp (measurable_pi_apply 0)).mul (hmσb.comp (measurable_pi_apply 1))).add
        ((hmσa.comp (measurable_pi_apply 1)).mul (hmσb.comp (measurable_pi_apply 0)))
    · refine ⟨2 * (max Ca 0 * max Cb 0), fun u => ?_⟩
      have ha0 := (hCa (fun _ => u 0)).trans (le_max_left Ca 0)
      have ha1' := (hCa (fun _ => u 1)).trans (le_max_left Ca 0)
      have hb0 := (hCb (fun _ => u 0)).trans (le_max_left Cb 0)
      have hb1' := (hCb (fun _ => u 1)).trans (le_max_left Cb 0)
      calc |σa (u 0) * σb (u 1) + σa (u 1) * σb (u 0)|
          ≤ |σa (u 0) * σb (u 1)| + |σa (u 1) * σb (u 0)| := abs_add_le _ _
        _ ≤ max Ca 0 * max Cb 0 + max Ca 0 * max Cb 0 := add_le_add
            (by rw [abs_mul]; exact mul_le_mul ha0 hb1' (abs_nonneg _) (le_max_right Ca 0))
            (by rw [abs_mul]; exact mul_le_mul ha1' hb0 (abs_nonneg _) (le_max_right Ca 0))
        _ = 2 * (max Ca 0 * max Cb 0) := by ring
    · intro u hu
      have hlenR : ((hm (a - 8) : ℝ) + 1) / 20 + ((hm (b - 8) : ℝ) + 1) / 20 ≤ 1 := by
        have h' : ((hm (a - 8) + 1 + (hm (b - 8) + 1) : ℕ) : ℝ) ≤ (20 : ℕ) := by exact_mod_cast hlen
        push_cast at h'; linarith
      have hcase : (σa (u 0) ≠ 0 ∧ σb (u 1) ≠ 0) ∨ (σa (u 1) ≠ 0 ∧ σb (u 0) ≠ 0) := by
        by_contra h
        push_neg at h
        apply hu
        have h1 : σa (u 0) * σb (u 1) = 0 := by
          by_cases ha : σa (u 0) = 0
          · rw [ha, zero_mul]
          · rw [h.1 ha, mul_zero]
        have h2 : σa (u 1) * σb (u 0) = 0 := by
          by_cases ha : σa (u 1) = 0
          · rw [ha, zero_mul]
          · rw [h.2 ha, mul_zero]
        rw [h1, h2, add_zero]
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨ha0, hal⟩ := hsuppa (u 0) h0
        obtain ⟨hb0, hbl⟩ := hsuppb (u 1) h1
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]; linarith
      · obtain ⟨ha0, hal⟩ := hsuppa (u 1) h0
        obtain ⟨hb0, hbl⟩ := hsuppb (u 0) h1
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]; linarith
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSLettersJ
section Src_Distinct67_WPF_MomDetAPsiTab
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
noncomputable def lQ (t i : ℕ) : ℚ :=
  ((lTab.getD t []).getD i (0, 0)).1 * 2 ^ ((lTab.getD t []).getD i (0, 0)).2 / (lDen : ℚ)
theorem lDen_pos : 0 < Raw.lDen := by decide +kernel
def factF45 (n : ℕ) : ℕ := n.factorial
def pow20F45 (n : ℕ) : ℕ := Nat.pow 20 n
theorem nat_blt_false_md {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa [Nat.blt_eq] using hb) h
theorem factF45_eq (n : ℕ) : factF45 n = n.factorial := rfl
theorem pow20F45_eq (n : ℕ) : pow20F45 n = 20 ^ n := rfl
abbrev FracZ := ℤ × ℕ
noncomputable def fzToQ (f : FracZ) : ℚ := (f.1 : ℚ) / (f.2 : ℚ)
def isZeroZ (c : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) c (fun n => Nat.beq n 0) (fun _ => false)
theorem isZeroZ_iff (c : ℤ) : isZeroZ c = true ↔ c = 0 := by
  cases c <;> simp [isZeroZ]
def ieqZ (a b : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun n => Nat.beq m n))
theorem ieqZ_iff (a b : ℤ) : ieqZ a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ieqZ]
def fzIsZero (a : FracZ) : Bool := isZeroZ a.1 || Nat.beq a.2 0
theorem fzToQ_of_isZero {a : FracZ} (h : fzIsZero a = true) : fzToQ a = 0 := by
  unfold fzIsZero at h
  rw [Bool.or_eq_true, isZeroZ_iff, Nat.beq_eq] at h
  unfold fzToQ
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]
theorem fz_ne_zero_of_not_isZero {a : FracZ} (h : ¬ fzIsZero a = true) :
    a.1 ≠ 0 ∧ a.2 ≠ 0 := by
  unfold fzIsZero at h
  rw [Bool.or_eq_true, isZeroZ_iff, Nat.beq_eq, not_or] at h
  exact h
def fzZero : FracZ := (0, 1)
theorem fzToQ_zero : fzToQ fzZero = 0 := by simp [fzZero, fzToQ]
def fzOfZ (z : ℤ) : FracZ := (z, 1)
theorem fzToQ_ofZ (z : ℤ) : fzToQ (fzOfZ z) = (z : ℚ) := by simp [fzOfZ, fzToQ]
def fzNeg (a : FracZ) : FracZ := (Int.neg a.1, a.2)
theorem fzToQ_neg (a : FracZ) : fzToQ (fzNeg a) = -fzToQ a := by
  change ((-a.1 : ℤ) : ℚ) / (a.2 : ℚ) = -((a.1 : ℚ) / (a.2 : ℚ))
  rw [Int.cast_neg, neg_div]
def fzMul (a b : FracZ) : FracZ := (Int.mul a.1 b.1, Nat.mul a.2 b.2)
theorem fzToQ_mul (a b : FracZ) : fzToQ (fzMul a b) = fzToQ a * fzToQ b := by
  change ((a.1 * b.1 : ℤ) : ℚ) / ((a.2 * b.2 : ℕ) : ℚ) = (a.1 : ℚ) / (a.2 : ℚ) * ((b.1 : ℚ) / (b.2 : ℚ))
  push_cast
  rw [div_mul_div_comm]
def fzAdd (a b : FracZ) : FracZ :=
  cond (fzIsZero a) b (cond (fzIsZero b) a
    (cond (Nat.beq a.2 b.2) (Int.add a.1 b.1, a.2)
      (let g := Nat.gcd a.2 b.2
       let qa := Nat.div a.2 g
       let qb := Nat.div b.2 g
       (Int.add (Int.mul a.1 (Int.ofNat qb)) (Int.mul b.1 (Int.ofNat qa)), Nat.mul a.2 qb))))
theorem fzToQ_add (a b : FracZ) : fzToQ (fzAdd a b) = fzToQ a + fzToQ b := by
  unfold fzAdd
  cases ha : fzIsZero a
  case true => simp [fzToQ_of_isZero ha]
  rw [Bool.cond_false]
  cases hb : fzIsZero b
  case true => simp [fzToQ_of_isZero hb]
  rw [Bool.cond_false]
  cases he : Nat.beq a.2 b.2 with
  | true =>
    change ((a.1 + b.1 : ℤ) : ℚ) / (a.2 : ℚ) = _
    unfold fzToQ
    rw [Int.cast_add, add_div, Nat.beq_eq.mp he]
  | false =>
    rw [Bool.cond_false]
    have ha2 : a.2 ≠ 0 := by intro h; simp [fzIsZero, h] at ha
    have hb2 : b.2 ≠ 0 := by intro h; simp [fzIsZero, h] at hb
    set g := Nat.gcd a.2 b.2
    set qa := a.2 / g
    set qb := b.2 / g
    have hga : g * qa = a.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a.2 b.2)
    have hgb : g * qb = b.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a.2 b.2)
    have hqa0 : (qa : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => ha2 (by rw [← hga, h0, Nat.mul_zero])
    have hqb0 : (qb : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hb2 (by rw [← hgb, h0, Nat.mul_zero])
    have hcomm : a.2 * qb = b.2 * qa := by
      calc a.2 * qb = g * qa * qb := by rw [hga]
        _ = g * qb * qa := by rw [Nat.mul_right_comm]
        _ = b.2 * qa := by rw [hgb]
    unfold fzToQ
    change ((a.1 * (qb : ℤ) + b.1 * (qa : ℤ) : ℤ) : ℚ) / ((a.2 * qb : ℕ) : ℚ) = _
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, add_div]
    congr 1
    · rw [Nat.cast_mul, mul_div_mul_right _ _ hqb0]
    · rw [hcomm, Nat.cast_mul, mul_div_mul_right _ _ hqa0]
def fzSub (a b : FracZ) : FracZ := fzAdd a (fzNeg b)
theorem fzToQ_sub (a b : FracZ) : fzToQ (fzSub a b) = fzToQ a - fzToQ b := by
  unfold fzSub; rw [fzToQ_add, fzToQ_neg, sub_eq_add_neg]
def fzSumN (N : ℕ) (F : ℕ → FracZ) : FracZ :=
  Nat.rec (motive := fun _ => FracZ) fzZero (fun k ih => fzAdd ih (F k)) N
theorem fzToQ_sumN (N : ℕ) (F : ℕ → FracZ) :
    fzToQ (fzSumN N F) = sumN N (fun k => fzToQ (F k)) := by
  induction N with
  | zero => simp [fzSumN, fzZero, fzToQ, sumN]
  | succ n ih =>
    change fzToQ (fzAdd (fzSumN n F) (F n)) = sumN n (fun k => fzToQ (F k)) + fzToQ (F n)
    rw [fzToQ_add, ih]
def signZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => Int.neg (signZ n)
theorem signZ_cast (n : ℕ) : ((signZ n : ℤ) : ℚ) = (-1 : ℚ) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change ((-signZ m : ℤ) : ℚ) = (-1 : ℚ) ^ (m + 1)
    rw [Int.cast_neg, ih, pow_succ]; ring
noncomputable def fzEqTab (f : FracZ) (e : ℤ × ℕ) : Bool :=
  Nat.blt 0 f.2 &&
    ieqZ (Int.mul f.1 (Int.ofNat Raw.lDen))
         (Int.mul (Int.mul e.1 (Int.ofNat (Nat.pow 2 e.2))) (Int.ofNat f.2))
theorem fzEqTab_eq_lQ {f : FracZ} {t i : ℕ}
    (h : fzEqTab f ((Raw.lTab.getD t []).getD i (0, 0)) = true) :
    fzToQ f = lQ t i := by
  unfold fzEqTab at h
  rw [Bool.and_eq_true, Nat.blt_eq, ieqZ_iff] at h
  rcases h with ⟨hf2, heq⟩
  have hf2q : (f.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf2)
  have hldenq : (Raw.lDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt lDen_pos)
  unfold fzToQ lQ
  rw [div_eq_div_iff hf2q hldenq]
  set e := (Raw.lTab.getD t []).getD i (0, 0)
  have hq : ((Int.mul f.1 (Int.ofNat Raw.lDen) : ℤ) : ℚ) =
      ((Int.mul (Int.mul e.1 (Int.ofNat (Nat.pow 2 e.2))) (Int.ofNat f.2) : ℤ) : ℚ) :=
    congrArg Int.cast heq
  change ((f.1 * (Raw.lDen : ℤ) : ℤ) : ℚ) =
    ((e.1 * ((2 ^ e.2 : ℕ) : ℤ) * (f.2 : ℤ) : ℤ) : ℚ) at hq
  push_cast at hq
  linarith
def psiTab : List (List (List (List ℤ))) := [
  [
    [[23040], [11520], [0]],
    [[11520, -23040, 0], [2400, 2880, -17280, 3840, 0], [2880, -11520, 11520, 0]],
    [[2880, -11520, 11520, 0], [420, 480, -7200, 9600, -960, 0], [960, -5760, 11520, -7680, 0]],
    [[480, -2880, 5760, -3840, 0], [60, 0, -1440, 3840, -2880, 0, 0], [180, -1440, 4320, -5760, 2880, 0]]
  ],
  [
    [[0, 11520], [0, 5760], [0, 0]],
    [[1440, 0, -5760], [150, 1920, -3600, -1920, 480], [480, -1440, 0, 1920]],
    [[480, -1440, 0, 1920], [48, 330, -1680, 1200, 960, -96], [180, -960, 1440, 0, -960]],
    [[90, -480, 720, 0, -480], [9, 30, -360, 720, -240, -288, 0], [36, -270, 720, -720, 0, 288]]
  ],
  [
    [[0, 7680], [0, 3840], [0, 0]],
    [[960, 0, -3840], [100, 1280, -2400, -1280, 320], [320, -960, 0, 1280]],
    [[320, -960, 0, 1280], [32, 220, -1120, 800, 640, -64], [120, -640, 960, 0, -640]],
    [[60, -320, 480, 0, -320], [6, 20, -240, 480, -160, -192, 0], [24, -180, 480, -480, 0, 192]]
  ]
]
def psiEntry (kIdx m w : ℕ) : List ℤ :=
  (((psiTab.getD kIdx []).getD m []).getD w [])
def kappaOfIdx : ℕ → List ℚ
  | 0 => [1]
  | 1 => [0, 1 / 2]
  | _ => [0, 1 / 3]
def toRatList (D : ℕ) (zs : List ℤ) : List ℚ :=
  zs.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)
theorem psiEntry_eq : ∀ kIdx < 3, ∀ m < 4, ∀ w < 3,
    simpPsi (kappaOfIdx kIdx) m w = toRatList 23040 (psiEntry kIdx m w) := by
  decide +kernel
theorem peval_zero_toRatList (D : ℕ) (zs : List ℤ) :
    peval (toRatList D zs) 0 = ((zs.getD 0 0 : ℤ) : ℚ) / (D : ℚ) := by
  cases zs with
  | nil => simp [toRatList, peval]
  | cons z zs' =>
    change (z : ℚ) / (D : ℚ) + 0 * peval (toRatList D zs') 0 = (z : ℚ) / (D : ℚ)
    ring
def kqInts : List ℤ := [
  701372126819953, -527412685432815, 229730564552580, -15861164653711650,
  217460857166812350, -1732024515587660658, 8572136525453766720, -27629548674329719260,
  59553385282288497600, -86553703559577094750, 83917985313890407680, -52377211314118438020,
  19577981273760000000, -3825184242366522000, 0, 580044472274565480,
  0, -532213721138039850, 0, 392151636280404000,
  0, -197291220484987200, 0, 59633801345664000,
  0, -8144440209884160
]
theorem kq_eq_ints : kq = toRatList 696150000000000 kqInts := by decide +kernel
def ascP (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => Nat.mul (Nat.add (Nat.add u r) 1) (ascP u r)
theorem fact_mul_ascP (u : ℕ) : ∀ r, u.factorial * ascP u r = (u + r).factorial
  | 0 => by simp [ascP]
  | r + 1 => by
    rw [← Nat.add_assoc, Nat.factorial_succ]
    show u.factorial * ((u + r + 1) * ascP u r) = (u + r + 1) * (u + r).factorial
    rw [← Nat.mul_left_comm, fact_mul_ascP u r]
def monoPsiGo (D M : ℕ) : ℕ → List ℤ → List (ℕ × ℕ × ℤ)
  | _, [] => []
  | r, z :: zs =>
      let rest := monoPsiGo D M (Nat.add r 1) zs
      if z = 0 then rest
      else (0, Nat.add D r, Int.mul z (Int.ofNat (Nat.mul M (ascP D r)))) :: rest
def monoPsiSpecZ (D M : ℕ) (zs : List ℤ) : List (ℕ × ℕ × ℤ) :=
  monoPsiGo D M 0 zs
def aLetterInfo : ℕ → Option (ℕ × ℕ)
  | 4 => some (2, 0)
  | 5 => some (3, 0)
  | 6 => some (2, 1)
  | 7 => some (3, 2)
  | _ => none
theorem ldOf_aLetter (kq : List ℚ) {i d kIdx : ℕ} (h : aLetterInfo i = some (d, kIdx)) :
    ldOf kq i = LD.A d (kappaOfIdx kIdx) ∧ d < 4 ∧ kIdx < 3 := by
  match i with
  | 4 => injection h with heq; cases heq; exact ⟨rfl, by omega, by omega⟩
  | 5 => injection h with heq; cases heq; exact ⟨rfl, by omega, by omega⟩
  | 6 => injection h with heq; cases heq; exact ⟨rfl, by omega, by omega⟩
  | 7 => injection h with heq; cases heq; exact ⟨rfl, by omega, by omega⟩
  | 0 | 1 | 2 | 3 | _ + 8 => simp [aLetterInfo] at h
def momJZTab : List (List FracZ) := [
  [(1, 2), (5, 48), (1, 8)],
  [(1, 8), (5, 384), (1, 24)],
  [(19, 36), (317, 2880), (19, 144)],
  [(1, 64), (1, 3840), (1, 160)],
  [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (0, 1)],
  [(1, 40), (773, 64000), (1, 2400)],
  [(1, 20), (2153, 96000), (1, 400)],
  [(1, 20), (379, 19200), (1, 200)],
  [(1, 20), (13, 768), (3, 400)],
  [(1, 20), (1343, 96000), (1, 100)],
  [(1, 20), (1049, 96000), (1, 80)],
  [(1, 20), (743, 96000), (3, 200)],
  [(1, 20), (17, 3840), (7, 400)],
  [(1, 20), (19, 19200), (1, 50)],
  [(1, 20), (-601, 96000), (1, 40)],
  [(1, 20), (-967, 96000), (11, 400)],
  [(1, 20), (-269, 19200), (3, 100)],
  [(1, 20), (-347, 19200), (13, 400)],
  [(1, 20), (-2137, 96000), (7, 200)],
  [(1, 20), (-2551, 96000), (3, 80)],
  [(1, 20), (-2977, 96000), (1, 25)],
  [(1, 20), (-683, 19200), (17, 400)],
  [(1, 20), (-773, 19200), (9, 200)],
  [(1, 20), (-4327, 96000), (19, 400)],
  [(1, 2), (205334401708920541, 4015671660000000000), (643682994678239459, 4015671660000000000)],
  [(1, 20), (1139, 48000), (1, 800)]
]
def momJZF (x w : ℕ) : FracZ := (momJZTab.getD x []).getD w fzZero
def w0Z : ℕ → FracZ
  | 0 => (1, 1)
  | 1 => (1, 2)
  | _ => (0, 1)
theorem fzToQ_w0Z {w : ℕ} (hw : w < 3) : fzToQ (w0Z w) = w0 w := by
  match w, hw with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
  | 2, _ => decide +kernel
  | _ + 3, h => exact absurd h (by omega)
def paddZ : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: paddZ a []
  | x :: a, y :: b => Int.add x y :: paddZ a b
def pscaleZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: b => Int.mul c y :: pscaleZ c b
def pmulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: a, b => paddZ (pscaleZ c b) (0 :: pmulZ a b)
theorem toRatList_paddZ (D : ℕ) :
    ∀ a b : List ℤ, toRatList D (paddZ a b) = padd (toRatList D a) (toRatList D b)
  | [], _ => rfl
  | x :: a, [] => by
    show (x : ℚ) / (D : ℚ) :: toRatList D (paddZ a []) =
      (x : ℚ) / (D : ℚ) :: padd (toRatList D a) []
    rw [toRatList_paddZ D a []]; rfl
  | x :: a, y :: b => by
    show ((x + y : ℤ) : ℚ) / (D : ℚ) :: toRatList D (paddZ a b) =
      ((x : ℚ) / (D : ℚ) + (y : ℚ) / (D : ℚ)) :: padd (toRatList D a) (toRatList D b)
    rw [toRatList_paddZ D a b, Int.cast_add, add_div]
theorem toRatList_pscaleZ (D1 D2 : ℕ) (c : ℤ) :
    ∀ b : List ℤ, toRatList (D1 * D2) (pscaleZ c b) = pscale ((c : ℚ) / (D1 : ℚ)) (toRatList D2 b)
  | [] => rfl
  | y :: b => by
    show ((c * y : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) :: toRatList (D1 * D2) (pscaleZ c b) =
      ((c : ℚ) / (D1 : ℚ)) * ((y : ℚ) / (D2 : ℚ)) :: pscale ((c : ℚ) / (D1 : ℚ)) (toRatList D2 b)
    rw [toRatList_pscaleZ D1 D2 c b]; push_cast; rw [div_mul_div_comm]
theorem toRatList_pmulZ (D1 D2 : ℕ) :
    ∀ a b : List ℤ, toRatList (D1 * D2) (pmulZ a b) = pmul (toRatList D1 a) (toRatList D2 b)
  | [], _ => rfl
  | c :: a, b => by
    show toRatList (D1 * D2) (paddZ (pscaleZ c b) (0 :: pmulZ a b)) =
      padd (pscale ((c : ℚ) / (D1 : ℚ)) (toRatList D2 b)) (0 :: pmul (toRatList D1 a) (toRatList D2 b))
    rw [toRatList_paddZ, toRatList_pscaleZ, ← toRatList_pmulZ D1 D2 a b]
    congr 1; simp [toRatList]
def pintM1Z (D : ℕ) : ℕ → List ℤ → FracZ
  | _, [] => fzZero
  | m, z :: zs => fzAdd (z, Nat.mul D (Nat.add m 1)) (pintM1Z D (Nat.add m 1) zs)
theorem pintM_toRatList_one (D : ℕ) :
    ∀ (zs : List ℤ) (m : ℕ), pintM (toRatList D zs) m 1 = fzToQ (pintM1Z D m zs)
  | [], _ => by simp [toRatList, pintM, pintM1Z, fzZero, fzToQ]
  | z :: zs, m => by
    have hcons : toRatList D (z :: zs) = ((z : ℚ) / (D : ℚ)) :: toRatList D zs := rfl
    rw [hcons]
    change ((z : ℚ) / (D : ℚ)) * (1 : ℚ) ^ (m + 1) / ((m : ℚ) + 1) +
        pintM (toRatList D zs) (m + 1) 1 =
      fzToQ (fzAdd (z, Nat.mul D (Nat.add m 1)) (pintM1Z D (Nat.add m 1) zs))
    rw [fzToQ_add, ← pintM_toRatList_one D zs (m + 1)]
    congr 1
    unfold fzToQ
    change ((z : ℚ) / (D : ℚ)) * (1 : ℚ) ^ (m + 1) / ((m : ℚ) + 1) =
      (z : ℚ) / ((D * (m + 1) : ℕ) : ℚ)
    push_cast; simp [div_div]
def wJZ : ℕ → ℕ × List ℤ
  | 0 => (1, [1])
  | 1 => (2, [1, -2, -1])
  | _ => (1, [0, 1])
theorem wJZ_eq {w : ℕ} (hw : w < 3) : wJ w = toRatList (wJZ w).1 (wJZ w).2 := by
  match w, hw with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
  | 2, _ => decide +kernel
  | _ + 3, h => exact absurd h (by omega)
def fzEqFrac (a b : FracZ) : Bool :=
  Nat.blt 0 a.2 && Nat.blt 0 b.2 && ieqZ (Int.mul a.1 (Int.ofNat b.2)) (Int.mul b.1 (Int.ofNat a.2))
theorem fzEqFrac_sound {a b : FracZ} (h : fzEqFrac a b = true) : fzToQ a = fzToQ b := by
  unfold fzEqFrac at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, ieqZ_iff] at h
  rcases h with ⟨⟨ha, hb⟩, heq⟩
  have haq : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbq : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  unfold fzToQ
  rw [div_eq_div_iff haq hbq]
  have hq : ((Int.mul a.1 (Int.ofNat b.2) : ℤ) : ℚ) = ((Int.mul b.1 (Int.ofNat a.2) : ℤ) : ℚ) :=
    congrArg Int.cast heq
  change ((a.1 * (b.2 : ℤ) : ℤ) : ℚ) = ((b.1 * (a.2 : ℤ) : ℤ) : ℚ) at hq
  push_cast at hq; exact hq
private theorem kq_momJ_chk : ∀ w < 3,
    fzEqFrac (pintM1Z (696150000000000 * (wJZ w).1) 0 (pmulZ kqInts (wJZ w).2)) (momJZF 27 w) = true := by
  decide +kernel
theorem kq_momJ_eq {w : ℕ} (hw : w < 3) : momJ [(1, kq)] (wJ w) = fzToQ (momJZF 27 w) := by
  change pintM (pmul kq (wJ w)) 0 1 + 0 = fzToQ (momJZF 27 w)
  rw [add_zero, kq_eq_ints, wJZ_eq hw, ← toRatList_pmulZ, pintM_toRatList_one]
  exact fzEqFrac_sound (kq_momJ_chk w hw)
noncomputable def walkTab (evalF : List ℕ → Option FracZ) : List (List ℕ) → List (ℤ × ℕ) → Bool
  | [], _ => true
  | _, [] => false
  | w :: ws, e :: es =>
    match evalF w with
    | some f => fzEqTab f e && walkTab evalF ws es
    | none => false
theorem walkTab_sound (evalF : List ℕ → Option FracZ) :
    ∀ (ws : List (List ℕ)) (es : List (ℤ × ℕ)) (i : ℕ),
      i < ws.length →
      walkTab evalF ws es = true →
      ∃ f, evalF (ws.getD i []) = some f ∧ fzEqTab f (es.getD i (0, 0)) = true
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => by simp [walkTab] at h
  | w :: _, e :: _, 0, _, h => by
    unfold walkTab at h
    cases hd : evalF w with
    | none => rw [hd] at h; cases h
    | some f =>
      rw [hd, Bool.and_eq_true] at h
      exact ⟨f, hd, h.1⟩
  | w :: ws, _ :: es, i + 1, hi, h => by
    unfold walkTab at h
    cases hd : evalF w with
    | none => rw [hd] at h; cases h
    | some f =>
      rw [hd, Bool.and_eq_true] at h
      exact walkTab_sound evalF ws es i (Nat.lt_of_succ_lt_succ hi) h.2
theorem rawW_len227 : Raw.rawW.length = 227 := by decide +kernel
noncomputable def walkRows : List (List ℕ → Option FracZ) → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | [], _, _ => true
  | _ :: _, _, [] => false
  | f :: fs, ws, row :: rows => walkTab f ws row && walkRows fs ws rows
theorem walkRows_sound :
    ∀ (fs : List (List ℕ → Option FracZ)) (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))) (t : ℕ),
      t < fs.length →
      walkRows fs ws rows = true →
      walkTab (fs.getD t (fun _ => none)) ws (rows.getD t []) = true
  | [], _, _, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, h => by simp [walkRows] at h
  | _ :: _, _, _ :: _, 0, _, h => by
    unfold walkRows at h
    rw [Bool.and_eq_true] at h
    exact h.1
  | _ :: fs, ws, _ :: rows, t + 1, ht, h => by
    unfold walkRows at h
    rw [Bool.and_eq_true] at h
    exact walkRows_sound fs ws rows t (Nat.lt_of_succ_lt_succ ht) h.2
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetAPsiTab
section Src_Distinct67_WPF_MomDSCheckJ
namespace Distinct67.WPF.MD
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
namespace FastJ
private theorem padd_nil_l (b : List ℚ) : padd [] b = b := rfl
private theorem padd_cons_nil (x : ℚ) (a : List ℚ) : padd (x :: a) [] = x :: padd a [] := rfl
private theorem padd_cons_cons (x : ℚ) (a : List ℚ) (y : ℚ) (b : List ℚ) :
    padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
private theorem padd_nil_r : ∀ a : List ℚ, padd a [] = a
  | [] => rfl
  | x :: a => by rw [padd_cons_nil, padd_nil_r a]
private theorem pscale_nil (c : ℚ) : pscale c [] = [] := rfl
private theorem pscale_cons (c y : ℚ) (b : List ℚ) : pscale c (y :: b) = c * y :: pscale c b := rfl
private theorem pmul_nil (b : List ℚ) : pmul [] b = [] := rfl
private theorem pmul_cons (c : ℚ) (a b : List ℚ) :
    pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
private theorem sumM_cons (d x : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) :
    sumM d (x :: Q) n Mn = x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)) := rfl
private theorem add_pair_swap (a b c d : ℚ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b, add_left_comm b c, ← add_assoc a c]
private theorem add_triple_swap (p1 q1 r1 p2 q2 r2 : ℚ) :
    (p1 + q1 + r1) + (p2 + q2 + r2) = (p1 + p2) + (q1 + q2) + (r1 + r2) := by
  rw [add_pair_swap (p1 + q1) r1 (p2 + q2) r2, add_pair_swap p1 q1 p2 q2]
private theorem sub4_comm (a b c d : ℚ) : a - b - c + d = (a - c) - (b - d) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  rw [add_left_comm (-b) (-c)]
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
    rw [ih]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_left_comm (-g z)]
private theorem Mq_step (j n : ℕ) (d : ℚ) : Mq j n d * d / ((n : ℚ) + 1) = Mq j (n + 1) d := by
  unfold Mq
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, div_div, mul_assoc ((2 : ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)),
    mul_comm ((n : ℚ) + 1) ((Nat.factorial n : ℕ) : ℚ)]
private def evalPoly (F : ℚ → ℕ → ℚ) (c : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, a :: Q => a * F c n + evalPoly F c (n + 1) Q
private theorem evalPoly_zero_of_ge (F : ℚ → ℕ → ℚ) (hF : ∀ c' n', 1 / 2 ≤ c' → F c' n' = 0)
    {c : ℚ} (hc : 1 / 2 ≤ c) : ∀ (n : ℕ) (Q : List ℚ), evalPoly F c n Q = 0
  | _, [] => rfl
  | n, a :: Q => by simp only [evalPoly, hF c n hc, mul_zero, zero_add, evalPoly_zero_of_ge F hF hc]
private theorem evalPoly_padd (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F c n (padd Q1 Q2) = evalPoly F c n Q1 + evalPoly F c n Q2
  | [], Q2, n => by simp only [padd_nil_l, evalPoly, zero_add]
  | a :: Q1, [], n => by rw [padd_nil_r, evalPoly, add_zero]
  | a :: Q1, b :: Q2, n => by
    rw [padd_cons_cons, evalPoly, evalPoly, evalPoly, evalPoly_padd F c Q1 Q2 (n + 1), add_mul,
      add_pair_swap]
private theorem evalPoly_pscale (F : ℚ → ℕ → ℚ) (c s : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalPoly F c n (pscale s Q) = s * evalPoly F c n Q
  | [], n => by simp only [pscale_nil, evalPoly, mul_zero]
  | a :: Q, n => by
    rw [pscale_cons, evalPoly, evalPoly, evalPoly_pscale F c s Q (n + 1), mul_add, mul_assoc]
private theorem evalPoly_F_zero (c : ℚ) : ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun _ _ => 0) c n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, mul_zero, zero_add, evalPoly_F_zero c]
private theorem evalPoly_F_add (F1 F2 : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ),
      evalPoly (fun c' n' => F1 c' n' + F2 c' n') c n Q = evalPoly F1 c n Q + evalPoly F2 c n Q
  | _, [] => by simp only [evalPoly, add_zero]
  | n, a :: Q => by
    simp only [evalPoly, mul_add, evalPoly_F_add F1 F2 c (n + 1) Q]
    rw [add_pair_swap]
private theorem evalPoly_F_scale (F : ℚ → ℕ → ℚ) (a c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun c' n' => a * F c' n') c n Q = a * evalPoly F c n Q
  | _, [] => by simp only [evalPoly, mul_zero]
  | n, q :: Q => by
    simp only [evalPoly, evalPoly_F_scale F a c (n + 1) Q, mul_add]
    rw [← mul_assoc q a, mul_comm q a, mul_assoc]
private theorem evalPoly_F_shift (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun c' n' => F c' (n' + 1)) c n Q = evalPoly F c (n + 1) Q
  | _, [] => rfl
  | n, a :: Q => by simp only [evalPoly, evalPoly_F_shift F c (n + 1) Q]
private theorem evalPoly_pmul_r (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F c n (pmul Q1 Q2) = evalPoly (fun c' n' => evalPoly F c' n' Q1) c n Q2
  | [], Q2, n => by
    rw [pmul_nil, evalPoly]
    change 0 = evalPoly (fun _ _ => 0) c n Q2
    exact (evalPoly_F_zero c n Q2).symm
  | a :: Q1, Q2, n => by
    rw [pmul_cons, evalPoly_padd, evalPoly_pscale, evalPoly, zero_mul, zero_add,
      evalPoly_pmul_r F c Q1 Q2 (n + 1), ← evalPoly_F_shift (fun c' n' => evalPoly F c' n' Q1) c n Q2,
      ← evalPoly_F_scale F a c n Q2, ← evalPoly_F_add]
    rfl
private def evalQ (j : ℕ) (c : ℚ) (n : ℕ) (Q : List ℚ) : ℚ :=
  if c < 1 / 2 then sumM (1 / 2 - c) Q n (Mq j n (1 / 2 - c)) else 0
private def eval0 (j : ℕ) (c : ℚ) (n : ℕ) : ℚ :=
  if c < 1 / 2 then Mq j n (1 / 2 - c) else 0
private theorem eval0_ge (j : ℕ) (c : ℚ) (n : ℕ) (hc : 1 / 2 ≤ c) : eval0 j c n = 0 := by
  unfold eval0; simp only [not_lt.mpr hc, ite_false]
private theorem evalQ_eq_evalPoly (j : ℕ) (c : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalQ j c n Q = evalPoly (eval0 j) c n Q
  | [], n => by unfold evalQ; split_ifs <;> rfl
  | a :: Q, n => by
    unfold evalQ
    split_ifs with h
    · rw [sumM_cons, Mq_step, evalPoly]
      have h0 : eval0 j c n = Mq j n (1 / 2 - c) := by unfold eval0; simp only [h, ite_true]
      rw [h0, ← evalQ_eq_evalPoly j c Q (n + 1)]
      unfold evalQ; simp only [h, ite_true]
    · rw [evalPoly_zero_of_ge (eval0 j) (eval0_ge j) (not_lt.mp h)]
private def applyPcs (ps : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => step c n (borel x.2) - step (c + x.1) n (borel (pshift x.2 x.1)) + ih) ps
private theorem applyPcs_nil (c : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs [] c n step = 0 := rfl
private theorem applyPcs_cons (x : ℚ × List ℚ) (xs : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ)
    (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs (x :: xs) c n step =
      step c n (borel x.2) - step (c + x.1) n (borel (pshift x.2 x.1)) + applyPcs xs c n step := rfl
private def applySpecRaw (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => x.2.2 * F (c + x.1) (n + x.2.1) + ih) sp
private theorem applySpecRaw_nil (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw [] c n F = 0 := rfl
private theorem applySpecRaw_cons (x : ℚ × ℕ × ℚ) (xs : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    applySpecRaw (x :: xs) c n F = x.2.2 * F (c + x.1) (n + x.2.1) + applySpecRaw xs c n F := rfl
private def applySpec (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  if c < 1 / 2 then applySpecRaw sp c n F else 0
private theorem applySpec_ge (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (c : ℚ) (n : ℕ)
    (hc : 1 / 2 ≤ c) : applySpec sp c n F = 0 := by
  unfold applySpec; simp only [not_lt.mpr hc, ite_false]
private theorem applySpec_F_add (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F1 F2 : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => F1 c' n' + F2 c' n') =
      applySpec sp c n F1 + applySpec sp c n F2 := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, add_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, add_pair_swap]
  · rw [add_zero]
private theorem applySpec_F_scale (sp : List (ℚ × ℕ × ℚ)) (a c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => a * F c' n') = a * applySpec sp c n F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, ← mul_assoc x.2.2 a,
        mul_comm x.2.2 a, mul_assoc]
  · rw [mul_zero]
private theorem applySpec_F_shift (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => F c' (n' + 1)) = applySpec sp c (n + 1) F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => rfl
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, Nat.add_right_comm n x.2.1 1]
  · rfl
private theorem applySpec_evalPoly (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ),
      applySpec sp c n (fun c' n' => evalPoly F c' n' Q) =
        evalPoly (fun c' n' => applySpec sp c' n' F) c n Q
  | [], n => by
    simp only [evalPoly]
    unfold applySpec
    split_ifs
    · induction sp with
      | nil => rfl
      | cons x xs ih => rw [applySpecRaw_cons, mul_zero, zero_add, ih]
    · rfl
  | a :: Q, n => by
    simp only [evalPoly]
    rw [applySpec_F_add, applySpec_F_scale,
      applySpec_F_shift sp c n (fun c' n' => evalPoly F c' n' Q),
      applySpec_evalPoly sp F c Q (n + 1)]
private def HasSpec (ps : List (ℚ × List ℚ)) (sp : List (ℚ × ℕ × ℚ)) : Prop :=
  ∀ (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ),
    0 ≤ c →
    (∀ c' n', 1 / 2 ≤ c' → F c' n' = 0) →
    applyPcs ps c n (evalPoly F) = applySpec sp c n F
private def toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : List (ℚ × ℕ × ℚ) :=
  List.rec (motive := fun _ => List (ℚ × ℕ × ℚ)) []
    (fun x _ ih => ((x.1 : ℚ) / 20, x.2.1, sc * (x.2.2 : ℚ)) :: ih) sp
private def spMaxD (sp : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => max x.2.1 ih) sp
private def applySpecZRaw (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun x _ ih => Int.add (Int.mul x.2.2 (F (Nat.add k x.1) (Nat.add n x.2.1))) ih) sp
private def applySpecZ (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  cond (Nat.blt k 10) (applySpecZRaw sp k n F) 0
private def eval0Z (N c2j k n : ℕ) : ℤ :=
  Distinct67.onNat n fun n => Distinct67.onNat k fun k =>
    cond (Nat.blt k 10)
      (Int.ofNat (Nat.mul (Nat.mul (Nat.mul c2j (Nat.pow (Nat.sub 10 k) n)) (pow20F45 (Nat.sub N n)))
        (Nat.div (factF45 N) (factF45 n))))
      0
private theorem nat_blt_10_iff (k : ℕ) : (Nat.blt k 10 = true) ↔ k < 10 := by
  simp [Nat.blt_eq]
private theorem nat_div20_lt_half (k : ℕ) : ((k : ℚ) / 20 < 1 / 2) ↔ k < 10 := by
  have h20 : (0 : ℚ) < 20 := by decide +kernel
  have hhalf : (1 / 2 : ℚ) = (10 : ℚ) / 20 := by decide +kernel
  rw [hhalf, div_lt_div_iff_of_pos_right h20, show (10 : ℚ) = ((10 : ℕ) : ℚ) from rfl, Nat.cast_lt]
private theorem eval0Z_eq (N j k n : ℕ) (hn : n ≤ N) :
    (eval0Z N (Nat.mul (Nat.pow 2 j) (factF45 j)) k n : ℚ) / ((pow20F45 N * factF45 N : ℕ) : ℚ) =
      eval0 j ((k : ℚ) / 20) n := by
  unfold eval0Z eval0
  simp only [Distinct67.onNat_eq]
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hbt, Bool.cond_true, hkq, ite_true]
    change ((((2 ^ j * factF45 j * (10 - k) ^ n * pow20F45 (N - n) * (factF45 N / factF45 n) : ℕ) : ℤ) : ℚ)) /
      ((pow20F45 N * factF45 N : ℕ) : ℚ) = _
    rw [factF45_eq j, factF45_eq N, factF45_eq n, pow20F45_eq N, pow20F45_eq (N - n)]
    unfold Mq
    have hd : (1 / 2 : ℚ) - (k : ℚ) / 20 = ((10 - k : ℕ) : ℚ) / 20 := by
      rw [show (1 / 2 : ℚ) = ((10 : ℕ) : ℚ) / 20 by decide +kernel, ← sub_div,
        Nat.cast_sub (le_of_lt hk)]
    rw [hd, div_pow, mul_div_assoc', div_div]
    have hdvd : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
    have hpow : 20 ^ n * 20 ^ (N - n) = 20 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]
    have hfac : n.factorial * (N.factorial / n.factorial) = N.factorial := Nat.mul_div_cancel' hdvd
    have hscale : ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) ≠ 0 := by
      have h1 : (20 : ℚ) ^ (N - n) ≠ 0 := pow_ne_zero _ (by decide +kernel)
      have h2 : ((N.factorial / n.factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdvd) (Nat.factorial_pos n)))
      exact mul_ne_zero h1 h2
    have hnum : ((((2 ^ j * j.factorial * (10 - k) ^ n * 20 ^ (N - n) * (N.factorial / n.factorial) : ℕ) : ℤ) : ℚ)) =
        ((2 : ℚ) ^ j * (j.factorial : ℚ) * ((10 - k : ℕ) : ℚ) ^ n) *
          ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        mul_assoc ((2 : ℚ) ^ j * (j.factorial : ℚ) * ((10 - k : ℕ) : ℚ) ^ n)]
    have hden : ((20 ^ N * N.factorial : ℕ) : ℚ) =
        ((20 : ℚ) ^ n * (n.factorial : ℚ)) *
          ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      have hdenN : 20 ^ N * N.factorial = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
        calc 20 ^ N * N.factorial
            = (20 ^ n * 20 ^ (N - n)) * (n.factorial * (N.factorial / n.factorial)) := by rw [hpow, hfac]
          _ = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (20 ^ (N - n)) n.factorial, ← Nat.mul_assoc]
      rw [hdenN, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, mul_div_mul_right _ _ hscale]
  · have hbf : Nat.blt k 10 = false := nat_blt_false_md hk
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
      push_cast; rw [add_div, mul_add, mul_div_assoc', mul_assoc, mul_div_assoc]
  · have hbf : Nat.blt k 10 = false := nat_blt_false_md hk
    have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hbf, Bool.cond_false, hkq, ite_false, Int.cast_zero, zero_div, mul_zero]
private def hatSpecZ (m : ℕ) : List (ℕ × ℕ × ℤ) :=
  Nat.casesOn m [(0, 0, 1), (0, 1, -20), (1, 1, 20)] fun m' =>
    Nat.casesOn m' [(0, 1, 20), (1, 1, -40), (2, 1, 20)] fun k =>
      [(k + 1, 1, 20), (k + 2, 1, -40), (k + 3, 1, 20)]
private theorem nonneg_hatPcs (m : ℕ) : ∀ z ∈ hatPcs m, (0 : ℚ) ≤ z.1 := by
  have h20 : (0 : ℚ) ≤ 20 := by decide +kernel
  cases m with
  | zero =>
    intro z hz
    change z ∈ [(1 / 20, [1, -20])] at hz
    simp only [List.mem_singleton] at hz; subst hz; decide +kernel
  | succ m' =>
    cases m' with
    | zero =>
      intro z hz
      change z ∈ [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] at hz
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
        rw [Nat.cast_succ, add_sub_cancel_right]
        exact Nat.cast_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _) h20
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel)) h20
private theorem hasSpec_half (p : List ℚ) (sp : List (ℚ × ℕ × ℚ))
    (h : ∀ c n F, evalPoly F c n (borel p) = applySpecRaw sp c n F) :
    HasSpec [(1 / 2, p)] sp := by
  intro c n F hc hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have hc2 : (1 / 2 : ℚ) ≤ c + 1 / 2 := le_add_of_nonneg_left hc
  rw [evalPoly_zero_of_ge F hF hc2, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · exact h c n F
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel p)
private theorem hasSpec_j0 : HasSpec [(1 / 2, [1])] (toSpec (1 / (1 : ℕ)) [(0, 0, 1)]) :=
  hasSpec_half [1] _ fun c n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + 0 =
      (1 / ((1 : ℕ) : ℚ)) * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) + 0
    simp
private theorem hasSpec_j1 : HasSpec [(1 / 2, [0, 1])] (toSpec (1 / (1 : ℕ)) [(0, 1, 1)]) :=
  hasSpec_half [0, 1] _ fun c n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + (1 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) + 0) =
      (1 / ((1 : ℕ) : ℚ)) * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) + 0
    simp
private theorem hasSpec_j2 : HasSpec [(1 / 2, [1, 2 / 3, -4 / 3])] (toSpec (1 / (3 : ℕ)) [(0, 0, 3), (0, 1, 2), (0, 2, -8)]) :=
  hasSpec_half [1, 2 / 3, -4 / 3] _ fun c n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
      (2 / 3 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
        (-4 / 3 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) + 0)) =
      (1 / ((3 : ℕ) : ℚ)) * ((3 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        ((1 / ((3 : ℕ) : ℚ)) * ((2 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
          ((1 / ((3 : ℕ) : ℚ)) * ((-8 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 2) + 0))
    simp; ring
private theorem hasSpec_j3 : HasSpec [(1 / 2, [0, 0, 0, 1])] (toSpec (1 / (1 : ℕ)) [(0, 3, 6)]) :=
  hasSpec_half [0, 0, 0, 1] _ fun c n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
      (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
        (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) +
          (1 * ((Nat.factorial 3 : ℕ) : ℚ) * F c (n + 3) + 0))) =
      (1 / ((1 : ℕ) : ℚ)) * ((6 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 3) + 0
    have h3 : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by decide +kernel
    rw [h3]; simp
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
  | nil => intro _; simp [padd_nil_l, borelFrom]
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
    intro i; rw [pscale_cons, borelFrom, borelFrom, pscale_cons, ih (i + 1), mul_assoc]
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
private theorem hasSpec_monoPsi (D M S : ℕ) (zs : List ℤ) :
    HasSpec [(1 / 2, pmul (pmono D ((M : ℚ) / (D.factorial : ℚ))) (toRatList S zs))]
      (toSpec (1 / (S : ℚ)) (monoPsiSpecZ D M zs)) :=
  hasSpec_half _ _ fun a n F => by
    rw [borel_eq_borelFrom, evalPoly_borelFrom_pmono, zero_add]
    simpa [monoPsiSpecZ, Nat.add_zero] using evalPoly_borelFrom_toRatList F a D M S n zs 0
private theorem hasSpec_kq :
    HasSpec [(1, kq)] (toSpec (1 / ((696150000000000 : ℕ) : ℚ)) (monoPsiSpecZ 0 1 kqInts)) := by
  intro c n F hc hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have hc1 : (1 / 2 : ℚ) ≤ c + 1 := by linarith
  rw [evalPoly_zero_of_ge F hF hc1, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · rw [kq_eq_ints, borel_eq_borelFrom]
    have h0 := evalPoly_borelFrom_toRatList F c 0 1 696150000000000 n kqInts 0
    simpa [monoPsiSpecZ] using h0
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel kq)
private theorem evalPoly_borel_lin (F : ℚ → ℕ → ℚ) (c : ℚ) (n : ℕ) (a b : ℚ) :
    evalPoly F c n (borel [a, b]) = a * F c n + b * F c (n + 1) := by
  change a * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + (b * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) + 0) = _
  simp
private theorem evalPoly_borel_pshift_lin (F : ℚ → ℕ → ℚ) (c x a b : ℚ) :
    ∀ n, evalPoly F c n (borel (pshift [a, b] x)) = (a + b * x) * F c n + b * F c (n + 1) := by
  intro n
  have hsh : pshift [a, b] x = [a + b * x, b, 0] := by
    change padd [a] (pmul [x, 1] (padd [b] (pmul [x, 1] []))) = _
    simp only [pmul_nil, pmul_cons, pscale_nil, pscale_cons, padd_nil_l, padd_cons_nil,
      padd_cons_cons, mul_zero, zero_add, add_zero, one_mul, mul_comm x b]
  rw [hsh]
  change (a + b * x) * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
    (b * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
      (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) + 0)) = _
  simp
private theorem hasSpec_hatPcs (m : ℕ) : HasSpec (hatPcs m) (toSpec (1 / ((1 : ℕ) : ℚ)) (hatSpecZ m)) := by
  intro c n F _ hF
  have hzero : ∀ (l : List (ℚ × List ℚ)), (∀ x ∈ l, (0 : ℚ) ≤ x.1) → 1 / 2 ≤ c →
      applyPcs l c n (evalPoly F) = 0 := by
    intro l hl hc
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, evalPoly_zero_of_ge F hF hc,
        evalPoly_zero_of_ge F hF (le_add_of_le_of_nonneg hc (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      simp
  unfold applySpec
  split_ifs with hlt
  · cases m with
    | zero =>
      change (evalPoly F c n (borel [1, -20]) - evalPoly F (c + 1 / 20) n (borel (pshift [1, -20] (1 / 20))) + 0) =
        (1 / ((1 : ℕ) : ℚ)) * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) +
          ((1 / ((1 : ℕ) : ℚ)) * ((-20 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            ((1 / ((1 : ℕ) : ℚ)) * ((20 : ℤ) : ℚ) * F (c + ((1 : ℕ) : ℚ) / 20) (n + 1) + 0))
      rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin]; simp; ring
    | succ m' =>
      cases m' with
      | zero =>
        change (evalPoly F c n (borel [-2, 40]) - evalPoly F (c + 1 / 20) n (borel (pshift [-2, 40] (1 / 20)))) +
          ((evalPoly F c n (borel [2, -20]) - evalPoly F (c + 2 / 20) n (borel (pshift [2, -20] (2 / 20)))) + 0) =
          (1 / ((1 : ℕ) : ℚ)) * ((20 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            ((1 / ((1 : ℕ) : ℚ)) * ((-40 : ℤ) : ℚ) * F (c + ((1 : ℕ) : ℚ) / 20) (n + 1) +
              ((1 / ((1 : ℕ) : ℚ)) * ((20 : ℤ) : ℚ) * F (c + ((2 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        simp; ring
      | succ k =>
        change (evalPoly F c n (borel [((k + 2 : ℕ) : ℚ) - 1, -20]) -
            evalPoly F (c + (((k + 2 : ℕ) : ℚ) - 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) - 1, -20] ((((k + 2 : ℕ) : ℚ) - 1) / 20)))) +
          ((evalPoly F c n (borel [-2 * ((k + 2 : ℕ) : ℚ), 40]) -
            evalPoly F (c + ((k + 2 : ℕ) : ℚ) / 20) n (borel (pshift [-2 * ((k + 2 : ℕ) : ℚ), 40] (((k + 2 : ℕ) : ℚ) / 20)))) +
          ((evalPoly F c n (borel [((k + 2 : ℕ) : ℚ) + 1, -20]) -
            evalPoly F (c + (((k + 2 : ℕ) : ℚ) + 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) + 1, -20] ((((k + 2 : ℕ) : ℚ) + 1) / 20)))) + 0)) =
          (1 / ((1 : ℕ) : ℚ)) * ((20 : ℤ) : ℚ) * F (c + ((k + 1 : ℕ) : ℚ) / 20) (n + 1) +
            ((1 / ((1 : ℕ) : ℚ)) * ((-40 : ℤ) : ℚ) * F (c + ((k + 2 : ℕ) : ℚ) / 20) (n + 1) +
              ((1 / ((1 : ℕ) : ℚ)) * ((20 : ℤ) : ℚ) * F (c + ((k + 3 : ℕ) : ℚ) / 20) (n + 1) + 0))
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
        simp only [Nat.cast_one, div_one, zero_mul, zero_add, add_zero, one_mul, Int.cast_ofNat, Int.cast_neg]
        calc (x1 * F c n + (-20) * F c (n + 1) - (-20) * F (c + x1 / 20) (n + 1)) +
              ((-2 * x2 * F c n + 40 * F c (n + 1) - 40 * F (c + x2 / 20) (n + 1)) +
              (x3 * F c n + (-20) * F c (n + 1) - (-20) * F (c + x3 / 20) (n + 1)))
            = (x1 + (-2 * x2) + x3) * F c n +
                (20 * F (c + x1 / 20) (n + 1) + (-40 * F (c + x2 / 20) (n + 1) + 20 * F (c + x3 / 20) (n + 1))) := by ring
          _ = _ := by rw [hsum, zero_mul, zero_add]
  · exact hzero _ (nonneg_hatPcs m) (not_lt.mp hlt)
private def oneGZZ (gI : Bool) (j scD : ℕ) (sp : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp with
  | [] => fzZero
  | _ =>
    let N := j + 1 + ge gI + spMaxD sp
    let c2j := Nat.mul (Nat.pow 2 j) (factF45 j)
    let num := applySpecZ sp 0 (j + 1 + ge gI) (eval0Z N c2j)
    (num, Nat.mul scD (Nat.mul (pow20F45 N) (factF45 N)))
private def twoGZZ (gI : Bool) (j scD1 : ℕ) (sp1 : List (ℕ × ℕ × ℤ))
    (scD2 : ℕ) (sp2 : List (ℕ × ℕ × ℤ)) : FracZ :=
  match sp1, sp2 with
  | [], _ => fzZero
  | _, [] => fzZero
  | _, _ =>
    let N := j + 2 + ge gI + spMaxD sp1 + spMaxD sp2
    let c2j := Nat.mul (Nat.pow 2 j) (factF45 j)
    let num := applySpecZ sp1 0 (j + 2 + ge gI) fun k1 n1 =>
      applySpecZ sp2 k1 n1 (eval0Z N c2j)
    (num, Nat.mul (Nat.mul scD1 scD2) (Nat.mul (pow20F45 N) (factF45 N)))
private theorem oneG_eq_oneGZZ {ps : List (ℚ × List ℚ)} {scD : ℕ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec (1 / (scD : ℚ)) sp)) (gI : Bool) (j : ℕ) :
    oneG gI j ps = fzToQ (oneGZZ gI j scD sp) := by
  have heq : ∀ l : List (ℚ × List ℚ), oneG gI j l = applyPcs l 0 (j + 1 + ge gI) (evalPoly (eval0 j)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change (sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1)) + oneG gI j xs = _
      rw [ih, applyPcs_cons]
      have h1 : sumG gI j 0 x.2 = evalPoly (eval0 j) 0 (j + 1 + ge gI) (borel x.2) := by
        rw [← evalQ_eq_evalPoly]; rfl
      have h2 : sumG gI j x.1 (pshift x.2 x.1) =
          evalPoly (eval0 j) (0 + x.1) (j + 1 + ge gI) (borel (pshift x.2 x.1)) := by
        rw [zero_add, ← evalQ_eq_evalPoly]; rfl
      rw [h1, h2]
  rw [heq ps, h 0 (j + 1 + ge gI) (eval0 j) le_rfl (eval0_ge j)]
  cases sp with
  | nil =>
    unfold applySpec oneGZZ
    split_ifs <;> simp [toSpec, applySpecRaw, fzZero, fzToQ]
  | cons x xs =>
    unfold oneGZZ
    have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
    rw [h0q, applySpec_toSpec (1 / (scD : ℚ)) (x :: xs) 0 (j + 1 + ge gI)
      (j + 1 + ge gI + spMaxD (x :: xs)) _ _ (eval0 j) le_rfl (fun k' n' hn' => eval0Z_eq _ j k' n' hn')]
    unfold fzToQ
    change (1 / (scD : ℚ)) * ((applySpecZ (x :: xs) 0 (j + 1 + ge gI)
        (eval0Z (j + 1 + ge gI + spMaxD (x :: xs)) (Nat.mul (Nat.pow 2 j) (factF45 j))) : ℚ) /
        ((pow20F45 (j + 1 + ge gI + spMaxD (x :: xs)) * factF45 (j + 1 + ge gI + spMaxD (x :: xs)) : ℕ) : ℚ)) =
      (applySpecZ (x :: xs) 0 (j + 1 + ge gI)
        (eval0Z (j + 1 + ge gI + spMaxD (x :: xs)) (Nat.mul (Nat.pow 2 j) (factF45 j))) : ℚ) /
        ((scD * (pow20F45 (j + 1 + ge gI + spMaxD (x :: xs)) * factF45 (j + 1 + ge gI + spMaxD (x :: xs))) : ℕ) : ℚ)
    push_cast; ring
private theorem applySpec_toSpec_scale (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec (toSpec sc sp) c n F = sc * applySpec (toSpec 1 sp) c n F := by
  unfold applySpec; split_ifs
  · induction sp with
    | nil => simp only [toSpec, applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      change sc * (x.2.2 : ℚ) * F (c + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) c n F =
        sc * (1 * (x.2.2 : ℚ) * F (c + (x.1 : ℚ) / 20) (n + x.2.1) +
          applySpecRaw (toSpec 1 xs) c n F)
      rw [ih, one_mul, mul_add, mul_assoc]
  · rw [mul_zero]
private theorem twoG_eq_applyPcs (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) :
    twoG gI j ρ1 ρ2 =
      applyPcs ρ1 0 (j + 2 + ge gI) (fun c1 n1 q1 =>
        applyPcs ρ2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2))) := by
  have hpair : ∀ x y : ℚ × List ℚ,
      pairG gI j x y =
        (evalPoly (eval0 j) 0 (j + 2 + ge gI) (pmul (borel x.2) (borel y.2)) -
         evalPoly (eval0 j) (0 + y.1) (j + 2 + ge gI) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
        (evalPoly (eval0 j) (0 + x.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
         evalPoly (eval0 j) (0 + x.1 + y.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1)))) := by
    intro x y
    unfold pairG
    have hc : ∀ c q1 q2, convG gI j c q1 q2 = evalPoly (eval0 j) c (j + 2 + ge gI) (pmul (borel q1) (borel q2)) := by
      intro c q1 q2; rw [← evalQ_eq_evalPoly]; rfl
    rw [hc, hc, hc, hc, zero_add, zero_add]
    exact sub4_comm _ _ _ _
  induction ρ1 with
  | nil => rfl
  | cons x xs ih1 =>
    change List.rec 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + twoG gI j xs ρ2 = _
    rw [ih1, applyPcs_cons]
    congr 1
    have hinner : List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 =
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 =>
          ((evalPoly (eval0 j) 0 (j + 2 + ge gI) (pmul (borel x.2) (borel y.2)) -
            evalPoly (eval0 j) (0 + y.1) (j + 2 + ge gI) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
           (evalPoly (eval0 j) (0 + x.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
            evalPoly (eval0 j) (0 + x.1 + y.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))))) + ih2) ρ2 := by
      congr 1; funext y _ ih2; rw [hpair]
    rw [hinner, list_rec_sub]; rfl
private theorem twoG_eq_twoGZZ {ps1 ps2 : List (ℚ × List ℚ)} {scD1 scD2 : ℕ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec (1 / (scD1 : ℚ)) sp1))
    (h2 : HasSpec ps2 (toSpec (1 / (scD2 : ℚ)) sp2))
    (hpos1 : ∀ x ∈ ps1, (0 : ℚ) ≤ x.1) (gI : Bool) (j : ℕ) :
    twoG gI j ps1 ps2 = fzToQ (twoGZZ gI j scD1 sp1 scD2 sp2) := by
  rw [twoG_eq_applyPcs]
  have hstep : ∀ c1 n1 q1, 0 ≤ c1 →
      applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
      evalPoly (fun c2 n2 => applySpec (toSpec (1 / (scD2 : ℚ)) sp2) c2 n2 (eval0 j)) c1 n1 q1 := by
    intro c1 n1 q1 hc1
    have hpm : (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
        evalPoly (fun c2 n2 => evalPoly (eval0 j) c2 n2 q1) := by
      funext c2 n2 q2; exact evalPoly_pmul_r (eval0 j) c2 q1 q2 n2
    rw [hpm, h2 c1 n1 _ hc1 (fun c' n' hc' => evalPoly_zero_of_ge (eval0 j) (eval0_ge j) hc' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x.1) →
      applyPcs l 0 (j + 2 + ge gI) (fun c1 n1 q1 =>
        applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2))) =
      applyPcs l 0 (j + 2 + ge gI)
        (evalPoly (fun c2 n2 => applySpec (toSpec (1 / (scD2 : ℚ)) sp2) c2 n2 (eval0 j))) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep 0 _ _ le_rfl,
        hstep (0 + x.1) _ _ (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [houter ps1 hpos1, h1 0 (j + 2 + ge gI) _ le_rfl (applySpec_ge (toSpec (1 / (scD2 : ℚ)) sp2) (eval0 j))]
  cases sp1 with
  | nil =>
    unfold applySpec twoGZZ
    split_ifs <;> simp [toSpec, applySpecRaw, fzZero, fzToQ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      have h0 : ∀ c2 n2, applySpec (toSpec (1 / (scD2 : ℚ)) []) c2 n2 (eval0 j) = 0 := fun c2 n2 => by
        unfold applySpec; split_ifs <;> rfl
      simp_rw [h0]
      unfold applySpec twoGZZ
      split_ifs
      · have hz : ∀ l : List (ℕ × ℕ × ℤ), applySpecRaw (toSpec (1 / (scD1 : ℚ)) l) 0 (j + 2 + ge gI) (fun _ _ => 0) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons z zs ihz =>
            change (1 / (scD1 : ℚ)) * (z.2.2 : ℚ) * 0 + applySpecRaw (toSpec (1 / (scD1 : ℚ)) zs) 0 (j + 2 + ge gI) (fun _ _ => 0) = 0
            rw [mul_zero, zero_add, ihz]
        rw [hz]; simp [fzZero, fzToQ]
      · simp [fzZero, fzToQ]
    | cons x2 xs2 =>
      unfold twoGZZ
      set sp1' := x1 :: xs1
      set sp2' := x2 :: xs2
      set N := j + 2 + ge gI + spMaxD sp1' + spMaxD sp2'
      set D : ℚ := ((pow20F45 N * factF45 N : ℕ) : ℚ)
      have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
      rw [h0q]
      simp_rw [applySpec_toSpec_scale (1 / (scD2 : ℚ)) sp2', applySpec_F_scale]
      have haux := applySpec_toSpec (1 / (scD1 : ℚ)) sp1' 0 (j + 2 + ge gI) (j + 2 + ge gI + spMaxD sp1') D
        (fun k1 n1 => applySpecZ sp2' k1 n1 (eval0Z N (Nat.mul (Nat.pow 2 j) (factF45 j))))
        (fun c1 n1 => applySpec (toSpec (1 : ℚ) sp2') c1 n1 (eval0 j))
        le_rfl (fun k1 n1 hn1 => by
          have := applySpec_toSpec (1 : ℚ) sp2' k1 n1 N D
            (eval0Z N (Nat.mul (Nat.pow 2 j) (factF45 j))) (eval0 j)
            (Nat.add_le_add_right hn1 (spMaxD sp2')) (fun k' n' hn' => eval0Z_eq N j k' n' hn')
          rw [one_mul] at this; exact this.symm)
      rw [haux]
      unfold fzToQ
      change (1 / (scD2 : ℚ)) * ((1 / (scD1 : ℚ)) * (_ / D)) =
        _ / (((scD1 * scD2) * (pow20F45 N * factF45 N) : ℕ) : ℚ)
      rw [Nat.cast_mul, Nat.cast_mul]
      change (1 / (scD2 : ℚ)) * ((1 / (scD1 : ℚ)) * (_ / D)) =
        _ / (((scD1 : ℚ) * (scD2 : ℚ)) * D)
      ring
private def fastSpec (x : ℕ) : Option (List (ℚ × List ℚ) × ℕ × List (ℕ × ℕ × ℤ)) :=
  if x = 0 then some ([(1 / 2, [1])], 1, [(0, 0, 1)])
  else if x = 1 then some ([(1 / 2, [0, 1])], 1, [(0, 1, 1)])
  else if x = 2 then some ([(1 / 2, [1, 2 / 3, -4 / 3])], 3, [(0, 0, 3), (0, 1, 2), (0, 2, -8)])
  else if x = 3 then some ([(1 / 2, [0, 0, 0, 1])], 1, [(0, 3, 6)])
  else if 8 ≤ x ∧ x < 27 then some (hatPcs (hnode (x - 8)), 1, hatSpecZ (hnode (x - 8)))
  else if x = 27 then some ([(1, kq)], 696150000000000, monoPsiSpecZ 0 1 kqInts)
  else none
private noncomputable def momJFChkB (x w : ℕ) : Bool :=
  match fastSpec x with
  | some (ps, _, _) => decide (momJ ps (wJ w) = fzToQ (momJZF x w))
  | none => true
private theorem momJF_chk : ∀ x < 27, ∀ w < 3, momJFChkB x w = true := by decide +kernel
private theorem momJ_eq_momJZF {x : ℕ} {ps : List (ℚ × List ℚ)} {scD : ℕ} {sp : List (ℕ × ℕ × ℤ)}
    (h : fastSpec x = some (ps, scD, sp)) {w : ℕ} (hw : w < 3) :
    momJ ps (wJ w) = fzToQ (momJZF x w) := by
  by_cases h27 : x < 27
  · have hc := momJF_chk x h27 w hw
    unfold momJFChkB at hc
    rw [h] at hc
    exact of_decide_eq_true hc
  · have hx27 : x = 27 := by unfold fastSpec at h; split_ifs at h <;> omega
    subst hx27
    have h1 : (fastSpec 27).map Prod.fst = some [(1, kq)] := rfl
    rw [h] at h1
    injection h1 with hps
    change ps = [(1, kq)] at hps
    rw [hps]
    exact kq_momJ_eq hw
private theorem fastSpec_sound (kq' : List ℚ) (hkq : kq' = kq) {x : ℕ}
    {ps : List (ℚ × List ℚ)} {scD : ℕ} {sp : List (ℕ × ℕ × ℤ)}
    (h : fastSpec x = some (ps, scD, sp)) :
    ldOf kq' x = LD.J ps ∧ HasSpec ps (toSpec (1 / (scD : ℚ)) sp) ∧ (∀ z ∈ ps, (0 : ℚ) ≤ z.1) := by
  subst hkq
  unfold fastSpec at h
  split_ifs at h with h0 h1 h2 h3 h8 h27
  · cases h; refine ⟨by unfold ldOf; simp [h0], hasSpec_j0, ?_⟩
    intro z hz; simp at hz; subst hz; norm_num
  · cases h; refine ⟨by unfold ldOf; simp [h1], hasSpec_j1, ?_⟩
    intro z hz; simp at hz; subst hz; norm_num
  · cases h; refine ⟨by unfold ldOf; simp [h2], hasSpec_j2, ?_⟩
    intro z hz; simp at hz; subst hz; norm_num
  · cases h; refine ⟨by unfold ldOf; simp [h3], hasSpec_j3, ?_⟩
    intro z hz; simp at hz; subst hz; norm_num
  · cases h
    have hne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 := by omega
    refine ⟨?_, hasSpec_hatPcs _, nonneg_hatPcs _⟩
    unfold ldOf
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, h8.2, ite_false, ite_true]
  · cases h; subst h27
    refine ⟨by unfold ldOf; simp, hasSpec_kq, ?_⟩
    intro z hz; simp at hz; subst hz; norm_num
private inductive BD' where
  | a : FracZ → BD'
  | r : FracZ → ℕ → List (ℕ × ℕ × ℤ) → BD'
private def BDRel : BD → BD' → Prop
  | BD.a x, BD'.a y => x = fzToQ y
  | BD.r s ps, BD'.r s' scD sp =>
      s = fzToQ s' ∧ HasSpec ps (toSpec (1 / (scD : ℚ)) sp) ∧ (∀ z ∈ ps, (0 : ℚ) ≤ z.1)
  | _, _ => False
private def g0qZ (gI : Bool) (j : ℕ) : FracZ :=
  cond gI (1, Nat.mul 2 (Nat.add j 1)) (1, 1)
private theorem fzToQ_g0qZ (gI : Bool) (j : ℕ) : fzToQ (g0qZ gI j) = g0q gI j := by
  cases gI <;> simp [g0qZ, g0q, fzToQ]
private def mulnzZ (c : FracZ) (f : Unit → FracZ) : FracZ :=
  if fzIsZero c then fzZero else fzMul c (f ())
private theorem fzToQ_mulnzZ (c x : FracZ) : fzToQ (mulnzZ c (fun _ => x)) = fzToQ c * fzToQ x := by
  unfold mulnzZ
  by_cases h : fzIsZero c = true
  · simp only [h, ↓reduceIte, fzToQ_of_isZero h, fzToQ_zero, zero_mul]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, fzToQ_mul]
private def tensFast (gI : Bool) (j : ℕ) (d1 d2 : BD') : FracZ :=
  match d1, d2 with
  | BD'.a a1, BD'.a a2 => fzMul (fzMul a1 a2) (g0qZ gI j)
  | BD'.a a1, BD'.r s2 scD2 sp2 => mulnzZ (fzMul a1 s2) fun _ => oneGZZ gI j scD2 sp2
  | BD'.r s1 scD1 sp1, BD'.a a2 => mulnzZ (fzMul a2 s1) fun _ => oneGZZ gI j scD1 sp1
  | BD'.r s1 scD1 sp1, BD'.r s2 scD2 sp2 => mulnzZ (fzMul s1 s2) fun _ => twoGZZ gI j scD1 sp1 scD2 sp2
private theorem tens_eq_tensFast {d1 d2 : BD} {d1' d2' : BD'} (h1 : BDRel d1 d1') (h2 : BDRel d2 d2')
    (gI : Bool) (j : ℕ) : tens gI j d1 d2 = fzToQ (tensFast gI j d1' d2') := by
  cases d1 <;> cases d1' <;> cases d2 <;> cases d2' <;> simp only [BDRel] at h1 h2
  · subst h1; subst h2
    dsimp only [tens, tensFast]
    rw [fzToQ_mul, fzToQ_mul, fzToQ_g0qZ]
  · rcases h2 with ⟨rfl, hs2, _⟩; subst h1
    dsimp only [tens, tensFast]
    rw [fzToQ_mulnzZ, fzToQ_mul, oneG_eq_oneGZZ hs2]
  · rcases h1 with ⟨rfl, hs1, _⟩; subst h2
    dsimp only [tens, tensFast]
    rw [fzToQ_mulnzZ, fzToQ_mul, oneG_eq_oneGZZ hs1]
  · rcases h1 with ⟨rfl, hs1, hp1⟩; rcases h2 with ⟨rfl, hs2, _⟩
    dsimp only [tens, tensFast]
    rw [fzToQ_mulnzZ, fzToQ_mul, twoG_eq_twoGZZ hs1 hs2 hp1]
private def bdataFastE (w : ℕ) : BD' := BD'.a (w0Z w)
private def bdataFastJ (x scD : ℕ) (sp : List (ℕ × ℕ × ℤ)) (k w : ℕ) : BD' :=
  match k with
  | 0 => BD'.a (momJZF x w)
  | _ + 1 => BD'.r (w0Z w) scD sp
private def bdataFastA (d kIdx k w : ℕ) : BD' :=
  match k with
  | 0 => BD'.a ((psiEntry kIdx d w).getD 0 0, 23040)
  | k' + 1 => BD'.r (1, 1) 23040 (monoPsiSpecZ k' 1 (psiEntry kIdx (d - (k' + 1)) w))
private theorem bdRel_J {x scD : ℕ} {ps : List (ℚ × List ℚ)} {sp : List (ℕ × ℕ × ℤ)}
    (hf : fastSpec x = some (ps, scD, sp)) (hs : HasSpec ps (toSpec (1 / (scD : ℚ)) sp))
    (hp : ∀ z ∈ ps, (0 : ℚ) ≤ z.1) (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDRel (bdata (LD.J ps) k w) (bdataFastJ x scD sp k w) := by
  cases k with
  | zero => exact momJ_eq_momJZF hf hw
  | succ _ => exact ⟨(fzToQ_w0Z hw).symm, hs, hp⟩
private theorem bdRel_A {d kIdx : ℕ} (hd : d < 4) (hk : kIdx < 3) (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDRel (bdata (LD.A d (kappaOfIdx kIdx)) k w) (bdataFastA d kIdx k w) := by
  cases k with
  | zero =>
    dsimp only [bdata, bdataFastA, BDRel]
    rw [psiEntry_eq kIdx hk d hd w hw, peval_zero_toRatList]
    simp [fzToQ]
  | succ k' =>
    dsimp only [bdata, bdataFastA, BDRel]
    rw [psiEntry_eq kIdx hk (d - (k' + 1)) (by omega) w hw]
    refine ⟨by simp [fzToQ], ?_, ?_⟩
    · simpa only [Nat.cast_one] using hasSpec_monoPsi k' 1 23040 (psiEntry kIdx (d - (k' + 1)) w)
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; norm_num
private def term7FastD (j : ℕ) (d10 d11 d12 d20 d21 d22 : BD') : FracZ :=
  let t1 := fzAdd (tensFast false j d11 d20) (tensFast false j d10 d21)
  let t2 := fzSub t1 (fzMul (1, 2) (tensFast false j d10 d20))
  let t3 := fzAdd t2 (tensFast false j d12 d22)
  let t4 := fzAdd t3 (tensFast true j d10 d20)
  let t5 := fzSub t4 (tensFast true j d12 d20)
  fzSub t5 (tensFast true j d10 d22)
private def term7Fast (f1 f2 : ℕ → ℕ → BD') (j k1 k2 : ℕ) : FracZ :=
  term7FastD j (f1 k1 0) (f1 k1 1) (f1 k1 2) (f2 k2 0) (f2 k2 1) (f2 k2 2)
private theorem term7_eq_term7Fast {L1 L2 : LD} {f1 f2 : ℕ → ℕ → BD'}
    (h1 : ∀ k w, w < 3 → BDRel (bdata L1 k w) (f1 k w))
    (h2 : ∀ k w, w < 3 → BDRel (bdata L2 k w) (f2 k w))
    (j k1 k2 : ℕ) : term7 L1 L2 j k1 k2 = fzToQ (term7Fast f1 f2 j k1 k2) := by
  have w0' : (0 : ℕ) < 3 := by decide
  have w1' : (1 : ℕ) < 3 := by decide
  have w2' : (2 : ℕ) < 3 := by decide
  unfold term7 term7Fast term7FastD
  dsimp only
  simp only [fzToQ_sub, fzToQ_add, fzToQ_mul]
  rw [tens_eq_tensFast (h1 k1 1 w1') (h2 k2 0 w0'),
    tens_eq_tensFast (h1 k1 0 w0') (h2 k2 1 w1'),
    tens_eq_tensFast (h1 k1 0 w0') (h2 k2 0 w0'),
    tens_eq_tensFast (h1 k1 2 w2') (h2 k2 2 w2'),
    tens_eq_tensFast (h1 k1 0 w0') (h2 k2 0 w0'),
    tens_eq_tensFast (h1 k1 2 w2') (h2 k2 0 w0'),
    tens_eq_tensFast (h1 k1 0 w0') (h2 k2 2 w2')]
  have hhalf : fzToQ (1, 2) = (1 / 2 : ℚ) := by simp [fzToQ]
  rw [hhalf]
private def bdataFastOf (x : ℕ) : Option (ℕ × (ℕ → ℕ → BD')) :=
  match fastSpec x with
  | some (_, scD, sp) => some (1, bdataFastJ x scD sp)
  | none =>
    match aLetterInfo x with
    | some (d, kIdx) => some (d, bdataFastA d kIdx)
    | none => none
private theorem bdataFastOf_sound {x deg : ℕ} {f : ℕ → ℕ → BD'}
    (h : bdataFastOf x = some (deg, f)) :
    (ldOf kq x).deg = deg ∧ ∀ k w, w < 3 → BDRel (bdata (ldOf kq x) k w) (f k w) := by
  unfold bdataFastOf at h
  cases hf : fastSpec x with
  | some p =>
    rw [hf] at h
    rcases p with ⟨ps, scD, sp⟩
    injection h with hp; cases hp
    rcases fastSpec_sound kq rfl hf with ⟨hld, hs, hp⟩
    rw [hld]
    exact ⟨rfl, fun k _ hw => bdRel_J hf hs hp k hw⟩
  | none =>
    rw [hf] at h
    cases ha : aLetterInfo x with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha] at h
      rcases p with ⟨d, kIdx⟩
      injection h with hp; cases hp
      rcases ldOf_aLetter kq ha with ⟨hld, hd, hk⟩
      rw [hld]
      exact ⟨rfl, fun k _ hw => bdRel_A hd hk k hw⟩
private def detQFastZ (deg1 deg2 : ℕ) (f1 f2 : ℕ → ℕ → BD') (j : ℕ) : FracZ :=
  fzMul (1, Nat.mul (factF45 deg1) (factF45 deg2))
    (fzSumN (Nat.add deg1 1) fun k1 =>
      fzSumN (Nat.add deg2 1) fun k2 =>
        let sc : FracZ := (Int.mul (signZ (Nat.add k1 k2))
          (Int.ofNat (Nat.mul (Nat.choose deg1 k1) (Nat.choose deg2 k2))), 1)
        fzMul sc (term7Fast f1 f2 j k1 k2))
private theorem sumN_congr {N : ℕ} {f g : ℕ → ℚ} (h : ∀ k, f k = g k) : sumN N f = sumN N g := by
  induction N with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· + ·) ih (h n)
private theorem detQ_eq_detQFastZ {L1 L2 : LD} {deg1 deg2 : ℕ} {f1 f2 : ℕ → ℕ → BD'}
    (hd1 : L1.deg = deg1) (hd2 : L2.deg = deg2)
    (h1 : ∀ k w, w < 3 → BDRel (bdata L1 k w) (f1 k w))
    (h2 : ∀ k w, w < 3 → BDRel (bdata L2 k w) (f2 k w)) (j : ℕ) :
    detQ L1 L2 j = fzToQ (detQFastZ deg1 deg2 f1 f2 j) := by
  unfold detQ detQFastZ
  rw [hd1, hd2, fzToQ_mul, fzToQ_sumN]
  have hpref : (1 : ℚ) / ((Nat.factorial deg1 * Nat.factorial deg2 : ℕ) : ℚ) =
      fzToQ (1, Nat.mul (factF45 deg1) (factF45 deg2)) := by
    unfold fzToQ; change _ = (1 : ℚ) / ((factF45 deg1 * factF45 deg2 : ℕ) : ℚ)
    simp only [factF45_eq]
  rw [hpref]; congr 1
  refine sumN_congr fun k1 => ?_
  rw [fzToQ_sumN]
  refine sumN_congr fun k2 => ?_
  rw [fzToQ_mul, ← term7_eq_term7Fast h1 h2 j k1 k2]
  congr 1
  unfold fzToQ
  change (-1 : ℚ) ^ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℚ) =
    ((signZ (k1 + k2) * ((Nat.choose deg1 k1 * Nat.choose deg2 k2 : ℕ) : ℤ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
  rw [Int.cast_mul, signZ_cast]; push_cast; ring
private def detWFastZ (w : List ℕ) (j : ℕ) : Option FracZ :=
  match w with
  | [] => some (detQFastZ 0 0 (fun _ => bdataFastE) (fun _ => bdataFastE) j)
  | [a] =>
    match bdataFastOf a with
    | some (deg1, f1) => some (detQFastZ deg1 0 f1 (fun _ => bdataFastE) j)
    | none => none
  | [a, b] =>
    match bdataFastOf a, bdataFastOf b with
    | some (deg1, f1), some (deg2, f2) => some (detQFastZ deg1 deg2 f1 f2 j)
    | _, _ => none
  | _ => none
private theorem bdRel_E (k : ℕ) {w : ℕ} (hw : w < 3) :
    BDRel (bdata LD.E k w) (bdataFastE w) :=
  (fzToQ_w0Z hw).symm
private theorem detW_eq_of_detWFastZ {w : List ℕ} {j : ℕ} {f : FracZ}
    (h : detWFastZ w j = some f) : detW kq w j = fzToQ f := by
  match w with
  | [] =>
    injection h with hf; subst hf
    exact detQ_eq_detQFastZ (L1 := LD.E) (L2 := LD.E) rfl rfl bdRel_E bdRel_E j
  | [a] =>
    dsimp only [detWFastZ] at h
    cases hfa : bdataFastOf a with
    | none => rw [hfa] at h; cases h
    | some p =>
      rw [hfa] at h; rcases p with ⟨deg1, f1⟩; injection h with hf; subst hf
      rcases bdataFastOf_sound hfa with ⟨hd1, hr1⟩
      exact detQ_eq_detQFastZ (L2 := LD.E) hd1 rfl hr1 bdRel_E j
  | [a, b] =>
    dsimp only [detWFastZ] at h
    cases hfa : bdataFastOf a with
    | none => rw [hfa] at h; cases h
    | some pa =>
      rw [hfa] at h
      cases hfb : bdataFastOf b with
      | none => rw [hfb] at h; cases h
      | some pb =>
        rw [hfb] at h; rcases pa with ⟨deg1, f1⟩; rcases pb with ⟨deg2, f2⟩
        injection h with hf; subst hf
        rcases bdataFastOf_sound hfa with ⟨hd1, hr1⟩
        rcases bdataFastOf_sound hfb with ⟨hd2, hr2⟩
        exact detQ_eq_detQFastZ hd1 hd2 hr1 hr2 j
  | _ :: _ :: _ :: _ => cases h
theorem chkAll0 : walkTab (fun w => detWFastZ w 1) rawW (lTab.getD 0 []) = true := by decide +kernel
theorem chkAll1 : walkTab (fun w => detWFastZ w 2) rawW (lTab.getD 1 []) = true := by decide +kernel
theorem chkAll2 : walkTab (fun w => detWFastZ w 3) rawW (lTab.getD 2 []) = true := by decide +kernel
theorem chkAll3 : walkTab (fun w => detWFastZ w 4) rawW (lTab.getD 3 []) = true := by decide +kernel
theorem chkAll4 : walkTab (fun w => detWFastZ w 5) rawW (lTab.getD 4 []) = true := by decide +kernel
theorem chkAll5 : walkTab (fun w => detWFastZ w 6) rawW (lTab.getD 5 []) = true := by decide +kernel
private theorem chkWalk_at {t i : ℕ} (hi : i < 227)
    (hw : walkTab (fun w => detWFastZ w (t + 1)) rawW (lTab.getD t []) = true) :
    detW kq (rawW.getD i []) (t + 1) = lQ t i := by
  have hi' : i < rawW.length := by rw [rawW_len227]; exact hi
  obtain ⟨f, hf, htab⟩ := walkTab_sound (fun w => detWFastZ w (t + 1)) rawW (lTab.getD t []) i hi' hw
  rw [detW_eq_of_detWFastZ hf, fzEqTab_eq_lQ htab]
theorem chkAll_at {t : ℕ} (ht : t < 6) {i : ℕ} (hi : i < 227) :
    detW kq (rawW.getD i []) (t + 1) = lQ t i := by
  match t, ht with
  | 0, _ => exact chkWalk_at hi chkAll0
  | 1, _ => exact chkWalk_at hi chkAll1
  | 2, _ => exact chkWalk_at hi chkAll2
  | 3, _ => exact chkWalk_at hi chkAll3
  | 4, _ => exact chkWalk_at hi chkAll4
  | 5, _ => exact chkWalk_at hi chkAll5
  | _ + 6, h => exact absurd h (by omega)
end FastJ
theorem check0 : ∀ i < 45, detW kq (rawW.getD i []) 1 = lQ 0 i :=
  fun _ hi => FastJ.chkAll_at (t := 0) (by decide) (by omega)
theorem check1 : ∀ i < 45, detW kq (rawW.getD i []) 2 = lQ 1 i :=
  fun _ hi => FastJ.chkAll_at (t := 1) (by decide) (by omega)
theorem check2 : ∀ i < 45, detW kq (rawW.getD i []) 3 = lQ 2 i :=
  fun _ hi => FastJ.chkAll_at (t := 2) (by decide) (by omega)
theorem check3 : ∀ i < 45, detW kq (rawW.getD i []) 4 = lQ 3 i :=
  fun _ hi => FastJ.chkAll_at (t := 3) (by decide) (by omega)
theorem check4 : ∀ i < 45, detW kq (rawW.getD i []) 5 = lQ 4 i :=
  fun _ hi => FastJ.chkAll_at (t := 4) (by decide) (by omega)
theorem check5 : ∀ i < 45, detW kq (rawW.getD i []) 6 = lQ 5 i :=
  fun _ hi => FastJ.chkAll_at (t := 5) (by decide) (by omega)
theorem check0_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 1 = lQ 0 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 0) (by decide) (by omega)
theorem check1_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 2 = lQ 1 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 1) (by decide) (by omega)
theorem check2_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 3 = lQ 2 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 2) (by decide) (by omega)
theorem check3_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 4 = lQ 3 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 3) (by decide) (by omega)
theorem check4_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 5 = lQ 4 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 4) (by decide) (by omega)
theorem check5_w2 : ∀ d < 36, detW kq (rawW.getD (191 + d) []) 6 = lQ 5 (191 + d) :=
  fun _ _ => FastJ.chkAll_at (t := 5) (by decide) (by omega)
theorem detA_check {t : ℕ} (ht : t < 6) {i : ℕ} (hi : i < 45 ∨ (191 ≤ i ∧ i < 227)) :
    detW kq (rawW.getD i []) (t + 1) = lQ t i :=
  FastJ.chkAll_at ht (by omega)
theorem checkJ0 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 1 = lQ 0 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 0) (by decide) (by omega)
theorem checkJ1 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 2 = lQ 1 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 1) (by decide) (by omega)
theorem checkJ2 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 3 = lQ 2 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 2) (by decide) (by omega)
theorem checkJ3 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 4 = lQ 3 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 3) (by decide) (by omega)
theorem checkJ4 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 5 = lQ 4 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 4) (by decide) (by omega)
theorem checkJ5 : ∀ i < 191, 45 ≤ i → detW kq (rawW.getD i []) 6 = lQ 5 i :=
  fun _ _ _ => FastJ.chkAll_at (t := 5) (by decide) (by omega)
theorem det_check {t : ℕ} (ht : t < 6) {i : ℕ} (hi : i < 191) :
    detW kq (rawW.getD i []) (t + 1) = lQ t i :=
  FastJ.chkAll_at ht (by omega)
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
