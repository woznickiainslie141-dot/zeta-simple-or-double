/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/
import Raw979.DetA
import Identity979.Second

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


/- Code w = 4 e + p gives the p-th power of the sum on the complement
   times its e-th power sum. The latter factor is absent when e = 0.
   We use w = 0,1,2,3,8,9,12 for 1,y,y²,y³,V,yV,U. -/
def wS {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i ∈ Sᶜ, x i) ^ (w%4) * (if w/4 = 0 then 1 else ∑ i ∈ Sᶜ, x i ^ (w/4))

def w0 (w : ℕ) : ℚ := (0:ℚ) ^ (w%4) * (if w/4 = 0 then 1 else 0)
def wJ (w : ℕ) := pmono (w%4 + w/4) 1

theorem wS_univ {n : ℕ} (w : ℕ) (hw : w < 16) (x : Fin n → ℝ) :
    wS Finset.univ w x = ((w0 w : ℚ) : ℝ) := by
  by_cases h : w/4 = 0 <;> simp [wS, w0, h]

theorem wJ_eq (w : ℕ) (hw : w < 16) (t : ℝ) :
    wS (∅ : Finset (Fin 1)) w (fun _ => t) = pe (wJ w) t := by
  by_cases h : w/4 = 0 <;> simp [wS, wJ, pe_pmono, Fin.sum_univ_one, h, pow_add]

theorem wS_measurable {n : ℕ} (S : Finset (Fin n)) (w : ℕ) : Measurable (wS S w) := by
  unfold wS
  split_ifs <;> fun_prop
theorem wS_abs_le {n : ℕ} (S : Finset (Fin n)) (w : ℕ) {x : Fin n → ℝ} (hx : x ∈ Ici (0 : Fin n → ℝ))
    (hs : ∑ i, x i ≤ 1) : |wS S w x| ≤ 4 := by
  have h0 : ∀ i, 0 ≤ x i := (mem_Ici_iff x).mp hx
  have hX0 : 0 ≤ ∑ i ∈ Sᶜ, x i := Finset.sum_nonneg fun i _ => h0 i
  have hX1 : ∑ i ∈ Sᶜ, x i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i).trans hs

  have hne : 0 ≤ (∑ i ∈ Sᶜ, x i)^(w%4) := pow_nonneg hX0 _
  have hle : (∑ i ∈ Sᶜ, x i)^(w%4) ≤ 1 := pow_le_one₀ hX0 hX1
  unfold wS
  split_ifs with he
  · rw [mul_one, abs_of_nonneg hne]
    linarith
  · have hQ0 : 0 ≤ ∑ i ∈ Sᶜ, x i ^ (w/4) := Finset.sum_nonneg fun i _ => pow_nonneg (h0 i) _
    have hQ1 : ∑ i ∈ Sᶜ, x i ^ (w/4) ≤ ∑ i ∈ Sᶜ, x i := by
      apply Finset.sum_le_sum
      intro i _
      have hx1 := (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans hs
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [hb, pow_succ]
      exact mul_le_of_le_one_left (h0 i) (pow_le_one₀ (h0 i) hx1)
    rw [abs_of_nonneg (mul_nonneg hne hQ0)]
    exact (mul_le_of_le_one_left hQ0 hle).trans (by linarith)

def simpPsi (κ : List ℚ) (m w : ℕ) : List ℚ :=
  Nat.casesOn (motive := fun _ => List ℚ) m (pscale (w0 w) κ) fun d =>
    if w/4 = 0 then pscale (1 / ((d.factorial : ℕ) : ℚ)) (simpI κ (d + w%4))
    else pscale ((((d:ℚ) + 1) * ((w/4).factorial : ℚ)) / (((w/4) + d).factorial : ℚ))
      (simpI κ ((w/4 + d) + w%4))

def Psi (κ : List ℚ) (m w : ℕ) (s : ℝ) : ℝ :=
  ∫ z in Ici (0 : Fin m → ℝ), kfun κ s (∑ i, z i) * wS (∅ : Finset (Fin m)) w z

theorem dir_slot (κ : List ℚ) (d e p : ℕ) (i : Fin (d+1)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d+1) → ℝ), kfun κ s (∑ j, z j) * (∑ j, z j) ^ p * z i ^ e =
      (e.factorial : ℝ) / ((e+d).factorial : ℝ) *
        ∫ r in Ici 0, r ^ (e+d+p) * kfun κ s r := by
  have h := Raw.dirichlet_sum d (Pi.single i e) (kphi κ s p) (kphi_meas κ s p) (kphi_bdd κ hs p)
    ⟨1 / 2, kphi_supp κ hs p⟩
  have hp : ∀ z : Fin (d+1) → ℝ, ∏ j, z j ^ (Pi.single i e : Fin (d+1) → ℕ) j = z i ^ e := by
    intro z
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
    simp
  have hf : ∏ j, (((Pi.single i e : Fin (d+1) → ℕ) j).factorial : ℝ) = e.factorial := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
    simp
  have hse : ∑ j, (Pi.single i e : Fin (d+1) → ℕ) j = e := by
    rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]
    simp
  simp only [hp, hf, hse] at h
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun z => z i ^ e * kphi κ s p (∑ j, z j)) (fun z hz => by
    simp only [kphi, if_pos (sum_Ici_nonneg hz)]; ring), h,
    setIntegral_congr_fun measurableSet_Ici (f := fun y => y ^ (e+d) * kphi κ s p y)
      (g := fun r => r ^ (e+d+p) * kfun κ s r) (fun y hy => by
        simp only [kphi, if_pos (show (0:ℝ) ≤ y from hy), pow_add]; ring)]

theorem dir_block (κ : List ℚ) (d e p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in Ici (0 : Fin (d+1) → ℝ), kfun κ s (∑ j, z j) * ((∑ j, z j) ^ p * ∑ i, z i ^ e) =
      (((d:ℝ)+1) * e.factorial) / ((e+d).factorial : ℝ) *
        ∫ r in Ici 0, r ^ (e+d+p) * kfun κ s r := by
  have hi : ∀ i : Fin (d+1), IntegrableOn (fun z : Fin (d+1) → ℝ =>
      kfun κ s (∑ j, z j) * (∑ j, z j)^p * z i^e) (Ici 0) := by
    intro i
    simp only [mul_assoc]
    apply intOn_kfun_mul κ hs (by fun_prop) (B := 1)
    intro z hz h
    have h0 := (mem_Ici_iff z).mp hz
    have hz0 := sum_Ici_nonneg hz
    have hei := (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans h
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz0 p) (pow_nonneg (h0 i) e))]
    exact (mul_le_of_le_one_right (pow_nonneg hz0 p) (pow_le_one₀ (h0 i) (by linarith))).trans
      (pow_le_one₀ hz0 (by linarith))
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [dir_slot κ d e p _ hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem Psi_eq (κ : List ℚ) (hκ : κ.length ≤ 2) (m w : ℕ) (hw : w < 16) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Psi κ m w s = pe (simpPsi κ m w) s := by
  cases m with
  | zero =>
    rw [Psi, setIntegral_Ici_fin0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, kfun, if_pos hs1]
    rw [show (∅ : Finset (Fin 0)) = Finset.univ from Subsingleton.elim _ _, wS_univ w hw]
    show _ = pe (pscale (w0 w) κ) s
    rw [pe_pscale]; ring
  | succ d =>

    rw [Psi]
    by_cases h : w/4 = 0
    · simp only [wS, Finset.compl_empty, if_pos h, mul_one]
      rw [dir_pow κ d (w%4) hs0, simpI_eq κ hκ _ hs0 hs1]
      simp only [simpPsi, Nat.casesOn, if_pos h, pe_pscale]
      push_cast
      ring
    · simp only [wS, Finset.compl_empty, if_neg h]
      rw [dir_block κ d (w/4) (w%4) hs0, simpI_eq κ hκ _ hs0 hs1]
      simp only [simpPsi, Nat.casesOn, if_neg h, pe_pscale]
      push_cast
      ring
theorem Psi_zero_of_gt (κ : List ℚ) (m w : ℕ) {s : ℝ} (hs : 1 / 2 < s) : Psi κ m w s = 0 := by
  rw [Psi]
  refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun z hz => ?_))
  show kfun κ s (∑ i, z i) * wS ∅ w z = 0
  rw [kfun_zero_of_gt κ (by linarith [sum_Ici_nonneg hz]), zero_mul]

end Mixed979.Calc
end
