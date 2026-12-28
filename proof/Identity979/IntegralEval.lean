import Identity979.Weights
import Raw979.DetG
import Identity979.SecondContinuous
import Identity979.Words
import Identity979.PsiRows
/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

def bdata (L : LD) (k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L (BD.a (w0 w))
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a (momJ ps (wJ w))) (fun _ => BD.r (w0 w) ps))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a (peval (simpPsi κ n w) 0))
      (fun k' => BD.r 1 [(1 / 2, pmul (pmono k' (1 / ((Nat.factorial k' : ℕ) : ℚ))) (simpPsi κ (n - (k' + 1)) w))]))
    (fun _ _ => BD.a 0)
def Lam {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * φ (∑ i ∈ S, x i)
def BlockOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 16 → ∀ φ, Adm φ → Lam F S w φ = bval (bdata L S.card w) φ) ∧
    (∀ k w s ρ, bdata L k w = BD.r s ρ → PcsOK ρ) ∧
    (∀ k w s ρ1 ρ2, bdata L k w = BD.r2 s ρ1 ρ2 → PcsOK ρ1 ∧ PcsOK ρ2)
theorem blockOK_E : BlockOK LD.E (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => by simp [bdata] at h, fun k w s r1 r2 h => by simp [bdata] at h⟩
  have hS : S = Finset.univ := Subsingleton.elim _ _
  subst hS
  rw [Lam, setIntegral_Ici_fin0, wS_univ w hw]
  simp [bdata, bval]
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
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ (w/4))]
theorem lam_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m w : ℕ) (hw : w < 16) (φ : ℝ → ℝ) (hφ : Adm φ) :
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
      rw [sum_Tk_compl, sum_Tk_compl k m (fun i => Fin.append y z i ^ (w/4)), Finset.compl_empty]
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
structure LetterOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  deg : L.deg = n
  block : BlockOK L F
  meas : Measurable F
  bdd : ∃ C, ∀ x, |F x| ≤ C
  supp : ∀ x, F x ≠ 0 → (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
theorem LetterOK.bd {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) (k w : ℕ) :
    ∀ s ρ, bdata L k w = BD.r s ρ → PcsOK ρ := fun s ρ hd => h.block.2.1 k w s ρ hd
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
theorem letterOK_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) :
    LetterOK (LD.J ps) (fun u : Fin 1 → ℝ => σ (u 0)) := by
  obtain ⟨_, hh1, hfr, hsupp⟩ := hreg
  refine ⟨rfl, blockOK_J ps hps hps1 σ hσ, hfr.meas, hfr.bdd, fun u hu => ?_⟩
  obtain ⟨h0, h1⟩ := hsupp (u 0) hu
  refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact h0, ?_⟩
  simp only [Fin.sum_univ_one]; linarith
def bdataM (L : LD) (c k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L
    (BD.a 0)
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a 0) (fun _ => BD.r (w0 w) (mulTcPcs c ps)))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' =>
        let coef : ℚ := (((k' + 1) * Nat.factorial c : ℕ) : ℚ) / ((Nat.factorial (c + k') : ℕ) : ℚ)
        BD.r 1 [(1 / 2, pmul (pmono (c + k') coef) (simpPsi κ (n - (k' + 1)) w))]))
    (fun _ _ => BD.a 0)
def LamM {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (c w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * (∑ i ∈ S, x i ^ c) * φ (∑ i ∈ S, x i)
def BlockOKM (L : LD) (c : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 16 → ∀ φ, Adm φ → LamM F S c w φ = bval (bdataM L c S.card w) φ) ∧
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
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ (w/4))]
theorem lamM_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m c w : ℕ) (hw : w < 16) (φ : ℝ → ℝ) (hφ : Adm φ) :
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
        rw [sum_Tk_compl, sum_Tk_compl (k' + 1) m (fun i => Fin.append y z i ^ (w/4)), Finset.compl_empty]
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

end Mixed979.Calc
end

/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem Dd₂_perm (P : Polynomial ℝ) (c : ℕ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    Dd₂ P c θ r (fun i => u (π i)) = Dd₂ P c θ r u := by
  unfold Dd₂
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j; simp only [Finset.mem_compl, Finset.mem_map_equiv]
  simp only [hc, Finset.card_map, Finset.sum_map]
  rfl
theorem intOn_mul_Dd₂ {P : Polynomial ℝ} {c : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * Dd₂ P c θ r u) (Ici 0) := by
  have hD := Dd₂_continuousOn (c := c) hP0 hθ r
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
theorem Delta₂_conc {P : Polynomial ℝ} {c : ℕ} {θ : ℝ} {K : Kern} {n : ℕ} (hK : Conc K n) :
    Delta₂ P c θ 1 K = (n.factorial : ℝ)⁻¹ * ∫ u in Ici (0 : Fin n → ℝ), K.f n u * Dd₂ P c θ n u := by
  unfold Delta₂
  rw [tsum_eq_single n]
  · simp [Kern.dilate_one]
  · intro r hr
    simp [Kern.dilate_one, hK r hr]
theorem delta₂_single_mul {P : Polynomial ℝ} {c : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    Delta₂ P c θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ *
        ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd₂ P c θ (n1 + n2) u := by
  rw [Delta₂_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd₂ P c θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * Dd₂ P c θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      simp only [h1, ↓reduceIte]
      rw [← setIntegral_Ici_perm (fun u => gF F1 F2 u * Dd₂ P c θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, h2, ↓reduceDIte, permS_left, permS_right, Dd₂_perm]
    · simp [h1]
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          Dd₂ P c θ (n1 + n2) u) (Ici 0) := by
    intro S
    by_cases h1 : S.card = n1
    · by_cases h2 : Sᶜ.card = n2
      · simp only [h1, h2, ↓reduceDIte]
        refine intOn_mul_Dd₂ (c := c) hP0 hθ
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
    (w1 w2 : ℕ) (hw1 : w1 < 16) (hw2 : w2 < 16) :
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
    (w1 w2 : ℕ) (hw1 : w1 < 16) (hw2 : w2 < 16) :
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
    (w1 w2 : ℕ) (hw1 : w1 < 16) (hw2 : w2 < 16) :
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

end Mixed979.Calc
end

/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


/- Each triple denotes a shifted taper and two complement weights. -/
abbrev Grid := ℕ → Fin 16 → Fin 16 → ℚ
abbrev Cells := List (ℚ × ℕ × Fin 16 × Fin 16)

def mainCells (m : ℕ) : Cells := [
  (1,m,2,0), (2,m,1,1), (1,m,0,2),
  (-2/3,m,3,0), (-2,m,2,1), (-2,m,1,2), (-2/3,m,0,3),
  (2,m,9,0), (2,m,8,1), (2,m,1,8), (2,m,0,9),
  (-1,m,12,0), (-1,m,0,12), (-1/3,m,0,0),
  (1,m+1,2,0), (2,m+1,1,1), (1,m+1,0,2), (-1,m+1,0,0)]

def extraCells (j c : ℕ) : Cells :=
  let a : ℚ := c
  [(1,c+j+1,2,0), (2,c+j+1,1,1), (1,c+j+1,0,2), (-1,c+j+1,0,0),
    (a-1,c+1+j+1,0,0), (-(a-1)*(a+1)/3,c+2+j+1,0,0)]

def sq (T : Grid) (l : Cells) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => z.1 * T z.2.1 z.2.2.1 z.2.2.2 + ih) l

abbrev GridR := ℕ → Fin 16 → Fin 16 → ℝ
def sr (T : GridR) (l : Cells) : ℝ :=
  List.rec (motive := fun _ => ℝ) 0 (fun z _ ih => (z.1:ℝ) * T z.2.1 z.2.2.1 z.2.2.2 + ih) l

def entryQ (D1 D2 : ℕ → BD) : Grid := fun m a b => tensE m (D1 a.val) (D2 b.val)

def termGM (L1 L2 : LD) (j c k1 k2 : ℕ) : ℚ :=
  let a := bdata L1 k1
  let b := bdata L2 k2
  let t := entryQ a b
  (j.factorial : ℚ) *
  (if c = 0 then sq t (mainCells j) else
    sq (entryQ (bdataM L1 c k1) b) (mainCells j) +
    sq (entryQ a (bdataM L2 c k2)) (mainCells j) +
    (c.factorial : ℚ) * sq t (extraCells j c))

def detGM (L1 L2 : LD) (j c : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) * termGM L1 L2 j c k1 k2

def entryR {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (m : ℕ) (a b : Fin 16) : ℝ :=
  tmE m S1 S2 x y a.val b.val

def TGM (j c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  let t := entryR S1 S2 x y
  let w := (∑ i ∈ S1, x i ^ c) + ∑ i ∈ S2, y i ^ c
  (j.factorial : ℝ) *
  (if c = 0 then sr t (mainCells j) else
    w * sr t (mainCells j) + (c.factorial : ℝ) * sr t (extraCells j c))

theorem main_eval (j : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) :
    sr (entryR S1 S2 x y) (mainCells j) =
      let s := (∑ i ∈ S1, x i) + ∑ i ∈ S2, y i
      let a := (∑ i ∈ S1ᶜ, x i) + ∑ i ∈ S2ᶜ, y i
      let V := (∑ i ∈ S1ᶜ, x i ^ 2) + ∑ i ∈ S2ᶜ, y i ^ 2
      let U := (∑ i ∈ S1ᶜ, x i ^ 3) + ∑ i ∈ S2ᶜ, y i ^ 3
      efun j s * (a^2 - 2*a^3/3 + 2*a*V - U - 1/3) + (a^2 - 1) * efun (j+1) s := by
  norm_num [mainCells, sr, entryR, tmE, wS]
  <;> ring
theorem extra_eval (j c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) :
    sr (entryR S1 S2 x y) (extraCells j c) =
      let s := (∑ i ∈ S1, x i) + ∑ i ∈ S2, y i
      let a := (∑ i ∈ S1ᶜ, x i) + ∑ i ∈ S2ᶜ, y i
      (a^2 - 1) * efun (c+j+1) s + ((c:ℝ)-1) * efun (c+1+j+1) s -
        ((c:ℝ)-1)*((c:ℝ)+1)/3 * efun (c+2+j+1) s := by
  norm_num [extraCells, sr, entryR, tmE, wS]
  <;> ring

theorem taper_eq (j c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    taperMoment (Polynomial.X ^ j) (1 / 2) c s =
      (2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 1) s := by
  rw [← f1G_pow_eq j c hs]
  simp only [taperMoment, f1G, Polynomial.eval_pow, Polynomial.eval_X]

theorem Dd₂_split (j c : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    Dd₂ (Polynomial.X ^ j) c (1 / 2) (n1 + n2) u =
      (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
        (-1 : ℝ) ^ (S1.card + S2.card) * TGM j c S1 S2 (xu u) (yu u) := by
  unfold Dd₂
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S

  rw [part₂, Ptilde_eq_efun j hs0, taper_eq j 0 hs0, taper_eq j c hs0,
    taper_eq j (c+1) hs0, taper_eq j (c+2) hs0, card_split S, sum_split S u,
    sum_split S (fun i => u i ^ c), sum_split Sᶜ u, sum_split Sᶜ (fun i => u i ^ 2),
    sum_split Sᶜ (fun i => u i ^ 3), split_compl]
  simp only [TGM, main_eval, extra_eval, xu, yu, Nat.factorial_zero, Nat.cast_one, Nat.zero_add]
  by_cases h : c = 0
  · simp only [if_pos h]
    ring
  · simp only [if_neg h, Nat.factorial_succ]
    push_cast
    have h1 : (c : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (c : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    <;> ring


end Mixed979.Calc
end

/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


def Valid {n : ℕ} (g f : (Fin n → ℝ) → ℝ) (z : ℚ) : Prop :=
  IntegrableOn (fun u => g u * f u) (Ici 0) ∧
    (∫ u in Ici (0 : Fin n → ℝ), g u * f u) = (z : ℝ)

section
variable {n : ℕ} {g f f' : (Fin n → ℝ) → ℝ} {z z' : ℚ}

theorem Valid.congr (h : Valid g f z) (he : ∀ u, f u = f' u) : Valid g f' z := by
  rw [← funext he]
  exact h

theorem Valid.add (h : Valid g f z) (h' : Valid g f' z') :
    Valid g (fun u => f u + f' u) (z+z') := by
  simp only [Valid, mul_add]
  exact ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2, Rat.cast_add]⟩

theorem Valid.scale (h : Valid g f z) (a : ℚ) :
    Valid g (fun u => (a:ℝ) * f u) (a*z) := by
  simp only [Valid, mul_left_comm (g _) (a:ℝ)]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2, Rat.cast_mul]⟩

theorem valid_cells (t : (Fin n → ℝ) → GridR) (v : Grid) (w : (Fin n → ℝ) → ℝ)
    (h : ∀ m i j, Valid g (fun u => w u * t u m i j) (v m i j)) (l : Cells) :
    Valid g (fun u => w u * sr (t u) l) (sq v l) := by
  induction l with
  | nil => simp [Valid, sr, sq]
  | cons a l ih =>
    obtain ⟨r,m,i,j⟩ := a
    exact (((h m i j).scale r).add ih).congr (fun u => by
      change (r:ℝ) * (w u * t u m i j) + w u * sr (t u) l =
        w u * ((r:ℝ) * t u m i j + sr (t u) l)
      ring)
end

theorem integral_TGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) (Ici 0) ∧
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u) =
      ((termGM L1 L2 j c S1.card S2.card : ℚ) : ℝ) := by

  let a := bdata L1 S1.card
  let b := bdata L2 S2.card
  let a' := bdataM L1 c S1.card
  let b' := bdataM L2 c S2.card
  let t := fun u : Fin (n1+n2) → ℝ => entryR S1 S2 (xu u) (yu u)
  let g := gF F1 F2
  let w := fun u : Fin (n1+n2) → ℝ => ∑ i ∈ S1, xu (n1 := n1) (n2 := n2) u i ^ c
  let v := fun u : Fin (n1+n2) → ℝ => ∑ i ∈ S2, yu (n1 := n1) (n2 := n2) u i ^ c
  have h0 (l : Cells) :
      Valid g (fun u => 1 * sr (t u) l) (sq (entryQ a b) l) := by
    refine valid_cells t (entryQ a b) (fun _ => 1) ?_ l
    intro m i k
    simp only [one_mul]
    exact ⟨intOn_tmE h1.ok h2.ok m S1 S2 i k, pair_termE h1 h2 m S1 S2 i k i.isLt k.isLt⟩
  have hL (l : Cells) :
      Valid g (fun u => w u * sr (t u) l) (sq (entryQ a' b) l) := by
    refine valid_cells t (entryQ a' b) w ?_ l
    intro m i k
    have hv : Valid g (fun u => tmM1 m c S1 S2 (xu u) (yu u) i k) (entryQ a' b m i k) :=
      ⟨intOn_tmM1 h1.ok h2.ok m c S1 S2 i k, pair_termE_M1 h1 h2 m S1 S2 i k i.isLt k.isLt⟩
    exact hv.congr fun u => by unfold w t entryR tmE tmM1; ring
  have hR (l : Cells) :
      Valid g (fun u => v u * sr (t u) l) (sq (entryQ a b') l) := by
    refine valid_cells t (entryQ a b') v ?_ l
    intro m i k
    have hv : Valid g (fun u => tmM2 m c S1 S2 (xu u) (yu u) i k) (entryQ a b' m i k) :=
      ⟨intOn_tmM2 h1.ok h2.ok m c S1 S2 i k, pair_termE_M2 h1 h2 m S1 S2 i k i.isLt k.isLt⟩
    exact hv.congr fun u => by unfold v t entryR tmE tmM2; ring
  change Valid g (fun u => TGM j c S1 S2 (xu u) (yu u)) (termGM L1 L2 j c S1.card S2.card)
  by_cases hc : c = 0
  · simp only [termGM, if_pos hc]
    apply ((h0 (mainCells j)).scale (j.factorial : ℚ)).congr
    intro u
    simp only [TGM, hc, if_true, one_mul, Rat.cast_natCast, t]
  · simp only [termGM, if_neg hc]
    apply ((((hL (mainCells j)).add (hR (mainCells j))).add
      ((h0 (extraCells j c)).scale (c.factorial : ℚ))).scale (j.factorial : ℚ)).congr
    intro u
    simp only [TGM, if_neg hc, one_mul, Rat.cast_natCast, t, w, v]
    ring

theorem delta₂_eq_detGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (hj : 1 ≤ j) :
    Delta₂ (Polynomial.X ^ j) c (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      (2 : ℝ) ^ j * ((detGM L1 L2 j c : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.ok.bdd
  obtain ⟨C2, hC2⟩ := h2.ok.bdd
  have hP0 : (Polynomial.X ^ j : Polynomial ℝ).eval 0 = 0 := by simp [zero_pow (show j ≠ 0 by omega)]
  rw [delta₂_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.ok.meas h2.ok.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.ok.coord hx i) (fun x hx i => h2.ok.coord hx i)]
  rw [setIntegral_congr_fun measurableSet_Ici
    (g := fun u => (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)))
    (fun u hu => by
      simp only
      rw [Dd₂_split j c hu, ← mul_assoc, mul_comm (gF F1 F2 u), mul_assoc, Finset.mul_sum]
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

end Mixed979.Calc
end

/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem hatTenPf (m : ℕ) {t : ℝ} (ht : 0 < t) : hat 10 m t = pf (hatTen m) t := by
  match m with
  | 0 =>
    have e : hatTen 0 = [(1 / 10, [1, -10])] := rfl
    rw [e]
    simp only [hat, if_pos rfl, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    by_cases h : t ≤ 1 / 10
    · rw [if_pos ⟨ht, by norm_num; linarith⟩, if_pos ⟨ht.le, h⟩]; ring
    · rw [if_neg (fun h' => h (by norm_num at h'; linarith [h'.2])), if_neg (fun h' => h h'.2)]
  | 1 =>
    have e : hatTen 1 = [(1 / 10, [-2, 20]), (2 / 10, [2, -10])] := rfl
    rw [e]
    simp only [hat, one_ne_zero, if_false, pf_cons, pf_nil, add_zero, pc, pe_cons, pe_nil]
    push_cast
    rcases le_or_gt t (1 / 10) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_or_gt t (2 / 10) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, abs_of_pos (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith),
          max_eq_left (by linarith)]
        ring
  | m' + 2 =>
    have e : hatTen (m' + 2) = [((((m' + 2 : ℕ) : ℚ) - 1) / 10, [((m' + 2 : ℕ) : ℚ) - 1, -10]),
        (((m' + 2 : ℕ) : ℚ) / 10, [-2 * ((m' + 2 : ℕ) : ℚ), 20]),
        ((((m' + 2 : ℕ) : ℚ) + 1) / 10, [((m' + 2 : ℕ) : ℚ) + 1, -10])] := rfl
    rw [e, pf3]
    simp only [hat, show m' + 2 ≠ 0 by omega, if_false, pc, pe_cons, pe_nil]
    push_cast
    set M : ℝ := (m' : ℝ) + 2 with hM
    have hM2 : 2 ≤ M := by rw [hM]; linarith [(Nat.cast_nonneg m' : (0:ℝ) ≤ m')]
    rcases le_or_gt t ((M - 1) / 10) with h1 | h1
    · rw [if_pos ⟨ht.le, h1⟩, if_pos ⟨ht.le, by linarith⟩, if_pos ⟨ht.le, by linarith⟩,
        abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_or_gt t (M / 10) with h2 | h2
      · rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨ht.le, h2⟩, if_pos ⟨ht.le, by linarith⟩,
          abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_or_gt t ((M + 1) / 10) with h3 | h3
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_pos ⟨ht.le, h3⟩, abs_of_pos (by linarith), max_eq_right (by linarith)]
          ring
        · rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.2]),
            if_neg (fun h' => by linarith [h'.2]), abs_of_pos (by linarith), max_eq_left (by linarith)]
          ring
theorem hatTen_ok (m : ℕ) (hm : m ≤ 9) : PcsOK (hatTen m) ∧ ∀ x ∈ hatTen m, (x.1 : ℝ) ≤ 1 := by
  match m with
  | 0 => refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatTen] at hx <;> rw [hx] <;> norm_num
  | 1 =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hatTen] at hx <;> rcases hx with hx | hx <;> rw [hx] <;>
      norm_num
  | m' + 2 =>
    have hm' : (m' : ℝ) ≤ 7 := by exact_mod_cast (show m' ≤ 7 by omega)
    have h0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [hatTen, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx <;> rcases hx with hx | hx | hx <;> rw [hx] <;> push_cast <;> linarith
 
def endpoint (i k j c : ℕ) : ℚ :=
  factor i * factor k * (2:ℚ)^j * detGM (letterData i) (letterData k) j c

open Finite979.Cert

def underlying (i : ℕ) := if i = 0 then (1 : Kern) else (L (index i)).kern

theorem kernData (i : ℕ) (hi : i < 17) (c : ℕ) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, underlying i = Kern.single n F ∧ LetterOKM (letterData i) c F := by
  by_cases h : i < 7
  · interval_cases i
    · exact ⟨0, fun _ => 1, one_eq_single, letterOKM_E c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [0,1/2] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_two]; ring) c⟩
    · exact ⟨3, _, rfl, letterOKM_simplex 3 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 1] _ (fun t => by simp [pe_cons]) c⟩
  have hL : L (index i) = hatLetter 10 (i-7) := by
    simp only [index, L, Nat.mod_eq_of_lt hi, if_neg h]
  have hr := Finite979.Cert.regular (index i)
  rw [hL] at hr
  obtain ⟨hp,hq⟩ := hatTen_ok (i-7) (by omega)
  simp only [underlying, letterData, if_neg h, if_neg (show i ≠ 0 by omega), hL]
  exact ⟨1, fun u => hat 10 (i-7) (u 0), rfl, letterOKM_Jgen _ _ hr _ hp hq (fun _ ht => hatTenPf _ ht) c⟩

theorem underlying_eq (i : ℕ) :
    lpKern L (single i) = (factor i : ℝ) • underlying i := by
  by_cases hi : i = 0
  · subst i
    simp [single, lpKern, factor, underlying]
  · simp only [single, if_neg hi, lpKern, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, ← Algebra.smul_def, underlying]
    by_cases h : i < 7 <;> simp [factor, hi, h]

theorem Delta₂_smul_kern (P : Polynomial ℝ) (r : ℕ) (θ ψ c : ℝ) (K : Kern) :
    Delta₂ P r θ ψ (c • K) = c * Delta₂ P r θ ψ K := by
  unfold Delta₂
  rw [← tsum_mul_left]
  congr 1; ext k
  rw [Kern.dilate_smul]
  simp only [Kern.smul_f, mul_assoc]
  rw [integral_const_mul]; ring

theorem endpoint_eq (i k j c : ℕ) (hi : i < 17) (hk : k < 17) (hj : 1 ≤ j) :
    Delta₂ (Polynomial.X ^ j) c (1/2) 1 (lpKern L (single i * single k)) =
      ((endpoint i k j c : ℚ) : ℝ) := by
  obtain ⟨n,F,hF,h1⟩ := kernData i hi c
  obtain ⟨m,G,hG,h2⟩ := kernData k hk c
  rw [lpKern_mul, underlying_eq, underlying_eq, hF, hG, smul_mul_assoc, mul_smul_comm,
      Delta₂_smul_kern, Delta₂_smul_kern, delta₂_eq_detGM h1 h2 j hj]
  unfold endpoint
  push_cast
  ring

theorem endpoint_poly (a : Fin 70) (j c : ℕ) (hj : 1 ≤ j) :
    Delta₂ (Polynomial.X ^ j) c (1/2) 1 (lpKern L (poly a)) =
      ((endpoint (chosen a).1 (chosen a).2 j c : ℚ) : ℝ) :=
  endpoint_eq _ _ _ _ (short_word a).1 (short_word a).2.1 hj

end Mixed979.Calc
end
