import GramDetector
import Batteries.Tactic.OpenPrivate

/- Ordered four-shift asymptotics for two independent marked tapers.
   SPDX-License-Identifier: Apache-2.0
   Adapted from Kristian Muri Knausgård's STVA217, 25 December 2026,
   https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
   Parts 18, 19, 22, 23. The marked coefficient at k₁ now uses the left
   taper and the coefficient at k₂ uses the right taper, including in
   the diagonal arithmetic sums and in the main-term integrals.
   Only the right taper is restricted to at most one mark per atom.
   This retains both mixed derivative orderings. -/

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB BHB.MT BHB.MTP Distinct67.MarkedGram Distinct67.MarkedGram.TPS
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Gram979
open private norm_SSleadAtom_le from Low90.Third

def ordSS (left right : MarkedTap) (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    ((bMarked left y k₁ * bMarked right y k₂ : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w)
        * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))

def ordLead (left right : MarkedTap) (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  (left.atoms.map fun a₁ => (right.atoms.map fun a₂ =>
    SSleadAtom a₁ a₂ ly ε α ν β w).sum).sum

theorem ordSS_expand (left right : MarkedTap) (y : ℝ) (ε α ν β w : ℂ) :
    ordSS left right y ε α ν β w
      = (left.atoms.map fun a₁ =>
          (right.atoms.map fun a₂ => SSPair (T2D.aAtom a₁) (T2D.aAtom a₂) y ε α ν β w).sum).sum := by
  set K : ℕ → ℕ → ℂ := fun k₁ k₂ =>
    (k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)
  have hb : ∀ (g : MarkedTap) (k : ℕ), ((bMarked g y k : ℝ) : ℂ)
      = (g.atoms.map fun a => (μ k : ℂ) * ((T2D.aAtom a y k : ℝ) : ℂ)).sum := by
    intro g k
    unfold bMarked T2D.aAtom
    rw [Complex.ofReal_mul, ofReal_list_sum, list_sum_complex_mul_left]
    simp only [Complex.ofReal_intCast]
  have hpt : ∀ k₁ k₂ : ℕ,
      ((bMarked left y k₁ * bMarked right y k₂ : ℝ) : ℂ) * K k₁ k₂
      = (left.atoms.map fun a₁ => (right.atoms.map fun a₂ =>
          (((μ k₁ : ℝ) * T2D.aAtom a₁ y k₁ * ((μ k₂ : ℝ) * T2D.aAtom a₂ y k₂) : ℝ) : ℂ) * K k₁ k₂).sum).sum := by
    intro k₁ k₂
    rw [Complex.ofReal_mul, hb left k₁, hb right k₂, mul_assoc, list_sum_complex_mul_right]
    congr 1; apply List.map_congr_left; intro a₁ _
    rw [list_sum_complex_mul_right, list_sum_complex_mul_left]
    congr 1; apply List.map_congr_left; intro a₂ _
    push_cast; ring
  unfold ordSS
  change ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
      ((bMarked left y k₁ * bMarked right y k₂ : ℝ) : ℂ) * K k₁ k₂ = _
  simp_rw [hpt]
  rw [list_sum_complex_finset_sum2]
  congr 1; apply List.map_congr_left; intro a₁ _
  rw [list_sum_complex_finset_sum2]; rfl

theorem ordSS_approx (left right : MarkedTap) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖ordSS left right y ε α ν β w - ordLead left right (Real.log y) ε α ν β w‖
          ≤ C / Real.log y ^ 2 := by
  obtain ⟨C, y₀, hC0, h⟩ := TPS.list_asymp_sum left.atoms
    (fun a₁ y ε α ν β w => (right.atoms.map fun a₂ => TPS.SSPair (T2D.aAtom a₁) (T2D.aAtom a₂) y ε α ν β w).sum)
    (fun a₁ y ε α ν β w => (right.atoms.map fun a₂ => SSleadAtom a₁ a₂ (Real.log y) ε α ν β w).sum)
    (fun a₁ _ => TPS.list_asymp_sum right.atoms
      (fun a₂ y ε α ν β w => TPS.SSPair (T2D.aAtom a₁) (T2D.aAtom a₂) y ε α ν β w)
      (fun a₂ y ε α ν β w => SSleadAtom a₁ a₂ (Real.log y) ε α ν β w)
      (fun a₂ _ => TPS.SSAtom_asymp hM a₁ a₂))
  refine ⟨C, y₀, hC0, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
  rw [ordSS_expand left right]
  exact h y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw

theorem continuous_ordLead (left right : MarkedTap) (ly : ℝ) :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ × ℂ =>
      ordLead left right ly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold ordLead
  exact continuous_list_sum_map left.atoms _ fun a₁ _ =>
    continuous_list_sum_map right.atoms _ fun a₂ _ => continuous_SSleadAtom a₁ a₂ ly

theorem norm_ordLead_le (left right : MarkedTap) (hright : right.marks2 = []) {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖ordLead left right ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith only [hly]
  set f1 : TapAtom → ℝ := fun a =>
    (if a.ks.length = 0 then 1 else if a.ks.length = 1 then 3 else 7) * a.weight
  set f2 : TapAtom → ℝ := fun a =>
    (if a.ks.length = 0 then 1 else if a.ks.length = 1 then 12 else 141) * a.weight
  have hf1_0 : ∀ a : TapAtom, 0 ≤ f1 a := fun a =>
    mul_nonneg (by split_ifs <;> norm_num) a.weight_nonneg
  have hf2_0 : ∀ a : TapAtom, 0 ≤ f2 a := fun a =>
    mul_nonneg (by split_ifs <;> norm_num) a.weight_nonneg
  have hsum_f2 : 0 ≤ (right.atoms.map f2).sum := list_sum_map_nonneg right.atoms f2 fun a _ => hf2_0 a
  have hbound : ‖ordLead left right ly ε α ν β w‖ ≤ 2 * (left.atoms.map f1).sum * (right.atoms.map f2).sum / ly := by
    unfold ordLead
    refine (norm_list_sum_le _).trans ?_
    rw [List.map_map]
    refine (list_sum_map_le left.atoms _ (fun a₁ => f1 a₁ * (2 * (right.atoms.map f2).sum / ly)) fun a₁ _ => ?_).trans ?_
    · dsimp only [Function.comp_apply]
      refine (norm_list_sum_le _).trans ?_
      rw [List.map_map]
      refine (list_sum_map_le right.atoms _ (fun a₂ => (2 * f1 a₁ / ly) * f2 a₂) fun a₂ _ => ?_).trans ?_
      · dsimp only [Function.comp_apply]
        refine (norm_SSleadAtom_le a₁ a₂ hly0 hρ hρly hε hα hν hβ hw).trans (le_of_eq ?_)
        dsimp only [f1, f2]; ring
      · rw [list_sum_map_const_mul]; exact le_of_eq (by ring)
    · rw [list_sum_map_mul_const]; exact le_of_eq (by ring)
  have hl : (left.atoms.map f1).sum ≤ 1 := by
    set a : ℝ := left.fM0 + left.fM1
    set b : ℝ := (left.marks.map MarkTerm.weight).sum
    set c : ℝ := (left.marks2.map Mark2Term.weight).sum
    have ha0 : 0 ≤ a := add_nonneg left.fM0_nonneg left.fM1_nonneg
    have hb0 : 0 ≤ b := list_sum_map_nonneg left.marks _ fun t _ => t.weight_nonneg
    have hc0 : 0 ≤ c := list_sum_map_nonneg left.marks2 _ fun t _ => t.weight_nonneg
    have hS1 : (left.atoms.map f1).sum = a + 3 * b + 7 * c := by
      unfold MarkedTap.atoms
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.map_map]
      have h0 : f1 (stdAtom left) = a := by simp [f1, stdAtom, TapAtom.weight, TapAtom.Kprod, a]
      have h1 : (left.marks.map (f1 ∘ mk1Atom)).sum = 3 * b := by
        rw [← list_sum_map_const_mul]; congr 1
        exact List.map_congr_left fun t _ => by simp [f1, mk1Atom, TapAtom.weight, TapAtom.Kprod, MarkTerm.weight]
      have h2 : (left.marks2.map (f1 ∘ mk2Atom)).sum = 7 * c := by
        rw [← list_sum_map_const_mul]; congr 1
        exact List.map_congr_left fun t _ => by simp [f1, mk2Atom, TapAtom.weight, TapAtom.Kprod, Mark2Term.weight]
      rw [h0, h1, h2]
    have hnorm : a + 6 * b + 40 * c ≤ 1 := left.norm_le
    linarith only [hnorm, hS1, ha0, hb0, hc0]
  have hr : (right.atoms.map f2).sum ≤ 3 := by
    set a : ℝ := right.fM0 + right.fM1
    set b : ℝ := (right.marks.map MarkTerm.weight).sum
    set c : ℝ := (right.marks2.map Mark2Term.weight).sum
    have ha0 : 0 ≤ a := add_nonneg right.fM0_nonneg right.fM1_nonneg
    have hb0 : 0 ≤ b := list_sum_map_nonneg right.marks _ fun t _ => t.weight_nonneg
    have hc0 : 0 ≤ c := list_sum_map_nonneg right.marks2 _ fun t _ => t.weight_nonneg
    have hS2 : (right.atoms.map f2).sum = a + 12 * b + 141 * c := by
      unfold MarkedTap.atoms
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.map_map]
      have h0 : f2 (stdAtom right) = a := by simp [f2, stdAtom, TapAtom.weight, TapAtom.Kprod, a]
      have h1 : (right.marks.map (f2 ∘ mk1Atom)).sum = 12 * b := by
        rw [← list_sum_map_const_mul]; congr 1
        exact List.map_congr_left fun t _ => by simp [f2, mk1Atom, TapAtom.weight, TapAtom.Kprod, MarkTerm.weight]
      have h2 : (right.marks2.map (f2 ∘ mk2Atom)).sum = 141 * c := by
        rw [← list_sum_map_const_mul]; congr 1
        exact List.map_congr_left fun t _ => by simp [f2, mk2Atom, TapAtom.weight, TapAtom.Kprod, Mark2Term.weight]
      rw [h0, h1, h2]
    have hnorm : a + 6 * b + 40 * c ≤ 1 := right.norm_le
    have hzero : c = 0 := by simp [c, hright]
    linarith only [hnorm, hS2, ha0, hb0, hzero]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ hly0.le
  calc 2 * (left.atoms.map f1).sum * (right.atoms.map f2).sum
      ≤ (2 : ℝ) * 1 * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hr hsum_f2 (by norm_num)
    _ = 6 := by norm_num

def orderedPrincipal (left right : MarkedTap) (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) *
    (((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
      ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
def orderedContour (left right : MarkedTap) (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * ordSS left right (ymol θ T) ε α ν β w)
def orderedLead (left right : MarkedTap) (κ θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (κ : ℂ) * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * ordLead left right (Real.log (ymol θ T)) ε α ν β w)))

def ord_Gk (left right : MarkedTap) (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (ε : ℂ) : ℂ :=
  ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
    PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
theorem ord_sqInt_Gk (left right : MarkedTap) (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (r : ℝ) :
    ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) *
        (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = (2 * π * I)⁻¹ * sqInt r (ord_Gk left right h θ T α ν β ww k₁ k₂) := by
  have e1 := sqInt_const_mul r ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)
    (fun ε => ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
      PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e2 := sqInt_const_mul r (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww)
    (fun ε => PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e3 : sqInt r (ord_Gk left right h θ T α ν β ww k₁ k₂)
      = ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
        sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))) := by
    rw [← e2]
    exact e1
  rw [e3]
  ring
theorem ord_continuousOn_Gk (left right : MarkedTap) (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) {α ν β : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (ww : ℂ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    ContinuousOn (ord_Gk left right w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * ρ)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hY : (0 : ℝ) < (k₂ : ℝ) * T / (2 * π * k₁) := by positivity
  exact continuousOn_const.mul
    (continuousOn_const.mul (SK.continuousOn_PhiT hRH w _ hY hρ hρ' hα hν hβ))
theorem ord_sum_Gk (left right : MarkedTap) (h : ℝ → ℝ) (θ : ℝ) {T : ℝ} (hT : 0 < T) (α ν β ww ε : ℂ) :
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ord_Gk left right h θ T α ν β ww k₁ k₂ ε
      = ((T / (2 * π) : ℝ) : ℂ) * (Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε
          * Zsh α ν β (1 + ε) * ordSS left right (ymol θ T) ε α ν β ww) := by
  unfold ordSS
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have h1 := (SK.mem_Krange_real hk₁).1
  have h2 := (SK.mem_Krange_real hk₂).1
  have hid := cpow_identity hT h1 h2 ε ww
  have hc : ((bMarked left (ymol θ T) k₁ * bMarked right (ymol θ T) k₂ / k₂ : ℝ) : ℂ)
      = ((bMarked left (ymol θ T) k₁ * bMarked right (ymol θ T) k₂ : ℝ) : ℂ) * (1 / (k₂ : ℂ)) := by
    push_cast
    ring
  unfold ord_Gk PhiT MK.BHB.bcoef
  rw [hc]
  linear_combination (((bMarked left (ymol θ T) k₁ * bMarked right (ymol θ T) k₂ : ℝ) : ℂ) * Ht h (1 + ε)
    * Zsh α ν β (1 + ε) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) * hid
theorem ord_sum_sqInt_eq_JJ (left right : MarkedTap) (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T →
      ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
        = ((T / (2 * π) : ℝ) : ℂ) * orderedContour left right w.h θ T α ν β ww := by
  refine ⟨3, ?_⟩
  intro T hT α ν β ww hα hν hβ _
  have hT1 : 1 < T := by linarith only [hT, hθ, hθ']
  have hT0 : 0 < T := by linarith only [hT, hθ, hθ']
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρ32 : rhoT T ≤ 1 / 32 := by
    have hL : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith only [hT, hθ, hθ', this]
    unfold rhoT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hL, hθ, hθ']
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  have hGc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ContinuousOn (ord_Gk left right w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * rhoT T)) := fun k₁ hk₁ k₂ hk₂ =>
    ord_continuousOn_Gk left right hRH w hT0 hρ hρ32 hα hν hβ ww (SK.mem_Krange_real hk₁).1
      (SK.mem_Krange_real hk₂).1
  have hGc1 : ∀ k₁ ∈ Krange θ T, ContinuousOn
      (fun ε => ∑ k₂ ∈ Krange θ T, ord_Gk left right w.h θ T α ν β ww k₁ k₂ ε) (sqBdy (4 * rhoT T)) :=
    fun k₁ hk₁ => continuousOn_finsetSum _ (hGc k₁ hk₁)
  have hs1 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ord_Gk left right w.h θ T α ν β ww k₁ k₂ ε)
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, sqInt (4 * rhoT T) (ord_Gk left right w.h θ T α ν β ww k₁ k₂) := by
    have a1 := sqInt_finset_sum hr (Krange θ T)
      (f := fun k₁ ε => ∑ k₂ ∈ Krange θ T, ord_Gk left right w.h θ T α ν β ww k₁ k₂ ε) hGc1
    refine a1.trans (Finset.sum_congr rfl fun k₁ hk₁ => ?_)
    exact sqInt_finset_sum hr (Krange θ T) (f := fun k₂ => ord_Gk left right w.h θ T α ν β ww k₁ k₂)
      (hGc k₁ hk₁)
  have hs2 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ord_Gk left right w.h θ T α ν β ww k₁ k₂ ε)
      = ((T / (2 * π) : ℝ) : ℂ) * sqInt (4 * rhoT T) (fun ε => Ht w.h (1 + ε)
          * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * ordSS left right (ymol θ T) ε α ν β ww) := by
    rw [← sqInt_const_mul]
    congr 1
    funext ε
    exact ord_sum_Gk left right w.h θ hT0 α ν β ww ε
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (ord_Gk left right w.h θ T α ν β ww k₁ k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
          ord_sqInt_Gk left right w.h θ T α ν β ww k₁ k₂ (4 * rhoT T)
    _ = (2 * π * I)⁻¹ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          sqInt (4 * rhoT T) (ord_Gk left right w.h θ T α ν β ww k₁ k₂) := by
        simp only [Finset.mul_sum]
    _ = ((T / (2 * π) : ℝ) : ℂ) * orderedContour left right w.h θ T α ν β ww := by
        rw [← hs1, hs2]
        unfold orderedContour
        ring

theorem orderedPrincipal_approx (left right : MarkedTap) (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T →
      ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖orderedPrincipal left right w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * orderedContour left right w.h θ T α ν β ww)‖
        ≤ C * T ^ (1 - η) := by
  have hη0 : 0 < min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) := lt_min (by norm_num) (by linarith only [hθ'])
  have hη8 : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ 1 / 8 := min_le_left _ _
  have hηθ : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ (1 / 2 - θ) / 4 := min_le_right _ _
  generalize min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) = η at hη0 hη8 hηθ
  obtain ⟨C₁, hC₁, htw⟩ := BHB.MTP.twisted_sum hRH w hη0 hη8
  obtain ⟨C₂, hC₂⟩ := BHB.MTP.sum_error_le 40 hθ (by linarith only [hθ, hη0, hηθ]) hη0
  obtain ⟨T₁, hJJ⟩ := ord_sum_sqInt_eq_JJ left right hRH w hθ hθ'
  refine ⟨2 * (3 * C₁ * max C₂ 0), η, max (max T₁ 40) (Real.exp (2 / (25 * η))), hη0, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT40 : (40 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 / (25 * η)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith only [hθ, hη0, hηθ, hT40]
  have hTone : 1 < T := by linarith only [hθ, hη0, hηθ, hT40]
  have hL : 2 / (25 * η) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hTe
  have hLpos : 0 < Real.log T := Real.log_pos hTone
  have hρ : 0 < BHB.MTP.rhoT T := BHB.MTP.rhoT_pos hTone
  have hρη : BHB.MTP.rhoT T ≤ η / 4 := by
    unfold BHB.MTP.rhoT
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith only [hL]
  have hD : orderedPrincipal left right w.h θ T α ν β ww
        - (-2) * (((T / (2 * π) : ℝ) : ℂ) * orderedContour left right w.h θ T α ν β ww)
      = (-2) * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          ((MK.BHB.bcoef left θ T k₁
            * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, BHB.MTP.ash α ν β M *
                ((BHB.rmean k₂ (M * k₁)
                  * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε)))) := by
    rw [← hJJ T hT1 α ν β ww hα hν hβ hww]
    unfold orderedPrincipal
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hterm : ∀ k₁ ∈ BHB.Krange θ T, ∀ k₂ ∈ BHB.Krange θ T,
      ‖((MK.BHB.bcoef left θ T k₁
          * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
          ((∑' M : ℕ, BHB.MTP.ash α ν β M *
              ((BHB.rmean k₂ (M * k₁)
                * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
            - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
              BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
        ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, -⟩ := BHB.MTP.SK.mem_Krange_real hk₁
    obtain ⟨h2, -⟩ := BHB.MTP.SK.mem_Krange_real hk₂
    have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
    have hY1 : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := BHB.MTP.SK.one_le_Y hθ'.le hT40 hk₁ h2
    have hRHS : 0 ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by positivity
    by_cases hsq : Squarefree k₂
    · rw [BHB.MTP.innerSeries_eq_Vsh w.h hT0 h1 hsq α ν β]
      have hq : Squarefree (k₂ / Nat.gcd k₁ k₂) :=
        hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      have hV := htw _ hq _ hY1 α ν β (hα.trans hρη) (hν.trans hρη) (hβ.trans hρη)
        (4 * BHB.MTP.rhoT T) (by linarith only [hα, hρ]) (by linarith only [hν, hβ, hρ]) (by linarith only [hθ, hηθ, hρ, hρη])
      have hc : ‖((MK.BHB.bcoef left θ T k₁
          * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)‖ ≤ 1 / (k₂ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk2]
        apply div_le_div_of_nonneg_right _ hk2.le
        calc |MK.BHB.bcoef left θ T k₁|
              * |MK.BHB.bcoef right θ T k₂|
            ≤ 1 * 1 :=
              mul_le_mul (abs_bMarked_le_one_of_mem_Krange left hk₁)
                (abs_bMarked_le_one_of_mem_Krange right hk₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hpw := BHB.MTP.SK.norm_ratio_cpow_le (by linarith only [hθ, hηθ, hρ, hρη] : θ ≤ 1) hTone hk₁ hk₂ hww
      rw [norm_mul, norm_mul]
      calc ‖((MK.BHB.bcoef left θ T k₁
              * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)‖
            * (‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖
            * ‖BHB.MTP.Vsh w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))‖)
          ≤ (1 / (k₂ : ℝ)) * (3 * (C₁ * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η))) :=
            mul_le_mul hc (mul_le_mul hpw hV (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by ring
    · have hb : MK.BHB.bcoef right θ T k₂ = 0 :=
        bMarked_eq_zero_of_not_squarefree right _ hsq
      rw [hb]
      simpa using hRHS
  have hS := hC₂ T hTone.le
  have hpow : T ^ (1 / 2 + θ + 3 * η) ≤ T ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hTone.le (by linarith only [hηθ])
  have hS' : ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T, (1 / (k₂ : ℝ))
        * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η) ≤ max C₂ 0 * T ^ (1 - η) :=
    calc _ ≤ C₂ * T ^ (1 / 2 + θ + 3 * η) := hS
      _ ≤ max C₂ 0 * T ^ (1 / 2 + θ + 3 * η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₂ 0 * T ^ (1 - η) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  rw [hD, norm_mul]
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  calc 2 * ‖∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          ((MK.BHB.bcoef left θ T k₁
            * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, BHB.MTP.ash α ν β M *
                ((BHB.rmean k₂ (M * k₁)
                  * BHB.MT.Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * BHB.MTP.sqInt (4 * BHB.MTP.rhoT T) (fun ε =>
                BHB.MTP.PhiT w.h (k₂ / Nat.gcd k₁ k₂)
                  ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
      ≤ 2 * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂)
    _ = 2 * (3 * C₁ * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T, (1 / (k₂ : ℝ))
          * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        simp only [Finset.mul_sum]
    _ ≤ 2 * (3 * C₁ * (max C₂ 0 * T ^ (1 - η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (by positivity)) (by norm_num)
    _ = 2 * (3 * C₁ * max C₂ 0) * T ^ (1 - η) := by ring

theorem ord_differentiableAt_SS (left right : MarkedTap) (y : ℝ) {ε α ν β w : ℂ} (h3 : 0 < (1 + ε + ν).re) :
    DifferentiableAt ℂ (fun ε => ordSS left right y ε α ν β w) ε := by
  unfold ordSS
  apply DifferentiableAt.fun_sum
  intro k₁ hk₁
  apply DifferentiableAt.fun_sum
  intro k₂ hk₂
  have hk₁0 : (k₁ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₁).1
    exact_mod_cast (show k₁ ≠ 0 by omega)
  have hk₂0 : (k₂ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₂).1
    exact_mod_cast (show k₂ ≠ 0 by omega)
  have d1 : DifferentiableAt ℂ (fun ε : ℂ => (k₁ : ℂ) ^ (-1 - (ε + w))) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₁0)
  have d2 : DifferentiableAt ℂ (fun ε : ℂ => (k₂ : ℂ) ^ (ε + w)) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₂0)
  have h3' : 0 < ((1 + ε) + ν).re := h3
  have d3 : DifferentiableAt ℂ (fun ε : ℂ => Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) ε :=
    DifferentiableAt.comp (g := Thq α ν β (k₂ / Nat.gcd k₁ k₂)) (f := fun ε : ℂ => 1 + ε) ε
      (ZN.differentiableAt_Thq _ h3') (by fun_prop)
  exact (differentiableAt_const _).fun_mul ((d1.fun_mul d2).fun_mul d3)
theorem ord_continuous_SSlead_eps (left right : MarkedTap) (ly : ℝ) (α ν β w : ℂ) :
    Continuous (fun ε : ℂ => ordLead left right ly ε α ν β w) := by
  have h1 := continuous_ordLead left right ly
  have h2 : Continuous fun ε : ℂ => (ε, α, ν, β, w) := by fun_prop
  have h3 := h1.comp h2
  have e : ((fun x : ℂ × ℂ × ℂ × ℂ × ℂ => ordLead left right ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∘
      (fun ε : ℂ => (ε, α, ν, β, w))) = fun ε : ℂ => ordLead left right ly ε α ν β w := by
    funext ε
    rfl
  rw [e] at h3
  exact h3
theorem ord_continuousOn_JJ_integrand (left right : MarkedTap) (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ContinuousOn (fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
          * ordSS left right (ymol θ T) ε α ν β ww) (sqBdy (4 * rhoT T)) := by
  refine ⟨Real.exp 1, fun T hT α ν β ww hα hν hβ _ => ?_⟩
  have hT1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  have hρ := rhoT_pos hT1
  have hρ50 : rhoT T ≤ 1 / 50 := by
    have e : rhoT T * Real.log T = 1 / 50 := by
      unfold rhoT
      field_simp
    nlinarith only [e, hL, hρ]
  intro ε hε
  have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 6 * rhoT T := by
    have := norm_le_of_mem_sqBdy hε
    linarith only [this]
  obtain ⟨h2a, h2b, h3a, h3b, h4a, h4b⟩ := ZN.shift_bounds h4 h6 hα hν hβ
  have hre : ∀ z : ℂ, ‖z‖ ≤ 7 * rhoT T → 1 / 2 < (1 + z).re := by
    intro z hz
    have := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    rw [Complex.add_re, Complex.one_re]
    linarith only [hz, hρ, hρ50, this]
  have n1 : ε ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 4) h4
  have n2 : ε + α ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h2a
  have n3 : ε + ν + β ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 2) h3a
  have n4 : ε + ν ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h4a
  have dz : ∀ g : ℂ → ℂ, DifferentiableAt ℂ g ε → g ε ≠ 1 →
      DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (g ε)) ε := fun g hg hne =>
    DifferentiableAt.comp (g := riemannZeta) (f := g) ε (differentiableAt_riemannZeta hne) hg
  have hz1 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε)) ε :=
    dz (fun ε => 1 + ε) (by fun_prop) (fun h0 => n1 (by linear_combination h0))
  have hz2 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + α)) ε :=
    dz (fun ε => 1 + ε + α) (by fun_prop) (fun h0 => n2 (by linear_combination h0))
  have hz3 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν + β)) ε :=
    dz (fun ε => 1 + ε + ν + β) (by fun_prop) (fun h0 => n3 (by linear_combination h0))
  have hz4 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν)) ε :=
    dz (fun ε => 1 + ε + ν) (by fun_prop) (fun h0 => n4 (by linear_combination h0))
  have hre4 : 1 / 2 < (1 + ε + ν).re := by
    rw [add_assoc]
    exact hre _ h4b
  have hz4' : riemannZeta (1 + ε + ν) ≠ 0 := BHB.riemannZeta_ne_zero_of_RH hRH hre4
  have hZ : DifferentiableAt ℂ (fun ε : ℂ => Zsh α ν β (1 + ε)) ε := by
    unfold Zsh
    exact ((hz1.fun_mul hz2).fun_mul hz3).fun_div hz4 hz4'
  have hre1 : 0 < (1 + ε).re := by
    have := hre ε (by linarith only [h6, hρ])
    linarith only [hρ, hρ50, this]
  have hH : DifferentiableAt ℂ (fun ε : ℂ => Ht w.h (1 + ε)) ε :=
    DifferentiableAt.comp (g := Ht w.h) (f := fun ε : ℂ => 1 + ε) ε
      (Ht_differentiableAt w hre1) (by fun_prop)
  have hc0 : ((T / (2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < T / (2 * π) := by positivity
    exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun ε : ℂ => ((T / (2 * π) : ℝ) : ℂ) ^ ε) ε :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hc0)
  have hS : DifferentiableAt ℂ (fun ε : ℂ => ordSS left right (ymol θ T) ε α ν β ww) ε :=
    ord_differentiableAt_SS left right (ymol θ T) (by linarith only [hre4, hρ, hρ50])
  exact (((hH.fun_mul hc).fun_mul hZ).fun_mul hS).continuousAt.continuousWithinAt
theorem ord_continuousOn_JJlead_integrand (left right : MarkedTap) (θ : ℝ) {T : ℝ} (hT : 1 < T) {α ν β ww : ℂ}
    (hα : ‖α‖ ≤ rhoT T) (hν : ‖ν‖ ≤ rhoT T) (hβ : ‖β‖ ≤ rhoT T) :
    ContinuousOn (fun ε => exp (ε * (L0 T : ℝ))
        * (Zl ε α ν β * ordLead left right (Real.log (ymol θ T)) ε α ν β ww)) (sqBdy (4 * rhoT T)) := by
  have hρ := rhoT_pos hT
  have hS : Continuous (fun ε : ℂ => ordLead left right (Real.log (ymol θ T)) ε α ν β ww) :=
    ord_continuous_SSlead_eps left right _ _ _ _ _
  have hZ : ContinuousOn (fun ε : ℂ => Zl ε α ν β) (sqBdy (4 * rhoT T)) := by
    unfold Zl
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro ε hε
    have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
    have h6 : ‖ε‖ ≤ 6 * rhoT T := by
      have := norm_le_of_mem_sqBdy hε
      linarith only [this]
    obtain ⟨h2a, -, h3a, -, -, -⟩ := ZN.shift_bounds h4 h6 hα hν hβ
    have n1 : ε ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 4) h4
    have n2 : ε + α ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h2a
    have n3 : ε + ν + β ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 2) h3a
    exact mul_ne_zero (mul_ne_zero n1 n2) n3
  have hE : Continuous (fun ε : ℂ => exp (ε * (L0 T : ℝ))) := by fun_prop
  exact hE.continuousOn.mul (hZ.mul hS.continuousOn)
theorem ord_integrand_diff_le (left right : MarkedTap) (hright : right.marks2 = []) (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ K T₀ : ℝ, 0 ≤ K ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T →
      ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T → ∀ ε ∈ sqBdy (4 * rhoT T),
      ‖Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
            * ordSS left right (ymol θ T) ε α ν β ww
          - (w.kap1 : ℂ) * (exp (ε * (L0 T : ℝ))
            * (Zl ε α ν β * ordLead left right (Real.log (ymol θ T)) ε α ν β ww))‖ ≤ K := by
  obtain ⟨C₀, hM⟩ := mobiusHyp_of_RH hRH
  obtain ⟨CS, y₀, hCS, hSS⟩ := ordSS_approx left right hM
  obtain ⟨CH, hH⟩ := Ht_near w
  obtain ⟨CZ, δZ, hδZ, hZ⟩ := Zsh_near
  have h6CS : 0 ≤ 6 + CS := by linarith only [hCS, hθ, hθ']
  have hq0 : 0 ≤ 50 / θ := div_nonneg (by norm_num) hθ.le
  refine ⟨2 * (6 * |CH| * (6 + CS) * (50 / θ + |CZ|) + |w.kap1| * |CZ| * (6 + CS) * (50 / θ)
      + |w.kap1| * CS * (50 / θ) ^ 2),
    max 7 (Real.exp (max (max (1 / θ) (|y₀| / θ)) (max (1 / (50 * δZ)) 1))), ?_, ?_⟩
  · have t1 : 0 ≤ 6 * |CH| * (6 + CS) * (50 / θ + |CZ|) :=
      mul_nonneg (mul_nonneg (by positivity) h6CS) (add_nonneg hq0 (abs_nonneg _))
    have t2 : 0 ≤ |w.kap1| * |CZ| * (6 + CS) * (50 / θ) :=
      mul_nonneg (mul_nonneg (by positivity) h6CS) hq0
    have t3 : 0 ≤ |w.kap1| * CS * (50 / θ) ^ 2 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hCS) (sq_nonneg _)
    linarith only [t1, t2, t3]
  intro T hT α ν β ww hα hν hβ hww ε hε
  have hT7 : 7 ≤ T := le_trans (le_max_left _ _) hT
  have hTM := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith only [hT7, hθ, hθ']
  have hT1 : 1 < T := by linarith only [hT7, hθ, hθ']
  have hLM := (Real.le_log_iff_exp_le hT0).mpr hTM
  have hL1 : 1 ≤ Real.log T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLM
  have hLθ : 1 / θ ≤ Real.log T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLM
  have hLy : |y₀| / θ ≤ Real.log T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLM
  have hLδ : 1 / (50 * δZ) ≤ Real.log T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρL : rhoT T * Real.log T = 1 / 50 := by
    unfold rhoT
    field_simp
  have hρδ : rhoT T ≤ δZ := by
    have h1 : 1 / 50 ≤ δZ * Real.log T := by
      have := mul_le_mul_of_nonneg_left hLδ hδZ.le
      have e : δZ * (1 / (50 * δZ)) = 1 / 50 := by field_simp
      linarith only [e, this]
    nlinarith only [hρL, h1, hθ, hθ', hL1]
  have hρ50 : rhoT T ≤ 1 / 50 := by nlinarith only [hL1, hρ, hρL]
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [hly]
    have := mul_le_mul_of_nonneg_left hLθ hθ.le
    have e : θ * (1 / θ) = 1 := by field_simp
    linarith only [e, this]
  have hρly : rhoT T * Real.log (ymol θ T) = θ / 50 := rhoT_mul_log_ymol hT1 θ
  have hρly' : rhoT T * Real.log (ymol θ T) ≤ 1 / 100 := by
    rw [hρly]
    linarith only [hθ']
  have hy : y₀ ≤ ymol θ T := by
    have h1 : |y₀| ≤ Real.log T * θ := by
      have := mul_le_mul_of_nonneg_left hLy hθ.le
      have e : θ * (|y₀| / θ) = |y₀| := by field_simp
      linarith only [e, this]
    have h2 : ymol θ T = Real.exp (Real.log T * θ) := by
      unfold ymol
      exact Real.rpow_def_of_pos hT0 θ
    have h3 := Real.add_one_le_exp (Real.log T * θ)
    have h4 := le_abs_self y₀
    rw [h2]
    linarith only [h1, h3, h4, hρ, hρ50]
  have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 6 * rhoT T := by
    have := norm_le_of_mem_sqBdy hε
    linarith only [this]
  have hε2 : ‖ε‖ ≤ 1 / 2 := by linarith only [h6, hρ, hρ50]
  have bH : ‖Ht w.h (1 + ε) - (w.kap1 : ℂ)‖ ≤ |CH| * (6 * rhoT T) :=
    (hH ε hε2).trans (mul_le_mul (le_abs_self _) h6 (norm_nonneg _) (abs_nonneg _))
  have bZ : ‖Zsh α ν β (1 + ε) - Zl ε α ν β‖ ≤ |CZ| / rhoT T :=
    (hZ (rhoT T) hρ hρδ ε α ν β h4 h6 hα hν hβ).trans
      (div_le_div_of_nonneg_right (le_abs_self _) hρ.le)
  have bZl : ‖Zl ε α ν β‖ ≤ 1 / rhoT T ^ 2 := norm_Zl_le hρ h4 h6 hα hν hβ
  have bS : ‖ordSS left right (ymol θ T) ε α ν β ww - ordLead left right (Real.log (ymol θ T)) ε α ν β ww‖
      ≤ CS / Real.log (ymol θ T) ^ 2 :=
    hSS (ymol θ T) hy (rhoT T) hρ hρly' ε α ν β ww h6 hα hν hβ hww
  have bSL : ‖ordLead left right (Real.log (ymol θ T)) ε α ν β ww‖ ≤ 6 / Real.log (ymol θ T) :=
    norm_ordLead_le left right hright hly1 hρ hρly' h6 hα hν hβ hww
  have bX : ‖exp (ε * (L0 T : ℝ))‖ ≤ 2 := norm_exp_mul_L0_le hT7 h6
  rw [cpow_eq_exp hT0 ε]
  have hmain := ZN.norm_diff_le bX bH bZ bZl bS bSL
  have hreal := ZN.real_bound hρ hly1 hθ hρly (abs_nonneg CH) (abs_nonneg CZ) hCS
    (abs_nonneg w.kap1)
  rw [Complex.norm_real, Real.norm_eq_abs] at hmain
  calc _ ≤ _ := hmain
    _ ≤ _ := by linarith only [hreal]
theorem ord_JJ_approx (left right : MarkedTap) (hright : right.marks2 = []) (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ‖orderedContour left right w.h θ T α ν β ww - orderedLead left right w.kap1 θ T α ν β ww‖ ≤ C / Real.log T := by
  obtain ⟨K, T₁, hK, hdiff⟩ := ord_integrand_diff_le left right hright hRH w hθ hθ'
  obtain ⟨T₂, hcont⟩ := ord_continuousOn_JJ_integrand left right hRH w θ
  refine ⟨K, max (max T₁ T₂) 2, hK, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hL : 0 < Real.log T := Real.log_pos hT3
  have hρ := rhoT_pos hT3
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  set f : ℂ → ℂ := fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
    * ordSS left right (ymol θ T) ε α ν β ww with hf
  set g : ℂ → ℂ := fun ε => exp (ε * (L0 T : ℝ))
    * (Zl ε α ν β * ordLead left right (Real.log (ymol θ T)) ε α ν β ww) with hg
  have hfc : ContinuousOn f (sqBdy (4 * rhoT T)) := hcont T hT2 α ν β ww hα hν hβ hww
  have hgc : ContinuousOn g (sqBdy (4 * rhoT T)) := ord_continuousOn_JJlead_integrand left right θ hT3 hα hν hβ
  have hgc' : ContinuousOn (fun ε => (w.kap1 : ℂ) * g ε) (sqBdy (4 * rhoT T)) :=
    continuousOn_const.mul hgc
  have e : orderedContour left right w.h θ T α ν β ww - orderedLead left right w.kap1 θ T α ν β ww
      = (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε) := by
    rw [sqInt_sub hr hfc hgc', sqInt_const_mul]
    unfold orderedContour orderedLead
    ring
  rw [e, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [h2]
  have hb : ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖ ≤ 8 * (4 * rhoT T) * K :=
    norm_sqInt_le hr fun ε hε => hdiff T hT1 α ν β ww hα hν hβ hww ε hε
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  calc (2 * π)⁻¹ * ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖
      ≤ (2 * π)⁻¹ * (8 * (4 * rhoT T) * K) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hπ.le)
    _ = 16 / (50 * π) * (K / Real.log T) := by
        unfold rhoT
        field_simp
        ring
    _ ≤ 1 * (K / Real.log T) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hK hL.le)
        rw [div_le_one (by positivity)]
        nlinarith only [h3, hθ, hθ']
    _ = K / Real.log T := one_mul _

end Gram979
end

section


/- SPDX-License-Identifier: Apache-2.0
   Ordered derivative extraction for the simultaneous shifts (a+b,b,t,b).
   Parts of the Cauchy bounds and exchange of sums adapt Knausgård's
   STVA217 parts 18 and 19, version and attribution in GramOrdered.lean. -/

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB BHB.MT BHB.MTP Distinct67.MarkedGram
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Gram979

abbrev Shifted := ℂ → ℂ → ℂ → ℂ → ℂ

/-- Coefficient of a^i b^j t^d after restricting the four-shift function.
The contour for each new variable has half the radius of the original one. -/
def pull (i j d : ℕ) (ρ : ℝ) (F : Shifted) : ℂ :=
  cc (ρ/2) i fun a => cc (ρ/2) j fun b => cc (ρ/2) d fun t => F (a+b) b t b

theorem pull_norm (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F : Shifted} {E : ℝ}
    (hF : ∀ α ν β w : ℂ, ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F α ν β w‖ ≤ E) :
    ‖pull i j d ρ F‖ ≤ E / (ρ/2) ^ d / (ρ/2) ^ j / (ρ/2) ^ i := by
  have hr : 0 < ρ / 2 := by positivity
  unfold pull
  refine norm_cc_le hr i fun a ha => norm_cc_le hr j fun b hb =>
    norm_cc_le hr d fun t ht => hF (a+b) b t b ?_ ?_ ?_ ?_
  · exact (norm_add_le a b).trans (by linarith only [ha,hb])
  all_goals linarith only [hb,ht,hρ]

theorem pull_cont {ρ : ℝ} (hρ : 0 < ρ) {F : Shifted} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => F (x.1 + x.2.1) x.2.1 x.2.2 x.2.1)
      (Metric.sphere (0 : ℂ) (ρ/2) ×ˢ Metric.sphere (0 : ℂ) (ρ/2) ×ˢ
       Metric.sphere (0 : ℂ) (ρ/2)) := by
  refine ContinuousOn.comp (g := fun p : ℂ × ℂ × ℂ × ℂ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (f := fun x : ℂ × ℂ × ℂ => (x.1+x.2.1,x.2.1,x.2.2,x.2.1)) hF (by fun_prop) ?_
  rintro ⟨a,b,t⟩ ⟨ha,hb,ht⟩
  have ha' : ‖a‖ = ρ/2 := by simpa using ha
  have hb' : ‖b‖ = ρ/2 := by simpa using hb
  have ht' : ‖t‖ = ρ/2 := by simpa using ht
  have h1 : ‖a+b‖ ≤ ρ := (norm_add_le a b).trans (by linarith only [ha',hb'])
  have h2 : ‖b‖ ≤ ρ := by linarith only [hb',hρ]
  have h3 : ‖t‖ ≤ ρ := by linarith only [ht',hρ]
  exact ⟨h1,h2,h3,h2⟩

theorem pull_add (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F G : Shifted}
    (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    pull i j d ρ (fun α ν β w => F α ν β w + G α ν β w) =
      pull i j d ρ F + pull i j d ρ G :=
  CA.cc3_add (by positivity : 0 < ρ / 2) i j d (K := fun a b t => F (a+b) b t b)
    (K' := fun a b t => G (a+b) b t b) (pull_cont hρ hF) (pull_cont hρ hG)

theorem pull_const_mul (i j d : ℕ) (ρ : ℝ) (c : ℂ) (F : Shifted) :
    pull i j d ρ (fun α ν β w => c * F α ν β w) = c * pull i j d ρ F := by
  unfold pull
  simp only [cc_const_mul]

theorem pull_sub (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F G : Shifted}
    (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    pull i j d ρ (fun α ν β w => F α ν β w - G α ν β w) =
      pull i j d ρ F - pull i j d ρ G := by
  have e : (fun α ν β w => F α ν β w - G α ν β w) =
      fun α ν β w => F α ν β w + (-1) * G α ν β w := by
    funext α ν β w
    ring
  rw [e, pull_add i j d hρ hF (hG.const_mul (-1)), pull_const_mul]
  ring

theorem pull_finset_sum (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ → ℂ → ℂ → ℂ} (hF : ∀ i ∈ s, PolyCont ρ (F i)) :
    pull i j d ρ (fun α ν β w => ∑ i ∈ s, F i α ν β w) = ∑ k ∈ s, pull i j d ρ (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := pull_const_mul i j d ρ 0 (fun _ _ _ _ => 0)
    simpa using h
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, PolyCont ρ (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [pull_add i j d hρ hFa (polyCont_finset_sum s hFs), ih hFs]

theorem pull_tsum (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {F : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hF : ∀ M, PolyCont ρ (F M))
    (hFb : ∀ M (α ν β w : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F M α ν β w‖ ≤ b M) :
    Summable (fun M => pull i j d ρ (F M)) ∧
    pull i j d ρ (fun α ν β w => ∑' M, F M α ν β w) = ∑' M, pull i j d ρ (F M) := by
  have hbd : ∀ M, ‖pull i j d ρ (F M)‖ ≤ b M / (ρ/2)^d / (ρ/2)^j / (ρ/2)^i := fun M => pull_norm i j d hρ (hFb M)
  have hsumb : Summable (fun M => b M / (ρ/2)^d / (ρ/2)^j / (ρ/2)^i) := ((hb.div_const _).div_const _).div_const _
  have hsn : Summable (fun M => ‖pull i j d ρ (F M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsumb
  have hs : Summable (fun M => pull i j d ρ (F M)) := hsn.of_norm
  refine ⟨hs, ?_⟩
  have hS : PolyCont ρ (fun α ν β w => ∑' M, F M α ν β w) := polyCont_tsum hb hF hFb
  have key : HasSum (fun M => pull i j d ρ (F M)) (pull i j d ρ (fun α ν β w => ∑' M, F M α ν β w)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsn]
    have htail : Filter.Tendsto (fun N => (∑' M, b (M + N)) / (ρ/2)^d / (ρ/2)^j / (ρ/2)^i) Filter.atTop (nhds 0) := by
      have h := (((tendsto_sum_nat_add b).div_const ((ρ/2)^d)).div_const ((ρ/2)^j)).div_const ((ρ/2)^i)
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    have hSN : PolyCont ρ (fun α ν β w => ∑ M ∈ Finset.range N, F M α ν β w) :=
      polyCont_finset_sum _ fun i _ => hF i
    rw [← pull_finset_sum i j d hρ _ fun i _ => hF i, ← norm_neg, neg_sub, ← pull_sub i j d hρ hS hSN]
    apply pull_norm i j d hρ
    intro α ν β w hα hν hβ hw
    have hsF : Summable (fun M => F M α ν β w) :=
      Summable.of_norm_bounded hb fun M => hFb M α ν β w hα hν hβ hw
    have e : ∑' M, F M α ν β w - ∑ M ∈ Finset.range N, F M α ν β w = ∑' M, F (M + N) α ν β w := by
      rw [← hsF.sum_add_tsum_nat_add N]
      ring
    rw [e]
    exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hb).hasSum
      fun M => hFb (M + N) α ν β w hα hν hβ hw
  exact key.tsum_eq.symm

/-- Normalized coefficients of the denominator convolution. -/
def betaWeight (d n : ℕ) : ℂ :=
  ∑ e ∈ n.divisors, (μ (n/e) : ℂ) * ((-(Real.log e : ℂ))^d / (d ! : ℂ))

@[simp] theorem betaWeight_zero (n : ℕ) :
    betaWeight 0 n = if n=1 then 1 else 0 := by
  have h : ∑ e ∈ n.divisors, (μ (n/e) : ℝ) = if n = 1 then 1 else 0 := by
    rw [Nat.sum_div_divisors n (fun a => (μ a : ℝ)), SM1.sum_divisors_moebius]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simpa [betaWeight, apply_ite] using hc

@[simp] theorem betaWeight_one (n : ℕ) : betaWeight 1 n = -(Λ n : ℂ) := by
  have hc := congrArg (fun x : ℝ => (x : ℂ)) (sum_divisors_moebius_log n)
  simpa [betaWeight, Finset.sum_neg_distrib] using congrArg Neg.neg hc

def coefficient (i j d k₁ k₂ M : ℕ) : ℂ :=
  ∑ r ∈ M.divisors, ∑ n ∈ r.divisors,
    betaWeight d n * ((-(Real.log ((r/n : ℕ) : ℝ) : ℂ))^i / (i ! : ℂ)) *
      ((-(Real.log ((r : ℝ)*k₁/k₂) : ℂ))^j / (j ! : ℂ))

def atomSh (k₁ k₂ r n e : ℕ) (α ν β w : ℂ) : ℂ :=
  ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * (((r/n : ℕ) : ℂ) ^ (-α) *
    (((μ (n/e) : ℂ) * (n : ℂ)^(-ν)) * (e : ℂ)^(-β)))

theorem atomSh_cont (ρ : ℝ) {k₁ k₂ r n e : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (hr : 1 ≤ r/n) (hn : 1 ≤ n) (he : 1 ≤ e) : PolyCont ρ (atomSh k₁ k₂ r n e) := by
  have hr' := SH.natCast_ne_zero_of_pos hr
  have hn' := SH.natCast_ne_zero_of_pos hn
  have he' := SH.natCast_ne_zero_of_pos he
  have hq := div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  unfold PolyCont atomSh
  have hq' : Continuous (fun x : ℂ × ℂ × ℂ × ℂ =>
      ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) := Continuous.const_cpow (by fun_prop) (Or.inl hq)
  have hr'' : Continuous (fun x : ℂ × ℂ × ℂ × ℂ =>
      (((r/n : ℕ) : ℂ) ^ (-x.1))) := Continuous.const_cpow (by fun_prop) (Or.inl hr')
  have hn'' : Continuous (fun x : ℂ × ℂ × ℂ × ℂ =>
      (n : ℂ)^(-x.2.1)) := Continuous.const_cpow (by fun_prop) (Or.inl hn')
  have he'' : Continuous (fun x : ℂ × ℂ × ℂ × ℂ =>
      (e : ℂ)^(-x.2.2.1)) := Continuous.const_cpow (by fun_prop) (Or.inl he')
  exact (hq'.mul (hr''.mul ((continuous_const.mul hn'').mul he''))).continuousOn

theorem atomSh_pull (i j d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {k₁ k₂ r n e : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (hr : 1 ≤ r/n) (hn : n ∈ r.divisors) (he : 1 ≤ e) :
    pull i j d ρ (atomSh k₁ k₂ r n e) =
      ((μ (n/e) : ℂ) * ((-(Real.log e : ℂ)) ^ d / (d ! : ℂ))) *
        ((-(Real.log ((r/n : ℕ) : ℝ) : ℂ)) ^ i / (i ! : ℂ)) *
        ((-(Real.log ((r : ℝ)*k₁/k₂) : ℂ)) ^ j / (j ! : ℂ)) := by
  have h1' : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have h2' : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hr' : (0 : ℝ) < ((r/n : ℕ) : ℝ) := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_mem_divisors hn
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hq : 0 < (k₂ : ℝ) / k₁ := div_pos h2' h1'
  have hrn : (r : ℝ) = ((r/n : ℕ) : ℝ) * n := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hn).1]
  have hl : Real.log ((r : ℝ)*k₁/k₂) =
      Real.log ((r/n : ℕ) : ℝ) + Real.log n - Real.log ((k₂ : ℝ)/k₁) := by
    rw [hrn, Real.log_div (by positivity) h2'.ne', Real.log_mul (by positivity) h1'.ne',
      Real.log_mul hr'.ne' hn'.ne', Real.log_div h2'.ne' h1'.ne']
    ring
  have eq1 : (fun a b t : ℂ => atomSh k₁ k₂ r n e (a+b) b t b) =
      fun a b t : ℂ => ((μ (n/e) : ℂ) * exp (-(Real.log ((r/n : ℕ) : ℝ) : ℂ)*a) *
        exp (-(Real.log ((r : ℝ)*k₁/k₂) : ℂ)*b)) * exp (-(Real.log e : ℂ)*t) := by
    funext a b t
    have hq' : (k₂ : ℂ)/(k₁ : ℂ) = (((k₂ : ℝ)/k₁ : ℝ) : ℂ) := by push_cast; rfl
    unfold atomSh
    rw [hq', Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le,
      Complex.cpow_def_of_ne_zero (SH.natCast_ne_zero_of_pos hr),
      Complex.cpow_def_of_ne_zero (SH.natCast_ne_zero_of_pos (Nat.pos_of_mem_divisors hn)),
      Complex.cpow_def_of_ne_zero (SH.natCast_ne_zero_of_pos he), hl]
    have logn : ∀ m : ℕ, Complex.log (m : ℂ) = (Real.log m : ℂ) := by
      intro m
      rw [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ m)]
      simp
    rw [logn, logn, logn]
    push_cast
    generalize (μ (n/e) : ℂ) = c
    simp only [← mul_assoc]
    rw [mul_comm _ c]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hrho : 0 < ρ/2 := by positivity
  unfold pull
  simp_rw [show ∀ a b t : ℂ, atomSh k₁ k₂ r n e (a+b) b t b =
      ((μ (n/e) : ℂ) * exp (-(Real.log ((r/n : ℕ) : ℝ) : ℂ)*a) *
        exp (-(Real.log ((r : ℝ)*k₁/k₂) : ℂ)*b)) * exp (-(Real.log e : ℂ)*t) from
      fun a b t => congrFun (congrFun (congrFun eq1 a) b) t]
  simp only [cc_const_mul, cc_exp hrho, SH.cc_mul_const]
  ring

theorem pull_shift_term (i j d : ℕ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    pull i j d ρ (fun α ν β w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M) =
      coefficient i j d k₁ k₂ M := by
  have hrn : ∀ r ∈ M.divisors, ∀ n ∈ r.divisors, 1 ≤ r/n := by
    intro r hr n hn
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hr) (Nat.mem_divisors.mp hn).1)
      (Nat.pos_of_mem_divisors hn)
  have hb : ∀ r ∈ M.divisors, ∀ n ∈ r.divisors, ∀ e ∈ n.divisors,
      PolyCont ρ (atomSh k₁ k₂ r n e) := fun r hr n hn e he =>
    atomSh_cont ρ h1 h2 (hrn r hr n hn) (Nat.pos_of_mem_divisors hn)
      (Nat.pos_of_mem_divisors he)
  have eq0 : (fun α ν β w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M)
      = fun α ν β w => ∑ r ∈ M.divisors, ∑ n ∈ r.divisors, ∑ e ∈ n.divisors,
          atomSh k₁ k₂ r n e α ν β w := by
    funext α ν β w
    simp only [ash, SH.csh_eq, Finset.mul_sum, atomSh]
  unfold coefficient
  rw [eq0, pull_finset_sum i j d hρ M.divisors
    (fun r hr => polyCont_finset_sum r.divisors fun n hn =>
      polyCont_finset_sum n.divisors (hb r hr n hn))]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [pull_finset_sum i j d hρ r.divisors
    (fun n hn => polyCont_finset_sum n.divisors (hb r hr n hn))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [pull_finset_sum i j d hρ n.divisors (hb r hr n hn)]
  unfold betaWeight
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he =>
    atomSh_pull i j d hρ h1 h2 (hrn r hr n hn) hn (Nat.pos_of_mem_divisors he)

theorem pull_innerSh (i j d : ℕ) (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    pull i j d ρ (innerSh w.h T k₁ k₂)
      = ∑' M : ℕ, coefficient i j d k₁ k₂ M * wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2 * π * (k₁ : ℝ) / (k₂ * T) := by positivity
  have hb : Summable (fun M : ℕ => Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
      * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|)) :=
    (summable_pow_mul_Hsym w ρ hu).mul_left _
  have hc0 : ((k₂ : ℂ) / (k₁ : ℂ)) ≠ 0 :=
    div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  have hF : ∀ M : ℕ, PolyCont ρ (fun α ν β ww =>
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)) := by
    intro M
    unfold PolyCont
    have hc := SH.continuous_ash4 M
    have hp : Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hc0)
    exact (continuous_const.mul (hp.mul hc)).continuousOn
  have hFb : ∀ M (α ν β ww : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖ww‖ ≤ ρ →
      ‖((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)‖
      ≤ Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
        * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ)
          * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|) := by
    intro M α ν β ww hα hν hβ hw
    have h3 := SH.norm_term_le w T k₁ k₂ hρ.le hα hν hβ M
    have h4 := SH.norm_ratio_cpow_le h1 h2 hw
    have e : ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)
        = ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * (ash α ν β M
          * ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) := by
      ring
    rw [e, norm_mul]
    exact mul_le_mul h4 h3 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨-, hd⟩ := pull_tsum i j d hρ hb hF hFb
  have e : innerSh w.h T k₁ k₂ = fun α ν β ww => ∑' M : ℕ,
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M) := by
    funext α ν β ww
    unfold innerSh
    rw [← tsum_mul_left]
    refine tsum_congr fun M => ?_
    ring
  rw [e, hd]
  refine tsum_congr fun M => ?_
  rw [pull_const_mul, pull_shift_term i j d h1 h2 M hρ, SH.wmean_eq', mul_comm]

theorem polyCont_orderedPrincipal (left right : MarkedTap) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (ρ : ℝ) :
    PolyCont ρ (orderedPrincipal left right w.h θ T) := by
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) := by
    intro k₁ hk₁
    apply polyCont_finset_sum
    intro k₂ hk₂
    exact (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  exact (polyCont_finset_sum (Krange θ T) h1).const_mul (-2)

def weightedCoefficients (i j d : ℕ) (left right : MarkedTap) (h : ℝ → ℝ) (θ T : ℝ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ)
      * ∑' M : ℕ, coefficient i j d k₁ k₂ M * wmean h T ((M : ℝ)*k₁/k₂) (rmean k₂ (M*k₁))

theorem orderedPrincipal_eq_pull (i j d : ℕ) (left right : MarkedTap) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    weightedCoefficients i j d left right w.h θ T = pull i j d ρ (orderedPrincipal left right w.h θ T) := by
  have hc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T, PolyCont ρ (fun α ν β ww =>
      ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ k₂ hk₂ =>
      (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ => polyCont_finset_sum _ (hc k₁ hk₁)
  have e : orderedPrincipal left right w.h θ T = fun α ν β ww => -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ((MK.BHB.bcoef left θ T k₁ * MK.BHB.bcoef right θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww := by
    funext α ν β ww
    rfl
  rw [e, pull_const_mul, pull_finset_sum i j d hρ _ h1]
  unfold weightedCoefficients
  congr 1
  apply Finset.sum_congr rfl
  intro k₁ hk₁
  rw [pull_finset_sum i j d hρ _ (hc k₁ hk₁)]
  apply Finset.sum_congr rfl
  intro k₂ hk₂
  rw [pull_const_mul, pull_innerSh i j d w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 hρ]

theorem ordered_kernel_cont (left right : MarkedTap) {ρ : ℝ} (hρ : 0 < ρ) (ly L₀ : ℝ) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exp (x.1 * (L₀ : ℂ)) * (Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1
          * ordLead left right ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
  have hS : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
      ordLead left right ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := continuous_ordLead left right ly
  have hE : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => exp (x.1 * (L₀ : ℂ))) := by fun_prop
  have hZ : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
    unfold Zl
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hε, hp⟩ := hx
    obtain ⟨hα, hν, hβ, -⟩ := hp
    have h4 : 4 * ρ ≤ ‖x.1‖ := norm_ge_of_mem_sqBdy hε
    have hνβ : ‖x.2.2.1 + x.2.2.2.1‖ < ‖x.1‖ :=
      lt_of_le_of_lt (norm_add_le _ _) (by linarith only [h4, hβ, hν, hρ])
    have n1 : x.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h4
      linarith
    have n2 : x.1 + x.2.1 ≠ 0 := LI.add_ne_zero_of_norm_lt (by linarith)
    have n3 : x.1 + x.2.2.1 + x.2.2.2.1 ≠ 0 := by
      rw [add_assoc]
      exact LI.add_ne_zero_of_norm_lt hνβ
    exact mul_ne_zero (mul_ne_zero n1 n2) n3
  exact hE.continuousOn.mul (hZ.mul hS.continuousOn)
theorem orderedLead_eq (left right : MarkedTap) (κ θ T : ℝ) :
    orderedLead left right κ θ T = fun α ν β w => ((κ : ℂ) * (2 * π * I)⁻¹) * sqInt (4 * rhoT T) (fun ε =>
      exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * ordLead left right (Real.log (ymol θ T)) ε α ν β w)) := by
  funext α ν β w
  unfold orderedLead
  ring
theorem polyCont_orderedLead (left right : MarkedTap) (κ θ : ℝ) {T : ℝ} (hT : 1 < T) : PolyCont (rhoT T) (orderedLead left right κ θ T) := by
  have hρ := rhoT_pos hT
  rw [orderedLead_eq left right]
  exact (polyCont_sqInt (by positivity)
    (ordered_kernel_cont left right hρ (Real.log (ymol θ T)) (L0 T))).const_mul _

theorem weightedCoefficients_near (i j d : ℕ) (left right : MarkedTap) (hright : right.marks2 = []) (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C₁ η C₂ T₀ : ℝ, 0 < η ∧ 0 ≤ C₂ ∧ ∀ T ≥ T₀, 1 < T ∧
      ‖weightedCoefficients i j d left right w.h θ T - ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
          * pull i j d (rhoT T) (orderedLead left right w.kap1 θ T)‖
        ≤ (C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T)) / (rhoT T / 2)^d / (rhoT T / 2)^j / (rhoT T / 2)^i := by
  obtain ⟨C₁, η, T₁, hη, h1⟩ := orderedPrincipal_approx left right hRH w hθ hθ'
  obtain ⟨C₂, T₂, hC₂, h2⟩ := ord_JJ_approx left right hright hRH w hθ hθ'
  refine ⟨C₁, η, C₂, max (max T₁ T₂) 2, hη, hC₂, ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  refine ⟨hT3, ?_⟩
  have hT0 : 0 < T := by linarith only [hT3, hθ, hθ']
  have hρ := rhoT_pos hT3
  have hL : 0 < Real.log T := Real.log_pos hT3
  set c : ℂ := (-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ) with hc
  set Lead : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => c * orderedLead left right w.kap1 θ T α ν β ww with hLead
  set Err : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => orderedPrincipal left right w.h θ T α ν β ww - Lead α ν β ww
    with hErr
  have hcn : ‖c‖ = T / π := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    field_simp
  have hLeadc : PolyCont (rhoT T) Lead := (polyCont_orderedLead left right w.kap1 θ hT3).const_mul c
  have hMc : PolyCont (rhoT T) (orderedPrincipal left right w.h θ T) := polyCont_orderedPrincipal left right w θ hT0 (rhoT T)
  have hErrc : PolyCont (rhoT T) Err := hMc.sub hLeadc
  have hE : ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖Err α ν β ww‖ ≤ C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T) := by
    intro α ν β ww hα hν hβ hww
    have a1 := h1 T hT1 α ν β ww hα hν hβ hww
    have a2 := h2 T hT2 α ν β ww hα hν hβ hww
    have e : Err α ν β ww
        = (orderedPrincipal left right w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * orderedContour left right w.h θ T α ν β ww))
          + c * (orderedContour left right w.h θ T α ν β ww - orderedLead left right w.kap1 θ T α ν β ww) := by
      rw [hErr, hLead, hc]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add a1 ?_)
    rw [norm_mul, hcn]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have hsplit : orderedPrincipal left right w.h θ T = fun α ν β ww => Lead α ν β ww + Err α ν β ww := by
    funext α ν β ww
    rw [hErr]
    ring
  have hDD : weightedCoefficients i j d left right w.h θ T = pull i j d (rhoT T) Lead + pull i j d (rhoT T) Err := by
    rw [orderedPrincipal_eq_pull i j d left right w θ hT0 hρ]
    conv_lhs => rw [hsplit]
    exact pull_add i j d hρ hLeadc hErrc

  have hLeadv : pull i j d (rhoT T) Lead =
      c * pull i j d (rhoT T) (orderedLead left right w.kap1 θ T) := by
    rw [hLead, pull_const_mul]
  rw [hDD, hLeadv, add_sub_cancel_left]
  exact pull_norm i j d hρ hE

open Filter Topology

/-- After division by T times the natural logarithmic power, every fixed
ordered derivative coefficient has the contour model as its main term. -/
theorem weightedCoefficients_asymp (i j d : ℕ) (left right : MarkedTap)
    (hright : right.marks2 = []) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ =>
      (weightedCoefficients i j d left right w.h θ T -
        ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ)) *
          pull i j d (rhoT T) (orderedLead left right w.kap1 θ T)) /
        ((T * Real.log T ^ (i+j+d) : ℝ) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C₁, η, C₂, T₀, hη, hC₂, hmain⟩ :=
    weightedCoefficients_near i j d left right hright hRH w hθ hθ'
  have h1 : Tendsto (fun T : ℝ => C₁ / T ^ η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hη)
  have h2 : Tendsto (fun T : ℝ => C₂ / π / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun T : ℝ =>
      (C₁ / T ^ η + C₂ / π / Real.log T) * 100^(i+j+d)) atTop (𝓝 0) := by
    simpa using (h1.add h2).mul_const ((100 : ℝ)^(i+j+d))
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop T₀] with T hT
  obtain ⟨hT1, hbd⟩ := hmain T hT
  have hT0 : 0 < T := by linarith only [hT1]
  have hL0 := Real.log_pos hT1
  have hp := Real.rpow_pos_of_pos hT0 η
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (div_le_div_of_nonneg_right hbd (by positivity)).trans_eq ?_
  rw [show rhoT T / 2 = (100 * Real.log T)⁻¹ by unfold rhoT; ring,
    Real.rpow_sub hT0, Real.rpow_one]
  simp only [inv_pow, div_inv_eq_mul, pow_add, mul_pow]
  field_simp

end Gram979
end

end


section


/- SPDX-License-Identifier: Apache-2.0
   Scaling the ordered four-shift contour to a fixed domain.
   This file works directly with the atom and interval definitions
   of Knausgård's STVA217, cited in GramOrdered.lean. -/

open MeasureTheory Complex Filter Topology
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB BHB.MT BHB.MTP Distinct67.MarkedGram Distinct67.MarkedGram.TPS
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Gram979

theorem rescale_integral (c a b : ℝ) (f : ℝ → ℂ) :
    (∫ x in (c*a)..(c*b), f x) = (c : ℂ) * ∫ t in a..b, f (c*t) := by
  rw [← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_left]

theorem rescale_integral_zero (c b : ℝ) (f : ℝ → ℂ) :
    (∫ x in (0:ℝ)..(c*b), f x) = (c : ℂ) * ∫ t in (0:ℝ)..b, f (c*t) := by
  simpa only [mul_zero] using rescale_integral c 0 b f

theorem rescale_cv {c : ℝ} (hc : 0 < c) {f g f' g' : ℝ → ℂ}
    (hf : ∀ t, f (c*t) = (c:ℂ)⁻¹ * f' t)
    (hg : ∀ t, g (c*t) = (c:ℂ)⁻¹ * g' t) (v : ℝ) :
    cv f g (c*v) = (c:ℂ)⁻¹ * cv f' g' v := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold cv
  rw [rescale_integral_zero, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← mul_sub, hf, hg]
  field_simp

theorem rescale_Dker {c : ℝ} (hc : 0 < c) (ε α ν β w : ℂ) (v : ℝ) :
    Dker (ε/c) (α/c) (ν/c) (β/c) (w/c) (c*v) = (c:ℂ)⁻¹ * Dker ε α ν β w v := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : ∀ t, x1 (ε/c) (w/c) (c*t) = (c:ℂ)⁻¹ * x1 ε w t := by
    intro t
    unfold x1
    rw [Complex.ofReal_mul, show (ε/c+w/c) * ((c:ℂ)*t) = (ε+w)*t by field_simp]
    ring
  have h2 : ∀ t, x2 (ν/c) (β/c) (w/c) (c*t) = (c:ℂ)⁻¹ * x2 ν β w t := by
    intro t
    unfold x2
    rw [Complex.ofReal_mul, show (w/c-ν/c) * ((c:ℂ)*t) = (w-ν)*t by field_simp]
    ring
  have h3 : ∀ t, x3 (α/c) (w/c) (c*t) = (c:ℂ)⁻¹ * x3 α w t := by
    intro t
    unfold x3
    ring
  unfold Dker
  rw [h1, h2, h3, rescale_cv hc h1 h2, rescale_cv hc h1 h3, rescale_cv hc h2 h3,
    rescale_cv hc h1 (rescale_cv hc h2 h3)]
  ring

theorem rescale_msh {c : ℝ} (hc : 0 < c) (ε α ν β w : ℂ) (v : ℝ) :
    msh (ε/c) (α/c) (ν/c) (β/c) (w/c) (c*v) = msh ε α ν β w v := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold msh
  rw [Complex.ofReal_mul,
    show (ε/c+w/c) * ((c:ℂ)*v) = (ε+w)*v by field_simp,
    show (w/c) * ((c:ℂ)*v) = w*v by field_simp,
    show (w/c-ν/c) * ((c:ℂ)*v) = (w-ν)*v by field_simp,
    show (w/c-ν/c-β/c) * ((c:ℂ)*v) = (w-ν-β)*v by field_simp,
    show (w/c-α/c) * ((c:ℂ)*v) = (w-α)*v by field_simp]

theorem rescale_AAmPoly {c : ℝ} (hc : 0 < c) (P : Polynomial ℝ) (y : ℝ) (lam : ℂ) (v : ℝ) :
    AAmPoly P (c*y) (lam/c) (c*v) = (c:ℂ)⁻¹ * AAmPoly P y lam v := by
  unfold AAmPoly
  rw [mul_div_mul_left _ _ hc.ne']
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem rescale_QQmPoly {c : ℝ} (hc : 0 < c) (P : Polynomial ℝ) (y : ℝ)
    (ε α ν β w : ℂ) (v : ℝ) :
    QQmPoly P (c*y) (ε/c) (α/c) (ν/c) (β/c) (w/c) (c*v)
      = (c:ℂ)⁻¹ * QQmPoly P y ε α ν β w v := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have he :
      (∫ s in (0:ℝ)..(c*v), ((P.derivative.eval ((c*v-s)/(c*y)) : ℝ) : ℂ) *
        Dker (ε/c) (α/c) (ν/c) (β/c) (w/c) s)
      = ∫ s in (0:ℝ)..v, ((P.derivative.eval ((v-s)/y) : ℝ) : ℂ) * Dker ε α ν β w s := by
    rw [rescale_integral_zero, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_sub, mul_div_mul_left _ _ hc.ne', rescale_Dker hc]
    field_simp
  unfold QQmPoly
  rw [he, mul_div_mul_left _ _ hc.ne']
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem rescale_U0Pair {c : ℝ} (hc : 0 < c) (P Q : Polynomial ℝ) (y : ℝ)
    (ε α ν β w : ℂ) (s t : ℝ) :
    U0Pair P Q (c*y) (ε/c) (α/c) (ν/c) (β/c) (w/c) (c*s) (c*t)
      = (c:ℂ)⁻¹ * U0Pair P Q y ε α ν β w s t := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold U0Pair
  rw [← mul_max_of_nonneg s t hc.le, ← mul_sub c y (max s t), rescale_integral_zero,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← add_div,
    rescale_AAmPoly hc, rescale_QQmPoly hc]
  field_simp

theorem rescale_CoreKernel2 {c : ℝ} (hc : 0 < c) (P Q : Polynomial ℝ) (y : ℝ)
    (ε α ν β w : ℂ) (a b₁ b₂ s t : ℝ) :
    CoreKernel2 P Q (c*y) (ε/c) (α/c) (ν/c) (β/c) (w/c) a b₁ b₂ s t
      = (c:ℂ)⁻¹ * CoreKernel2 P Q y ε α ν β w a b₁ b₂ s t := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold CoreKernel2
  have he : -(ε/c+w/c) * (((c*y)*a : ℝ) : ℂ) = -(ε+w)*((y*a:ℝ):ℂ) := by
    push_cast
    field_simp
  rw [he, mul_assoc c y b₁, mul_assoc c y b₂, mul_assoc c y s, mul_assoc c y t,
    rescale_msh hc, rescale_msh hc, rescale_U0Pair hc]
  ring

theorem rescale_SSleadAtom {c : ℝ} (hc : 0 < c) (a b : TapAtom) (y : ℝ)
    (ε α ν β w : ℂ) :
    SSleadAtom a b (c*y) (ε/c) (α/c) (ν/c) (β/c) (w/c)
      = (c:ℂ)⁻¹ * SSleadAtom a b y ε α ν β w := by
  unfold SSleadAtom
  rw [list_sum_complex_mul_left]
  congr 1
  apply List.map_congr_left
  rintro ⟨s,ln,l1,l2⟩ _
  dsimp only
  rw [Complex.real_smul, Complex.real_smul, mul_left_comm (c:ℂ)⁻¹, TPL.boxInt_mul_left ln l1 l2 (c:ℂ)⁻¹]
  congr 2
  funext a₀ b₁ b₂ u v
  exact rescale_CoreKernel2 hc _ _ _ _ _ _ _ _ _ _ _ _ _

theorem rescale_ordLead {c : ℝ} (hc : 0 < c) (left right : MarkedTap) (y : ℝ)
    (ε α ν β w : ℂ) :
    ordLead left right (c*y) (ε/c) (α/c) (ν/c) (β/c) (w/c)
      = (c:ℂ)⁻¹ * ordLead left right y ε α ν β w := by
  unfold ordLead
  simp_rw [list_sum_complex_mul_left, rescale_SSleadAtom hc]

theorem rescale_Zl {c : ℝ} (hc : 0 < c) (ε α ν β : ℂ) :
    Zl (ε/c) (α/c) (ν/c) (β/c) = (c:ℂ)^2 * Zl ε α ν β := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold Zl
  simp only [← add_div, div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem rescale_sqInt {c : ℝ} (hc : 0 < c) (r : ℝ) (f : ℂ → ℂ) :
    sqInt (r / c) f = (c:ℂ)⁻¹ * sqInt r (fun z => f (z/c)) := by
  have he : ∀ g : ℝ → ℂ, (∫ t in (-(r/c))..(r/c), g t) =
      (c:ℂ)⁻¹ * ∫ t in (-r)..r, g (t/c) := by
    intro g
    have h := rescale_integral c⁻¹ (-r) r g
    simpa only [inv_mul_eq_div, neg_div, Complex.ofReal_inv] using h
  have ha : ∀ x y : ℝ, ((x/y : ℝ) : ℂ) = (x:ℂ)/y := fun _ _ => Complex.ofReal_div _ _
  have hs : ∀ x y : ℝ,
      ((x/c : ℝ) : ℂ) + ((y/c : ℝ) : ℂ) * I = ((x : ℂ) + (y : ℂ) * I) / c := by
    intro x y
    rw [ha, ha]
    ring
  unfold sqInt
  rw [he, he, he, he]
  simp only [← neg_div, hs]
  ring

theorem rescale_cc {c : ℝ} (hc : 0 < c) (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    cc (ρ/c) n f = (c:ℂ)^n * cc ρ n (fun z => f (z/c)) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have he : ∀ t, circleMap 0 (ρ/c) t = circleMap 0 ρ t / (c:ℂ) := by
    intro t
    unfold circleMap
    push_cast
    ring
  unfold cc circleIntegral
  rw [mul_left_comm ((c:ℂ)^n)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [deriv_circleMap, deriv_circleMap, he, smul_eq_mul, smul_eq_mul]
  simp only [div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, pow_succ]
  field_simp

theorem rescale_pull {c : ℝ} (hc : 0 < c) (i j d : ℕ) (ρ : ℝ) (F : Shifted) :
    pull i j d (ρ/c) F = (c:ℂ)^(i+j+d) *
      pull i j d ρ (fun α ν β w => F (α/c) (ν/c) (β/c) (w/c)) := by
  unfold pull
  rw [show ρ/c/2 = (ρ/2)/c by ring]
  simp_rw [rescale_cc hc, ← add_div, cc_const_mul]
  rw [pow_add, pow_add]
  ring

def profile (left right : MarkedTap) (θ x : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * (1/50)) (fun ε =>
    exp (ε * (x:ℂ)) * (Zl ε α ν β * ordLead left right θ ε α ν β w))

theorem orderedLead_profile (left right : MarkedTap) (κ θ : ℝ) {T : ℝ}
    (hT : 1 < T) (α ν β w : ℂ) :
    orderedLead left right κ θ T (α/Real.log T) (ν/Real.log T) (β/Real.log T) (w/Real.log T)
      = (κ:ℂ) * profile left right θ (L0 T / Real.log T) α ν β w := by
  have hL := Real.log_pos hT
  have hL' : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [orderedLead_eq]
  dsimp only
  unfold profile
  rw [show 4 * rhoT T = (4 * (1/50)) / Real.log T by unfold rhoT; ring,
    rescale_sqInt hL, log_ymol (by linarith only [hT]), mul_comm θ (Real.log T)]
  rw [← mul_assoc (κ:ℂ), ← sqInt_const_mul]
  congr 2
  funext ε
  rw [rescale_Zl hL, rescale_ordLead hL, Complex.ofReal_div]
  rw [show ε / Real.log T * (L0 T : ℂ) = ε * ((L0 T : ℂ) / Real.log T) by ring]
  field_simp

theorem pull_orderedLead_profile (i j d : ℕ) (left right : MarkedTap) (κ θ : ℝ)
    {T : ℝ} (hT : 1 < T) :
    pull i j d (rhoT T) (orderedLead left right κ θ T) =
      (Real.log T : ℂ)^(i+j+d) * ((κ:ℂ) *
        pull i j d (1/50) (profile left right θ (L0 T / Real.log T))) := by
  rw [show rhoT T = (1/50) / Real.log T by unfold rhoT; ring, rescale_pull (Real.log_pos hT)]
  simp_rw [orderedLead_profile left right κ θ hT, pull_const_mul]

/-- Fixed square and fixed Cauchy circles. The only variable here is x. -/
def fixedCoefficient (i j d : ℕ) (left right : MarkedTap) (θ x : ℝ) : ℂ :=
  pull i j d (1/50) (profile left right θ x)

theorem pull_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (i j d : ℕ) {K : ℂ → Shifted}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (sqBdy r ×ˢ polyD ρ)) :
    ContinuousOn (fun ε => pull i j d ρ (K ε)) (sqBdy r) ∧
    pull i j d ρ (fun α ν β w => sqInt r (fun ε => K ε α ν β w)) =
      sqInt r (fun ε => pull i j d ρ (K ε)) := by
  apply SQ.cc_cc_cc_sqInt (by positivity : 0 < ρ/2) hr i j d
    (G := fun ε a b t => K ε (a+b) b t b)
  refine hK.comp (f := fun x : ℂ × ℂ × ℂ × ℂ =>
      (x.1,x.2.1+x.2.2.1,x.2.2.1,x.2.2.2,x.2.2.1)) (by fun_prop) ?_
  rintro ⟨ε,a,b,t⟩ ⟨hε,ha,hb,ht⟩
  have ha' : ‖a‖ = ρ/2 := by simpa using ha
  have hb' : ‖b‖ = ρ/2 := by simpa using hb
  have ht' : ‖t‖ = ρ/2 := by simpa using ht
  have h1 : ‖a+b‖ ≤ ρ := (norm_add_le a b).trans (by linarith only [ha',hb'])
  have h2 : ‖b‖ ≤ ρ := by linarith only [hb',hρ]
  have h3 : ‖t‖ ≤ ρ := by linarith only [ht',hρ]
  exact ⟨hε,h1,h2,h3,h2⟩

def integrand (i j d : ℕ) (left right : MarkedTap) (θ : ℝ) (ε : ℂ) : ℂ :=
  pull i j d (1/50) (fun α ν β w => Zl ε α ν β * ordLead left right θ ε α ν β w)

theorem fixedCoefficient_eq (i j d : ℕ) (left right : MarkedTap) (θ x : ℝ) :
    fixedCoefficient i j d left right θ x =
      (2 * π * I)⁻¹ * sqInt (4 * (1/50)) (fun ε =>
        exp (ε * (x:ℂ)) * integrand i j d left right θ ε) := by
  have h := (pull_sqInt (by norm_num : (0:ℝ) < 1/50) (by norm_num : (0:ℝ) ≤ 4 * (1/50)) i j d
    (K := fun ε α ν β w => exp (ε * (x:ℂ)) * (Zl ε α ν β * ordLead left right θ ε α ν β w))
    (ordered_kernel_cont left right (by norm_num : (0:ℝ) < 1/50) θ x)).2
  unfold fixedCoefficient profile integrand
  rw [pull_const_mul, h]
  simp_rw [pull_const_mul]

theorem integrand_cont (i j d : ℕ) (left right : MarkedTap) (θ : ℝ) :
    ContinuousOn (integrand i j d left right θ) (sqBdy (4 * (1/50))) := by
  have hc := ordered_kernel_cont left right (by norm_num : (0:ℝ) < 1/50) θ 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hc
  exact (pull_sqInt (by norm_num : (0:ℝ) < 1/50) (by norm_num : (0:ℝ) ≤ 4 * (1/50)) i j d hc).1

theorem continuousOn_profile_integral {r : ℝ} (hr : 0 ≤ r) (f : ℂ → ℂ)
    (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun x : ℝ => sqInt r (fun ε => exp (ε * (x:ℂ)) * f ε)) (Set.Icc 0 2) := by
  have he : ∀ g : ℝ → ℂ, Continuous g → (∀ t : ℝ, |t| ≤ r → g t ∈ sqBdy r) →
      ContinuousOn (fun x : ℝ => ∫ t in (-r)..r, exp (g t * (x:ℂ)) * f (g t)) (Set.Icc 0 2) := by
    intro g hg hg'
    refine SQ.continuousOn_intervalIntegral (isCompact_Icc (a := (0:ℝ)) (b := 2)) (by linarith only [hr] : -r ≤ r)
      (G := fun (t x : ℝ) => exp (g t * (x:ℂ)) * f (g t)) ?_
    exact ContinuousOn.mul (by fun_prop)
      (hf.comp (f := fun p : ℝ × ℝ => g p.1) (by fun_prop) (fun p hp => hg' p.1 (abs_le.mpr hp.1)))
  unfold sqInt
  have h1 := he (fun t => (t:ℂ) + ((-r : ℝ):ℂ) * I) (by fun_prop) fun _ hh => bottom_mem_sqBdy hh
  have h2 := he (fun t => (t:ℂ) + (r:ℂ) * I) (by fun_prop) fun _ hh => top_mem_sqBdy hh
  have h3 := he (fun t => (r:ℂ) + (t:ℂ) * I) (by fun_prop) fun _ hh => right_mem_sqBdy hh
  have h4 := he (fun t => ((-r : ℝ):ℂ) + (t:ℂ) * I) (by fun_prop) fun _ hh => left_mem_sqBdy hh
  exact ((h1.sub h2).add (continuousOn_const.mul h3)).sub (continuousOn_const.mul h4)

theorem fixedCoefficient_cont (i j d : ℕ) (left right : MarkedTap) (θ : ℝ) :
    ContinuousAt (fixedCoefficient i j d left right θ) 1 := by
  have h : ContinuousOn (fixedCoefficient i j d left right θ) (Set.Icc 0 2) := by
    have e : fixedCoefficient i j d left right θ =
        fun x : ℝ => (2 * π * I)⁻¹ * sqInt (4 * (1/50)) (fun ε =>
          exp (ε * (x:ℂ)) * integrand i j d left right θ ε) :=
      funext (fixedCoefficient_eq i j d left right θ)
    rw [e]
    exact continuousOn_const.mul (continuousOn_profile_integral (by norm_num) _
      (integrand_cont i j d left right θ))
  exact h.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

theorem L0_ratio :
    Tendsto (fun T : ℝ => L0 T / Real.log T) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ => Real.log (2 * π) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h' : Tendsto (fun T : ℝ => 1 - Real.log (2 * π) / Real.log T) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [L0_eq (by linarith only [hT]), sub_div, div_self (Real.log_pos hT).ne']

/-- The singular series for the ordered detector pair, including the entire
family of mixed first and second derivatives, has a fixed limit. The zeroth
Taylor index d=0 is the diagonal kernel, and d=1 inserts minus von Mangoldt. -/
theorem weightedCoefficients_limit (i j d : ℕ) (left right : MarkedTap)
    (hright : right.marks2 = []) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => weightedCoefficients i j d left right w.h θ T /
        ((T * Real.log T^(i+j+d) : ℝ):ℂ)) atTop
      (𝓝 ((-(w.kap1:ℂ) / (π:ℂ)) * fixedCoefficient i j d left right θ 1)) := by
  have h := weightedCoefficients_asymp i j d left right hright hRH w hθ hθ'
  have h₂ : Tendsto (fun T : ℝ => (-(w.kap1:ℂ) / (π:ℂ)) *
      fixedCoefficient i j d left right θ (L0 T / Real.log T)) atTop
      (𝓝 ((-(w.kap1:ℂ) / (π:ℂ)) * fixedCoefficient i j d left right θ 1)) :=
    ((fixedCoefficient_cont i j d left right θ).tendsto.comp L0_ratio).const_mul _
  have h₃ := h.add h₂
  rw [zero_add] at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast (by linarith only [hT] : T ≠ 0)
  have hL : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hT).ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold fixedCoefficient
  rw [pull_orderedLead_profile i j d left right w.kap1 θ hT]
  push_cast
  field_simp
  ring

end Gram979
end

end
