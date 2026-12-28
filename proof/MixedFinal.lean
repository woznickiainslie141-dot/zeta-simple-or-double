import MixedTrace
import MixedCombine
import MixedOff
import Identity979.SecondContinuous

/-
SPDX-License-Identifier: Apache-2.0
Pass from WPD.CondN labels to all regular symmetric kernels. Adapted from
Knausgård STVA217, Distinct67.MarkedMixed.marked_xu_mixed.
-/

noncomputable section
open Distinct67 Distinct67.WPD Distinct67.WPD.XuAux MeasureTheory Filter
open scoped BigOperators Real
namespace Mixed979

/-- Uniformity in the height for WPD.CondN labels. All multiplicity weights are retained. -/
def TraceTarget : Prop :=
  RiemannHypothesis → ∀ (w : BHB.Weight) (P : Polynomial ℝ) (r : ℕ),
    P.eval 0 = 0 → (r = 0 ∨ 2 ≤ r) →
    ∀ {θ h : ℝ}, 0 < θ → θ < 1/2 → 0 < h → h < 1 →
    ∀ (R : ℕ) (M : ℝ), 0 ≤ M → ∀ a : ℝ → ℕ → ℝ,
    (∀ᶠ T : ℝ in atTop, WPD.CondN h R M T (a T)) →
    (∀ᶠ T : ℝ in atTop, ∀ n, a T n ≠ 0 → Squarefree n) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector₂ P r θ T z * star (WPD.Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM₂ T (molCoef₂ P r θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤
        ε * TMA.Dsc T

namespace Approx
set_option maxHeartbeats 1200000

theorem sqfree_support (d : ℕ) (K : (Fin d → ℝ) → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ n, WPD.kernCoef d K T n ≠ 0 → Squarefree n := by
  exact Eventually.of_forall fun T n hn => by
    by_contra h
    exact hn (by simp [WPD.kernCoef,h])

theorem trace_limit (hTrace : TraceTarget) (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P : Polynomial ℝ) (r : ℕ) (hP : P.eval 0 = 0) (hr : r = 0 ∨ 2 ≤ r)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1)
    (R : ℕ) (M : ℝ) (hM : 0 ≤ M) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h R M T (a T))
    (hs : ∀ᶠ T : ℝ in atTop, ∀ n, a T n ≠ 0 → Squarefree n)
    {c : ℝ} (hc : Tendsto (fun T => MM₂ T (molCoef₂ P r θ T) (a T)) atTop (nhds c)) :
    MomentLimit w.toHeightWeight (fun T z => (detector₂ P r θ T z * star (WPD.Xpoly (a T) z)).re) c := by
  intro ε hε
  have hk0 : 0 < |w.kap1| + 1 := by positivity
  have hball : ∀ᶠ T in atTop, |MM₂ T (molCoef₂ P r θ T) (a T) - c| < ε / 2 / (|w.kap1| + 1) := by
    have := (Metric.tendsto_nhds.mp hc) (ε / 2 / (|w.kap1| + 1)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [hTrace hRH w P r hP hr hθ hθ' hh hh' R M hM a ha hs (ε / 2) (half_pos hε),
    hball, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hMM hT
  refine ⟨v.re, ?_, ?_⟩
  · refine (Complex.hasSum_re hv).congr_fun fun z => ?_
    rw [Complex.re_ofReal_mul]
  · have hD := dsc_nonneg_of_one_le hT
    set m := MM₂ T (molCoef₂ P r θ T) (a T)
    have h1 : |v.re - w.kap1 * m * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * m * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hb
    have h2 : |w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have e : w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T = w.kap1 * (m - c) * TMA.Dsc T := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg hD]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc |w.kap1| * |m - c| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hMM.le (abs_nonneg _) hk0.le
        _ = ε / 2 := by field_simp
    have e : v.re - w.kap1 * c * TMA.Dsc T =
        (v.re - w.kap1 * m * TMA.Dsc T) + (w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T) := by ring
    show |v.re - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
theorem integrableOn_mul_Dd₂ {P : Polynomial ℝ} {r : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {MD : ℝ}
    (hMD : ∀ u ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => 1), |Dd₂ P r θ d u| ≤ MD)
    (hF1 : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    IntegrableOn (fun u => F u * Dd₂ P r θ d u) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  refine integrableOn_Ici_of_bdd (C := CF * MD) (R := 1)
    (hF.meas.aestronglyMeasurable.mul ((Dd₂_continuousOn (c := r) hP hθ d).aestronglyMeasurable measurableSet_Ici))
    (fun x hx => ?_) (fun x hx => hF1 x (left_ne_zero_of_mul hx))
  rw [abs_mul]
  exact mul_le_mul (hCF x) (hMD x ⟨fun i => (hx i).1, fun i => (hx i).2⟩) (abs_nonneg _) hCF0
theorem positive (hTrace : TraceTarget) (hMertens : MertensTarget) (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P : Polynomial ℝ) (r : ℕ) (hP : P.eval 0 = 0) (hr : r = 0 ∨ 2 ≤ r)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P r θ T z * star (detector₂ P r θ T z)).re) D_GG)
    (d : ℕ) (hd : 1 ≤ d) (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K)
    (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P r θ T z * star (WPD.Xpoly (WPD.kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P r θ d u) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hK.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set ψ' : ℝ := (ψ + 1) / 2 with hψ'def
  have hψψ' : ψ < ψ' := by rw [hψ'def]; linarith
  have hψ'1 : ψ' < 1 := by rw [hψ'def]; linarith
  have hψ'0 : 0 < ψ' := by linarith
  set κ₁ := w.kap1 with hκ₁
  have hκ₁0 : 0 ≤ κ₁ := kap1_nonneg w
  obtain ⟨MD, hMD⟩ : ∃ MD : ℝ, ∀ u ∈ Set.Icc (0 : Fin (e + 1) → ℝ) (fun _ => 1), |Dd₂ P r θ (e + 1) u| ≤ MD := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin (e + 1) → ℝ)) (b := fun _ => 1)).exists_bound_of_continuousOn
      ((Dd₂_continuousOn (c := r) hP hθ (e + 1)).mono Set.Icc_subset_Ici_self)
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs] using hM u hu⟩
  have hMD0 : 0 ≤ MD := (abs_nonneg _).trans (hMD 0 ⟨le_rfl, fun _ => zero_le_one⟩)
  set CA : ℝ := |κ₁ * D_GG| + 1 with hCA
  have hCA0 : 0 < CA := by positivity
  set η : ℝ := ε / (4 * CA) with hη
  have hη0 : 0 < η := by positivity
  have hηCA : η * CA = ε / 4 := by rw [hη]; field_simp
  set δ : ℝ := min (ε / 4 / (κ₁ * MD + 1)) (ε * η / 2 / (κ₁ * (2 * C) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : κ₁ * MD * δ ≤ ε / 4 := le_of_min (mul_nonneg hκ₁0 hMD0) (min_le_left _ _) (by positivity)
  have hδ2 : κ₁ * (2 * C) * δ ≤ ε * η / 2 :=
    le_of_min (mul_nonneg hκ₁0 (by positivity)) (min_le_right _ _) (by positivity)
  obtain ⟨K₁, hK₁, hK₁s, hK₁C, hK₁ψ, ⟨L, hL, hlip⟩, hint⟩ := exists_approx hψψ' K hK hKs hKψ hC hδ0
  set K₂ : (Fin (e + 1) → ℝ) → ℝ := fun u => K u - K₁ u with hK₂def
  have hK₂ : FnRegular K₂ := by
    have e2 : K₂ = fun u => K u + -1 * K₁ u := funext fun u => by simp only [hK₂def]; ring
    rw [e2]
    exact hK.add (hK₁.const_mul (-1))
  have hK₂s : FnSymm K₂ := fun σ u => by
    show K (u ∘ σ) - K₁ (u ∘ σ) = K u - K₁ u
    rw [hKs σ u, hK₁s σ u]
  have hK₂ψ : ∀ u, K₂ u ≠ 0 → ∑ i, u i ≤ ψ' := by
    intro u hu
    by_cases h1 : K u = 0
    · have h2 : K₁ u ≠ 0 := fun h2 => hu (by simp only [hK₂def, h1, h2, sub_zero])
      exact hK₁ψ u h2
    · exact (hKψ u h1).trans hψψ'.le
  have hK₂C : ∀ u, |K₂ u| ≤ 2 * C := fun u => by
    have := abs_sub (K u) (K₁ u)
    have h1 := hC u
    have h2 := hK₁C u
    show |K u - K₁ u| ≤ 2 * C
    linarith
  have hsplit : ∀ u, K u = K₁ u + K₂ u := fun u => by simp only [hK₂def]; ring
  have hreg₂ := Kern.regular_single (e + 1) hK₂ hK₂s
  have hker₂ := hasKernel hK₂ hK₂s hK₂ψ
  have hmv := mean_value_b hRH w.toHeightWeight (polyOf (e + 1) K₂ ψ') (polyOf (e + 1) K₂ ψ')
    _ _ _ _ hker₂ hker₂ hreg₂ hreg₂ hψ'1 hψ'1
  have hPk : pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂) ≤ 2 * C * δ :=
    (pairing_single_le hK₂ hK₂s hK₂C (fun u hu => (hK₂ψ u hu).trans hψ'1.le)).trans
      (mul_le_mul_of_nonneg_left hint (by positivity))
  set Pk₂ := pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂)
  have hcond : ∀ᶠ T : ℝ in atTop, WPD.CondN ψ' (e + 1) (C + L) T (WPD.kernCoef (e + 1) K₁ T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact condN_of hK₁ hK₁s hψ'1 hK₁ψ hK₁C hL hlip hT
  have hpart1 := trace_limit hTrace hRH w P r hP hr hθ hθ' hψ'0 hψ'1 (e + 1) (C + L)
    (add_nonneg hC0 hL) (fun T => WPD.kernCoef (e + 1) K₁ T) hcond (sqfree_support _ _)
    (hMertens P r hP hr hθ hθ' (e + 1) K₁ hK₁ hK₁s)
  set c := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd₂ P r θ (e + 1) u with hc
  set c₁ := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd₂ P r θ (e + 1) u
    with hc₁
  have hcc : |c - c₁| ≤ MD * δ := by
    have hI₁ := integrableOn_mul_Dd₂ hP hθ hK₁ hMD (supp_unit hK₁ hψ'1.le hK₁ψ)
    have hI₂ := integrableOn_mul_Dd₂ hP hθ hK₂ hMD (supp_unit hK₂ hψ'1.le hK₂ψ)
    have hsum : ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd₂ P r θ (e + 1) u =
        (∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd₂ P r θ (e + 1) u) +
          ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd₂ P r θ (e + 1) u := by
      rw [← integral_add hI₁ hI₂]
      congr 1; funext u; rw [hsplit u]; ring
    have hdiff : c - c₁ = ((e + 1).factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd₂ P r θ (e + 1) u := by
      rw [hc, hc₁, hsum]; ring
    have hK₂i : Integrable K₂ := FnRegular.integrable hK₂
    have hpt : ∀ u, |K₂ u * Dd₂ P r θ (e + 1) u| ≤ MD * |K₂ u| := by
      intro u
      by_cases h0 : K₂ u = 0
      · rw [h0]; simp
      · have hu := supp_unit hK₂ hψ'1.le hK₂ψ u h0
        rw [abs_mul, mul_comm MD]
        exact mul_le_mul_of_nonneg_left (hMD u ⟨fun i => (hu i).1, fun i => (hu i).2⟩) (abs_nonneg _)
    have hbound : |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd₂ P r θ (e + 1) u| ≤ MD * δ := by
      calc |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd₂ P r θ (e + 1) u|
          ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), |K₂ u * Dd₂ P r θ (e + 1) u| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ici (0 : Fin (e + 1) → ℝ)))
              (fun u => K₂ u * Dd₂ P r θ (e + 1) u)
            simpa only [Real.norm_eq_abs] using this
        _ ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), MD * |K₂ u| :=
            setIntegral_mono_on hI₂.abs (hK₂i.abs.const_mul MD).integrableOn measurableSet_Ici
              fun u _ => hpt u
        _ ≤ ∫ u, MD * |K₂ u| :=
            setIntegral_le_integral (hK₂i.abs.const_mul MD)
              (Eventually.of_forall fun u => mul_nonneg hMD0 (abs_nonneg _))
        _ = MD * ∫ u, |K₂ u| := integral_const_mul MD _
        _ ≤ MD * δ := mul_le_mul_of_nonneg_left hint hMD0
    have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
    have hf1 : ((e + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (e + 1))
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hf)]
    calc ((e + 1).factorial : ℝ)⁻¹ * |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd₂ P r θ (e + 1) u|
        ≤ 1 * (MD * δ) := mul_le_mul hf1 hbound (abs_nonneg _) zero_le_one
      _ = MD * δ := one_mul _
  filter_upwards [hpart1 (ε / 4) (by positivity), hGram 1 one_pos, hmv (ε * η / 2) (by positivity),
    eventually_gt_atTop (1 : ℝ)] with T ⟨v₁, hv₁, hb₁⟩ ⟨a, ha, hba⟩ ⟨b, hb, hbb⟩ hT
  have hD : 0 ≤ TMA.Dsc T := dsc_nonneg_of_one_le hT.le
  have ha' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖detector₂ P r θ T z‖ ^ 2) a :=
    ha.congr_fun fun z => by rw [XuAux.re_mul_star_self]
  have hb' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖WPD.Xpoly (WPD.kernCoef (e + 1) K₂ T) z‖ ^ 2) b :=
    hb.congr_fun fun z => by rw [XuAux.re_mul_star_self, eval_eq_Xpoly hK₂ψ hT]
  obtain ⟨v₂, hv₂, hv₂b⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z)
    (f := fun z => detector₂ P r θ T z) (g := fun z => WPD.Xpoly (WPD.kernCoef (e + 1) K₂ T) z)
    (fun z => cw_nonneg w T z) hη0 ha' hb'
  refine ⟨v₁ + v₂, ?_, ?_⟩
  · refine (hv₁.add hv₂).congr_fun fun z => ?_
    rw [Xpoly_add hsplit hK₁ψ hK₂ψ hT]
    simp only [starRingEnd_apply, star_add, mul_add, Complex.add_re]
  · have haU : a ≤ CA * TMA.Dsc T := by
      have h1 := (abs_le.mp hba).2
      have h2 : κ₁ * D_GG * TMA.Dsc T ≤ |κ₁ * D_GG| * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hD
      rw [hCA]; linarith
    have hbU : b ≤ ε * η * TMA.Dsc T := by
      have h1 := (abs_le.mp hbb).2
      have h2 : κ₁ * Pk₂ * TMA.Dsc T ≤ κ₁ * (2 * C * δ) * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPk hκ₁0) hD
      have h3 : κ₁ * (2 * C * δ) * TMA.Dsc T ≤ ε * η / 2 * TMA.Dsc T := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        have : κ₁ * (2 * C * δ) = κ₁ * (2 * C) * δ := by ring
        rw [this]; exact hδ2
      linarith
    have hv₂U : |v₂| ≤ ε / 2 * TMA.Dsc T := by
      have h1 : η * a ≤ ε / 4 * TMA.Dsc T := by
        have := mul_le_mul_of_nonneg_left haU hη0.le
        rw [← mul_assoc, hηCA] at this; exact this
      have h2 : b / (4 * η) ≤ ε / 4 * TMA.Dsc T := by
        rw [div_le_iff₀ (by positivity)]
        have : ε / 4 * TMA.Dsc T * (4 * η) = ε * η * TMA.Dsc T := by ring
        rw [this]; exact hbU
      linarith
    have hcU : |κ₁ * (c₁ - c) * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ₁0, abs_of_nonneg hD, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc κ₁ * |c - c₁| ≤ κ₁ * (MD * δ) := mul_le_mul_of_nonneg_left hcc hκ₁0
        _ = κ₁ * MD * δ := by ring
        _ ≤ ε / 4 := hδ1
    have e1 : v₁ + v₂ - w.kap1 * c * TMA.Dsc T =
        (v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂ + κ₁ * (c₁ - c) * TMA.Dsc T := by
      rw [hκ₁]; ring
    show |v₁ + v₂ - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e1]
    have := abs_add_le ((v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂) (κ₁ * (c₁ - c) * TMA.Dsc T)
    have := abs_add_le (v₁ - w.kap1 * c₁ * TMA.Dsc T) v₂
    have hb₁' : |v₁ - w.kap1 * c₁ * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := hb₁
    linarith

theorem xu_of_trace (hTrace : TraceTarget) (hMertens : MertensTarget) : XuTarget := by
  intro hRH w P r hP hr θ ψ hθ hθ' hψ hψ' G hG d K hK hKs hKψ
  cases d with
  | zero =>
    refine trace_limit hTrace hRH w P r hP hr hθ hθ' hψ hψ' 0 |K 0| (abs_nonneg _)
      (fun T => WPD.kernCoef 0 K T) ?_ (sqfree_support _ _) (hMertens P r hP hr hθ hθ' 0 K hK hKs)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact DeltaAux.condN_const K hψ hT
  | succ e =>
    exact positive hTrace hMertens hRH w P r hP hr hθ hθ' hψ hψ' G hG (e+1)
      (Nat.succ_pos _) K hK hKs hKψ

end Approx
end Mixed979
end


/-
SPDX-License-Identifier: Apache-2.0
The gamma diagonal and forward prime sum for the second derivative.
Adapted from Knausgård STVA217, Distinct67.WPD.Ident and LongRed.Reduction.
-/

noncomputable section
open BHB BHB.Red LowBand Distinct67 Distinct67.WPD Filter Complex
open scoped ArithmeticFunction BigOperators Real
namespace Mixed979.Trace
open Mixed979.Poisson Mixed979.Principal
set_option maxHeartbeats 850000

def diagonal (k n : ℕ) := if k ∣ n then Real.log (n/k:ℕ)^2 else 0

def subtractor (k n : ℕ) :=
  if k ∣ n then Real.log (n/k:ℕ)^3 -
    2*Real.log (n/k:ℕ)*(∑ p ∈ (n/k).primeFactors, Real.log p^2) +
    ∑ p ∈ (n/k).primeFactors, Real.log p^3
  else 0

def offRow (w : Weight) (T : ℝ) (k n : ℕ) := ∑ m ∈ Mrange (Xtr T),
  if m*k=n then (0:ℂ) else ((d2 T m / Real.sqrt ((m:ℝ)*k*n):ℝ):ℂ)*Gam w T ((m:ℝ)*k/n)

theorem kap_sf (k : ℕ) {m : ℕ} (hm : Squarefree m) :
    kap k m = ∑ p ∈ m.primeFactors, Real.log p^(k+1) := by
  have h1 : kap k 1 = 0 := by simp [kap]
  simpa [h1] using kap_sqfree_mul k hm (one_ne_zero : (1:ℕ) ≠ 0)

theorem convolution {m : ℕ} (hm : Squarefree m) :
    (∑ d ∈ m.divisors, Real.log d^2 * Λ (m/d)) =
      Real.log m^3 - 2*Real.log m*(∑ p ∈ m.primeFactors, Real.log p^2) +
      ∑ p ∈ m.primeFactors, Real.log p^3 := by
  have he : (∑ d ∈ m.divisors, Real.log d^2 * Λ (m/d)) =
      ∑ q ∈ m.divisors, Real.log (m/q:ℕ)^2 * Λ q := by
    rw [← Nat.sum_div_divisors m (fun q => Real.log (m/q:ℕ)^2 * Λ q)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm.ne_zero]
  rw [he, ← kap_sf 1 hm, ← kap_sf 2 hm,
    show Real.log m ^ 3 = Real.log m ^ 2 * kap 0 m by rw [kap_zero]; ring]
  simp only [kap, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := Nat.pos_of_mem_divisors hq
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hq) (by exact_mod_cast hq0.ne'),
    Real.log_div (by exact_mod_cast hm.ne_zero) (by exact_mod_cast hq0.ne')]
  ring

theorem fmul_eq (T : ℝ) {k n : ℕ} (hk : 0 < k) :
    fmul T k n = Real.log T * diagonal k n - subtractor k n := by
  unfold fmul diagonal subtractor label
  simp only [Ident.kred_eq_one_iff hk]
  by_cases hd : k ∣ n
  · simp only [ite_eq_left hd,Nat.gcd_eq_left hd]
    ring
  · simp [hd]

theorem gamma_eq (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hnT : (n:ℝ) ≤ T) :
    gammaRow w T k n = offRow w T k n + Gam w T 1 * ((diagonal k n / n:ℝ):ℂ) := by
  have hX : T ≤ Xtr T := (Real.rpow_one T).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1:ℝ) ≤ 3/2))
  have hX0 := zero_lt_one.trans_le (hT.trans hX)
  have hdiag : diagonal k n = ∑ m ∈ Mrange (Xtr T), if m*k=n then d2 T m else 0 := by
    rw [D9.M3.sum_Mrange_eq (X:=Xtr T) hk hn (by linarith only [hnT,hX,hT]) (d2 T),diagonal]
    split_ifs
    · rw [d2,D9.M3.dco_eq_log hX0,sq]
      exact (Nat.cast_le.mpr (Nat.div_le_self n k)).trans (hnT.trans hX)
    · rfl
  rw [hdiag,Finset.sum_div,Complex.ofReal_sum,Finset.mul_sum,offRow,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with he
  · have hn' : (m:ℝ)*k=n := by exact_mod_cast he
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [hn', Real.sqrt_mul_self hn0.le,div_self hn0.ne',zero_add,mul_comm]
  · simp

theorem forward_eq (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hnT : (n:ℝ) ≤ T) (hs : Squarefree n) :
    forward w T k n =
      ((w.kap1*(T/(2*π)) * (subtractor k n / n):ℝ):ℂ) := by
  have hX : T ≤ Xtr T := (Real.rpow_one T).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1:ℝ) ≤ 3/2))
  have hX0 := zero_lt_one.trans_le (hT.trans hX)
  have hk0 : w.k 0 = ((w.kap1 / (2*π):ℝ):ℂ) := TMA.T12.k_zero w.toHeightWeight
  have he : (∑ m ∈ Mrange (Xtr T), if m*k ∣ n then d2 T m * Λ (n/(m*k)) else 0) =
      subtractor k n := by
    unfold subtractor
    by_cases hkn : k ∣ n
    · rw [ite_eq_left hkn]
      obtain ⟨n',rfl⟩ := hkn
      have hs' := hs.squarefree_of_dvd (dvd_mul_left n' k)
      rw [Nat.mul_div_cancel_left n' hk, ← convolution hs']
      have hmn (m : ℕ) (hm : m ∈ n'.divisors) : (m:ℝ) ≤ Xtr T := by
        have hm' : m ≤ k*n' := (Nat.divisor_le hm).trans (Nat.le_mul_of_pos_left n' hk)
        exact (Nat.cast_le.mpr hm').trans (hnT.trans hX)
      have hsub : n'.divisors ⊆ Mrange (Xtr T) := fun m hm =>
        D9.M3.mem_Mrange (Nat.pos_of_mem_divisors hm)
          (by linarith only [hmn m hm,hX0])
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [mul_comm m k, ite_eq_left (Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hm)),
          Nat.mul_div_mul_left n' m hk,d2,D9.M3.dco_eq_log hX0 (hmn m hm),sq]
      · intro m _ hm
        rw [ite_eq_right]
        intro hd
        apply hm
        rw [mul_comm m k] at hd
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hk hd,hs'.ne_zero⟩
    · rw [ite_eq_right hkn]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right]
      exact fun hd => hkn ((dvd_mul_left k m).trans hd)
  rw [forward,hk0,he]
  push_cast
  ring

theorem gamma_bound (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ‖Gam w T 1 - ((w.kap1*(T/(2*π))*Real.log T:ℝ):ℂ)‖ ≤ C*T := by
  obtain ⟨C,T₀,h⟩ := LowBand.Gam_one w
  let K := w.kap1/(2*π)*Real.log (2*π)
  refine ⟨|C|+|K|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_gt_atTop 0] with T h₀ hT
  have he : w.kap1*(T/(2*π))*Real.log T =
      w.kap1*T*Real.log (T/(2*π))/(2*π) + K*T := by
    rw [Real.log_div hT.ne' (by positivity)]
    unfold K
    ring
  rw [he, Complex.ofReal_add, ← sub_sub, add_mul]
  apply (norm_sub_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hT]
  exact add_le_add ((h T h₀).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hT.le)) le_rfl



theorem diagonal_sum {θ T N : ℝ} {r : ℕ} {b : ℕ → ℝ}
    (hN : 0 ≤ N) (hb : Outer θ N T b)
    {n : ℕ} (hn : 0 < n) (hnT : (n:ℝ) ≤ T) (hr : n.primeFactors.card ≤ r) :
    |∑ k ∈ Krange θ T, b k * diagonal k n| ≤ 2^r * N * Real.log T^2 := by
  let S := (Krange θ T).filter fun k => Squarefree k ∧ k ∣ n
  have hcard : (S.card:ℝ) ≤ 2^r := by
    have hsub : S ⊆ n.divisors.filter Squarefree := by
      intro k hk
      obtain ⟨_,hs,hd⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hs⟩
    exact_mod_cast (Finset.card_le_card hsub).trans ((Ident.card_sqfree_divisors_le hn.ne').trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
  have he : (∑ k ∈ Krange θ T, b k * diagonal k n) = ∑ k ∈ S,b k * diagonal k n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset ..) fun k hk hks => ?_
    by_cases hd : k ∣ n
    · rw [hb.sf k hk (fun hs => hks (Finset.mem_filter.mpr ⟨hk,hs,hd⟩)),zero_mul]
    · simp [diagonal,hd]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, N * Real.log T^2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk',_,hd⟩ := Finset.mem_filter.mp hk
      have hdiv : 0 < n/k := Nat.div_pos (Nat.le_of_dvd hn hd) (one_le_of_mem_Krange hk')
      have hlog := Real.log_le_log (by exact_mod_cast hdiv : (0:ℝ) < (n/k:ℕ))
        ((Nat.cast_le.mpr (Nat.div_le_self n k)).trans hnT)
      rw [diagonal,ite_eq_left hd,abs_mul,abs_of_nonneg (sq_nonneg (Real.log (n/k:ℕ)))]
      exact mul_le_mul (hb.bdd k hk') (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
        (sq_nonneg _) hN
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (2^r)]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem diagonal_bound {θ h T M N : ℝ} (hh : h < 1)
    (hT : 2 ≤ T) {r : ℕ} (hN : 0 ≤ N)
    {b a : ℕ → ℝ} (hb : Outer θ N T b) (ha : WPD.CondN h r M T a) :
    |lead θ h T b a diagonal| ≤ (|M| * Flat.Cflat * (2^r * N)) * Real.log T^2 := by
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT₀ := zero_lt_one.trans_le hT1
  have hkr {n : ℕ} (hn : n ∈ Krange h T) : (n:ℝ) ≤ T :=
    (le_of_mem_Krange hT₀.le hn).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 hh.le).trans_eq (Real.rpow_one T))
  have hF := Flat.flat_bound hT (Krange h T) a M
    (fun n hn => ⟨one_le_of_mem_Krange hn,hkr hn⟩) (fun n _ => ha.bdd n)
  unfold lead
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Krange h T, |a n|/n * (2^r * N * Real.log T^2) := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hz : a n=0
      · simp [hz]
      have he : (∑ k ∈ Krange θ T,b k * a n / n * diagonal k n) =
          a n / n * ∑ k ∈ Krange θ T,b k * diagonal k n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul,abs_div,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (diagonal_sum hN hb (one_le_of_mem_Krange hn) (hkr hn)
        (ha.supp n hz).2.2) (by positivity)
    _ ≤ |M| * Flat.Cflat * (2^r * N * Real.log T^2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by ring

theorem diagonal_identity (w : Weight) {θ h T : ℝ} (hh : h < 1)
    (hT : 1 ≤ T) {b a : ℕ → ℝ} (hs : ∀ n, a n ≠ 0 → Squarefree n) :
    rows θ h T b a (fun k n => gammaRow w T k n - offRow w T k n - forward w T k n) =
    ((w.kap1*(T/(2*π))*lead θ h T b a (fmul T):ℝ):ℂ) +
      (Gam w T 1 - ((w.kap1*(T/(2*π))*Real.log T:ℝ):ℂ)) * (lead θ h T b a diagonal:ℂ) := by
  have hT₀ := zero_lt_one.trans_le hT
  simp only [rows,lead,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
  by_cases hz : a n=0
  · simp [hz]
  have hk0 := one_le_of_mem_Krange hk
  have hn0 := one_le_of_mem_Krange hn
  have hnT : (n:ℝ) ≤ T := (le_of_mem_Krange hT₀.le hn).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hh.le).trans_eq (Real.rpow_one T))
  rw [gamma_eq w hT hk0 hn0 hnT,forward_eq w hT hk0 hn0 hnT (hs n hz),fmul_eq T hk0]
  push_cast
  ring

end Mixed979.Trace
end

/-
SPDX-License-Identifier: Apache-2.0
Second derivative trace for arbitrary bounded squarefree outer coefficients
and squarefree labels satisfying Distinct67.WPD.CondN. The integer-gap
reduction uses the argument from Knausgård STVA217, LongRed.Reduction.
-/

noncomputable section
open BHB BHB.Red LowBand Distinct67 Distinct67.WPD Filter Complex
open scoped ArithmeticFunction BigOperators Real
namespace Mixed979.Trace
open Mixed979.Poisson Mixed979.Principal
set_option maxHeartbeats 1050000

theorem gap (w : Weight) {h : ℝ} (hh₀ : 0 < h) (hh : h < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ n ∈ Krange h T, w.kappa * ((n:ℝ)+1) < T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hh)).eventually_gt_atTop (2*w.kappa)] with T hT hg n hn
  have hT₀ := zero_lt_one.trans_le hT
  have ht := Real.one_le_rpow hT hh₀.le
  have hp := le_of_mem_Krange hT₀.le hn
  have h₁ : w.kappa*((n:ℝ)+1) ≤ T^h*(2*w.kappa) := by
    linarith only [mul_le_mul_of_nonneg_left hp w.kappa_pos.le,
      mul_le_mul_of_nonneg_left ht w.kappa_pos.le]
  apply h₁.trans_lt ((mul_lt_mul_of_pos_left hg (Real.rpow_pos_of_pos hT₀ _)).trans_eq ?_)
  rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]

theorem lin_eq (w : Weight) {θ h T : ℝ} (hT : 0 < T) (b a : ℕ → ℝ) :
    rows θ h T b a (linRow w T) = total θ h T b a (packet w T) := by
  unfold total rows
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have he : linRow w T k n = ((1/(k:ℝ):ℝ):ℂ)*packet w T k n :=
    divisor_row w hT (one_le_of_mem_Krange hk) (one_le_of_mem_Krange hn)
  rw [he]
  push_cast
  ring

theorem rows_split (hRH : RiemannHypothesis) (w : Weight)
    {θ h T : ℝ} (hT : 1 ≤ T)
    (hg : ∀ n ∈ Krange h T, w.kappa * ((n:ℝ)+1) < T) (b a : ℕ → ℝ) :
    rows θ h T b a (zeroTrace w T) =
    rows θ h T b a (fun k n => poleRow w T k n + offRow w T k n) +
    rows θ h T b a (fun k n => gammaRow w T k n - offRow w T k n - forward w T k n) -
    rows θ h T b a (rawRow w T) := by
  simp only [rows,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
  have he := zero_rowG hRH w hT (one_le_of_mem_Krange hk) (one_le_of_mem_Krange hn) (hg n hn)
  linear_combination -((b k*a n:ℝ):ℂ) * he

theorem decomposition (hRH : RiemannHypothesis) (w : Weight)
    {θ h T : ℝ} (hh : h < 1) (hT : 2 ≤ T)
    (hg : ∀ n ∈ Krange h T, w.kappa * ((n:ℝ)+1) < T) (b a : ℕ → ℝ)
    (hs : ∀ n, a n ≠ 0 → Squarefree n) :
    zsum w.h T (Zero.tested θ h T b a (deriv (deriv riemannZeta))) -
      ((w.kap1*MM₂ T b a*TMA.Dsc T*Real.log T^2:ℝ):ℂ) =
    (zsum w.h T (Zero.tested θ h T b a (deriv (deriv riemannZeta))) -
      zsum w.h T (Zero.tested θ h T b a (D2tr (Xtr T)))) +
    rows θ h T b a (fun k n => poleRow w T k n + offRow w T k n) +
    (Gam w T 1 - ((w.kap1*(T/(2*π))*Real.log T:ℝ):ℂ)) * (lead θ h T b a diagonal:ℂ) -
    (rows θ h T b a (rawRow w T) - rows θ h T b a (linRow w T)) +
    (((w.kap1*(T/(2*π))*lead θ h T b a (fmul T):ℝ):ℂ) -
      total θ h T b a (packet w T) -
      ((w.kap1*MM₂ T b a*TMA.Dsc T*Real.log T^2:ℝ):ℂ)) := by
  have hT1 : 1 ≤ T := by linarith only [hT]
  have he : zsum w.h T (Zero.tested θ h T b a (D2tr (Xtr T))) =
      rows θ h T b a (zeroTrace w T) := trace_identityG hRH w hT θ h b a
  rw [he,rows_split hRH w hT1 hg,diagonal_identity w hh hT1 hs,lin_eq w
    (zero_lt_one.trans_le hT1)]
  ring

theorem bound (hRH : RiemannHypothesis) (w : Weight) {θ h : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < 1/2) (hh₀ : 0 < h) (hh : h < 1)
    {N M : ℝ} {r : ℕ} (hN : 0 ≤ N) (hM : 0 ≤ M) (b a : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, Outer θ N T (b T))
    (hz : ∀ᶠ T : ℝ in atTop, ∀ k, k ∉ Krange θ T → b T k=0)
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h r M T (a T))
    (hs : ∀ᶠ T : ℝ in atTop, ∀ n, a T n ≠ 0 → Squarefree n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      Summable (Zero.zeroTerm w T (Zero.tested θ h T (b T) (a T)
        (deriv (deriv riemannZeta)))) ∧
      ‖zsum w.h T (Zero.tested θ h T (b T) (a T) (deriv (deriv riemannZeta))) -
        ((w.kap1*MM₂ T (b T) (a T)*TMA.Dsc T*Real.log T^2:ℝ):ℂ)‖ ≤ K*T*Real.log T^2 := by
  have hb' : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ N := hb.mono fun _ h => h.bdd
  have ha' : ∀ᶠ T : ℝ in atTop, ∀ n ∈ Krange h T, |a T n| ≤ M := by
    filter_upwards [ha,eventually_gt_atTop 1] with T haT hT n hn
    exact abs_label_le hh hM hT haT n
  obtain ⟨A,hA,htr⟩ := Zero.replace hRH w hθ hh hM hN
  obtain ⟨B,hB,hoff⟩ := Mixed979.Off.bound w hθ₀ hθ hh₀ hh hM hN
  obtain ⟨C,hC,hgamma⟩ := gamma_bound w
  obtain ⟨D,hD,hne⟩ := rows_ne w hθ₀ hθ hh₀ hh hN hM b a hb' ha'
  obtain ⟨E,hE,hpr⟩ := combined hRH w hθ₀ hθ hh hN hM b a hb hz ha
  let V := |M| * Flat.Cflat * (2^r * N)
  have hflat : 0 ≤ Flat.Cflat := (Real.exp_pos _).le
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨A+B+C*V+D+E,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (Real.exp 1),hb,ha,ha',hs,
    gap w hh₀ hh,hoff,hgamma,hne,hpr] with T hT he hbT haT haT' hsT hg ho hga hn hp
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL2 : 1 ≤ Real.log T^2 := one_le_pow₀ hL
  obtain ⟨hzsum,hz⟩ := htr T hT (b T) (a T) hbT.bdd haT'
  refine ⟨hzsum,?_⟩
  rw [decomposition hRH w hh hT hg (b T) (a T) hsT]
  have ho' : ‖rows θ h T (b T) (a T) (fun k n => poleRow w T k n + offRow w T k n)‖ ≤
      B*T*Real.log T^2 := ho _ _ hbT.bdd haT'
  have hn' : ‖rows θ h T (b T) (a T) (rawRow w T) - rows θ h T (b T) (a T) (linRow w T)‖ ≤
      D*T := hn
  have hd : ‖Gam w T 1 - ((w.kap1*(T/(2*π))*Real.log T:ℝ):ℂ)‖ *
      ‖(lead θ h T (b T) (a T) diagonal:ℂ)‖ ≤ C*T*(V*Real.log T^2) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hga (diagonal_bound hh hT hN hbT haT) (abs_nonneg _) (by positivity)
  have hx := hz.trans (le_mul_of_one_le_right (by positivity) hL2)
  have hy := hn'.trans (le_mul_of_one_le_right (by positivity) hL2)
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_sub_le ..).trans
    (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add hx ho')) ((norm_mul ..).le.trans hd))) hy)) hp).trans
  exact le_of_eq (by ring)

end Mixed979.Trace
end

/-
SPDX-License-Identifier: Apache-2.0
Complete second-order mixed moment over the critical zeros, conditional
only on the separate arithmetic Mertens evaluation.
-/

noncomputable section
namespace Mixed979
open BHB BHB.Red Distinct67 Distinct67.WPD Distinct67.MarkedMixed
open Filter Complex
open scoped ArithmeticFunction BigOperators Real
set_option maxHeartbeats 850000

theorem mol₂_eq (P : Polynomial ℝ) (r : ℕ) {θ T : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1/2) (hT : 1 < T) (s : ℂ) :
    mol₂ P r θ T s = Zero.poly θ T (molCoef₂ P r θ T) s := by
  by_cases hr : r=0
  · rw [mol₂,ite_eq_left hr]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [molCoef₂,ite_eq_left hr,mul_one]
    have he := WPD.Asm.molCoef_eq_b P hθ hθ' hT hk
    unfold WPD.molCoef at he
    rw [he]
    rfl
  · rw [mol₂,ite_eq_right hr,markedBmol,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp [molCoef₂,hr,markedMolCoef]

theorem mol_outer (P : Polynomial ℝ) (r : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ T : ℝ in atTop, Principal.Outer θ N T (molCoef₂ P r θ T) := by
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc (0:ℝ) 1))
  refine ⟨|N|,abs_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hsf (k : ℕ) (hk : ¬ Squarefree k) : molCoef₂ P r θ T k = 0 := by
    simp [molCoef₂,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
  refine ⟨fun k hk => ?_,fun k _ => hsf k⟩
  by_cases hs : Squarefree k
  · obtain ⟨hu0,huθ⟩ := WPD.Asm.un_mem hθ hT hk
    have hμ : |(ArithmeticFunction.moebius k:ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
    have hp : |Ptilde P θ (un T k)| ≤ |N| := by
      rw [Ptilde,ite_eq_left ⟨hu0,huθ⟩,← Real.norm_eq_abs]
      exact (hN _ ⟨sub_nonneg.mpr ((div_le_one hθ).mpr huθ),
        sub_le_self _ (div_nonneg hu0 hθ.le)⟩).trans (le_abs_self _)
    have hm : |if r=0 then (1:ℝ) else ∑ p ∈ k.primeFactors, (un T p)^r| ≤ 1 := by
      split_ifs with hr
      · simp
      have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) θ) :
          |(Polynomial.X ^ r : Polynomial ℝ).eval t| ≤ 1*t := by
        rw [Polynomial.eval_pow,Polynomial.eval_X,one_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
        simpa only [pow_one] using pow_le_pow_of_le_one ht.1
          (ht.2.trans (by linarith only [hθ'])) (show 1 ≤ r by omega)
      have he := abs_sum_kappa_le hθ hT hd hk hs
      simp only [Polynomial.eval_pow,Polynomial.eval_X,one_mul] at he
      exact he.trans (by linarith only [hθ'])
    rw [molCoef₂,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hμ hp (abs_nonneg _) zero_le_one) hm (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [hsf k hs,abs_zero]
    positivity

theorem mol_support (P : Polynomial ℝ) (r : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop, ∀ k, k ∉ Krange θ T → molCoef₂ P r θ T k=0 := by
  filter_upwards [eventually_gt_atTop 1] with T hT k hk
  have he := WPD.Asm.molCoef_eq_zero P hθ hT hk
  unfold WPD.molCoef at he
  rw [molCoef₂,he,zero_mul]

theorem xpoly_eq {h M T : ℝ} {R : ℕ} {a : ℕ → ℝ}
    (ha : WPD.CondN h R M T a) (s : ℂ) : WPD.Xpoly a s = Zero.poly h T a s := by
  apply XuAux.Xpoly_eq_sum
  intro n hn
  obtain ⟨h1,h2,_⟩ := ha.supp n hn
  exact Finset.mem_Icc.mpr ⟨h1,Nat.le_floor h2⟩

theorem norm_to_normalized {T A K ε : ℝ} {z : ℂ}
    (hT : 1 < T) (he : K*T ≤ ε*TMA.Dsc T)
    (hz : ‖z - ((A*Real.log T^2:ℝ):ℂ)‖ ≤ K*T*Real.log T^2) :
    ‖z / (Real.log T:ℂ)^2 - (A:ℂ)‖ ≤ ε*TMA.Dsc T := by
  have hL := Real.log_pos hT
  have hL' : (Real.log T:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hsub : z / (Real.log T:ℂ)^2 - (A:ℂ) =
      (z - ((A*Real.log T^2:ℝ):ℂ))/(Real.log T:ℂ)^2 := by
    push_cast
    field_simp
  rw [hsub,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hL,div_le_iff₀ (by positivity)]
  exact hz.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem T_le_Dsc (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, K*T ≤ ε*TMA.Dsc T := by
  filter_upwards [eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop (K*(2*π)/ε)] with T hT hL
  have hc : K ≤ ε*Real.log T/(2*π) := by
    rw [le_div_iff₀ (by positivity),mul_comm ε]
    exact (div_le_iff₀ hε).mp hL
  exact (mul_le_mul_of_nonneg_right hc hT.le).trans_eq (by unfold TMA.Dsc; ring)

theorem trace₂ : TraceTarget := by
  intro hRH w P r _hP _hr θ h hθ hθ' hh hh' R M hM a ha hs ε hε
  obtain ⟨N,hN,hb⟩ := mol_outer P r hθ hθ'
  let b := molCoef₂ P r θ
  obtain ⟨K,_,hmain⟩ := Trace.bound hRH w hθ hθ' hh hh' hN hM b a hb (mol_support P r hθ) ha hs
  filter_upwards [eventually_gt_atTop 1,T_le_Dsc K hε,ha,hmain] with T hT he haT ⟨hz,hbnd⟩
  let F := Zero.tested θ h T (b T) (a T) (deriv (deriv riemannZeta))
  refine ⟨zsum w.h T F / (Real.log T:ℂ)^2,?_,norm_to_normalized hT he hbnd⟩
  have hsum : HasSum (Zero.zeroTerm w T F) (zsum w.h T F) := hz.hasSum
  refine (hsum.div_const ((Real.log T:ℂ)^2)).congr_fun fun ρ => ?_
  rw [detector₂,mol₂_eq P r hθ hθ' hT,xpoly_eq haT]
  simp only [Zero.zeroTerm,F,Zero.tested,b,TMA.cw,starRingEnd_apply]
  push_cast
  ring

theorem xu_mixed₂ : MertensTarget → XuTarget := Approx.xu_of_trace trace₂

end Mixed979
end
