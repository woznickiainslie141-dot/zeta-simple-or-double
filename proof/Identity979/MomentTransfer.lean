import Identity979.SecondContinuous
import MixedSpec
/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Mixed979
open MeasureTheory Filter Complex Matrix Distinct67
open scoped BigOperators Real ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

theorem integrableOn_dilate_mul_Dd₂ {P : Polynomial ℝ} {b : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ)
    {ψ : ℝ} (hψ : 0 < ψ) {K : Kern} (hK : K.Regular) (r : ℕ) :
    IntegrableOn (fun u => (K.dilate ψ).f r u * Dd₂ P b θ r u) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  have hD := Dd₂_continuousOn (c := b) hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => ψ * R)).exists_bound_of_continuousOn
    (hD.mono Set.Icc_subset_Ici_self)
  have hmeasK : Measurable fun u : Fin r → ℝ => (K.dilate ψ).f r u :=
    measurable_const.mul ((hK.reg r).meas.comp (Measurable.of_eval fun i => by fun_prop))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrableOn_Ici_of_bdd (C := |ψ⁻¹ ^ r| * C * M) (R := ψ * R)
    (hmeasK.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) ?_ ?_
  · intro x hx
    have hxB : x ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => ψ * R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    have h1 := hM x hxB
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul]
    simp only [Kern.dilate, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) h1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hC0)
  · intro x hx i
    have h1 : K.f r (fun i => x i / ψ) ≠ 0 := fun h => hx (by simp [Kern.dilate, h])
    obtain ⟨h2, h3⟩ := hR _ h1 i
    have e : x i = ψ * (x i / ψ) := by field_simp
    rw [e]
    exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩
theorem summable_Delta₂_term (P : Polynomial ℝ) (b : ℕ) (θ ψ : ℝ) {K : Kern} (hK : K.Regular) :
    Summable fun r : ℕ => (r.factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * Dd₂ P b θ r u := by
  obtain ⟨N, hN⟩ := hK.deg
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun r hr => ?_
  have : ∀ u, (K.dilate ψ).f r u = 0 := fun u => by
    simp [Kern.dilate, hN r (by simp at hr; omega)]
  simp [this]
theorem Delta₂_add_kern {P : Polynomial ℝ} {b : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {K K' : Kern} (hK : K.Regular) (hK' : K'.Regular) :
    Delta₂ P b θ ψ (K + K') =
      Delta₂ P b θ ψ K + Delta₂ P b θ ψ K' := by
  unfold Delta₂
  rw [← (summable_Delta₂_term P b θ ψ hK).tsum_add (summable_Delta₂_term P b θ ψ hK')]
  congr 1; ext r
  rw [Kern.dilate_add, ← mul_add, ← integral_add (integrableOn_dilate_mul_Dd₂ hP0 hθ hψ hK r)
    (integrableOn_dilate_mul_Dd₂ hP0 hθ hψ hK' r)]
  congr 2; ext u; simp only [Kern.add_f]; ring
theorem Delta₂_smul_kern (P : Polynomial ℝ) (b : ℕ) (θ ψ c : ℝ) (K : Kern) :
    Delta₂ P b θ ψ (c • K) = c * Delta₂ P b θ ψ K := by
  unfold Delta₂
  rw [← tsum_mul_left]
  congr 1; ext r
  rw [Kern.dilate_smul]
  simp only [Kern.smul_f, mul_assoc]
  rw [integral_const_mul]; ring
theorem Delta₂_zero_kern (P : Polynomial ℝ) (b : ℕ) (θ ψ : ℝ) :
    Delta₂ P b θ ψ 0 = 0 := by
  have := Delta₂_smul_kern P b θ ψ 0 0
  rwa [zero_smul, zero_mul] at this
theorem Delta₂_sum_kern {P : Polynomial ℝ} {b : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    Delta₂ P b θ ψ (∑ i ∈ s, K i) = ∑ i ∈ s, Delta₂ P b θ ψ (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Delta₂_zero_kern P b θ ψ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (K i).Regular := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Delta₂_add_kern hP0 hθ hψ (hK a (Finset.mem_insert_self a s)) (Kern.Regular.sum s K hs), ih hs]
theorem re_test_mul_star_lpEval {nL : ℕ} (L : Fin nL → Letter)
    (D : ℂ) (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    (D * star (lpEval L ψ T s p)).re =
      ∑ m ∈ p.support, p.coeff m *
        (D * star ((monoWord L m).eval ψ T s)).re := by
  rw [lpEval_eq_sum, star_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have : D *
        (((p.coeff m : ℝ) : ℂ) * star ((monoWord L m).eval ψ T s)) =
      ((p.coeff m : ℝ) : ℂ) *
        (D * star ((monoWord L m).eval ψ T s)) := by ring
  rw [this, Complex.re_ofReal_mul]

/-- Mixed moment on a word. All testing parameters are fixed here. -/
def WordMoment (P : Polynomial ℝ) (b : ℕ) (θ ψ : ℝ) (w : BHB.Weight) : Prop :=
  ∀ A : Word, A.Regular → A.len ≤ 1 →
    MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P b θ T z * star (A.eval ψ T z)).re)
      (Delta₂ P b θ ψ A.kern)

theorem poly_mixed {nL : ℕ} (L : Fin nL → Letter) {w : BHB.Weight}
    {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ ψ : ℝ}
    (hθ : 0 < θ) (hψ : 0 < ψ) (hL : ∀ i, (L i).Regular)
    (I : WordMoment P b θ ψ w)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P b θ T z * star (lpEval L ψ T z p)).re)
      (Delta₂ P b θ ψ (lpKern L p)) := by
  have hreg : ∀ m, ((monoWord L m).kern).Regular := fun m => Word.kern_regular (monoWord_regular L hL m)
  rw [lpKern_eq_sum, Delta₂_sum_kern hP hθ hψ _ _ (fun m _ => (hreg m).smul _)]
  simp only [Delta₂_smul_kern]
  refine MomentLimit.congr (fun T z => (re_test_mul_star_lpEval L (detector₂ P b θ T z) ψ T z p).symm) ?_
  refine MomentLimit.sum _ fun m hm => MomentLimit.const_mul _ ?_
  refine I _ (monoWord_regular L hL m) ?_
  rw [monoWord_len]
  exact hp m hm
end Mixed979
end

/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section
namespace Mixed979
open MeasureTheory Filter Topology Distinct67 Distinct67.WPD Distinct67.WPD.DeltaAux Distinct67.BCont
set_option maxHeartbeats 1500000

theorem word_mixed (X : XuTarget) (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P : Polynomial ℝ) (b : ℕ) (hP : P.eval 0 = 0) (hb : b = 0 ∨ 2 ≤ b)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P b θ T z * star (detector₂ P b θ T z)).re) D_GG)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector₂ P b θ T z * star (A.eval ψ T z)).re)
      (Delta₂ P b θ ψ A.kern) := by
  set R := WPB.wordDeg A
  have hreg := WPB.word_kern_dilate_regular ψ hψ A hA
  have hterm : ∀ r ∈ Finset.range (R + 1), MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P b θ T z * star (Distinct67.WPD.Xpoly (Distinct67.WPD.kernCoef r ((A.kern.dilate ψ).f r) T) z)).re)
      ((r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd₂ P b θ r u) := by
    intro r _

    refine X hRH w P b hP hb hθ hθ' hψ hψ1 D_GG hGram r _ (hreg.reg r) (hreg.symm r)
      fun u hu => ?_
    have h1 := WPB.word_kern_lenLE ψ hψ A hA r u hu
    have h2 : ψ * A.len ≤ ψ := by nlinarith
    linarith
  have hk := sharp_hasKernel hψ hψ1.le A hA hlA
  have hlen : (sharpPoly ψ A).len < 1 := by
    show ψ * A.len < 1
    nlinarith
  have hsq := mean_value_b hRH w.toHeightWeight (sharpPoly ψ A) (sharpPoly ψ A) 0 0 R R hk hk
    Kern.regular_zero Kern.regular_zero hlen hlen
  rw [pairing_zero_left] at hsq
  have hsharp := cross_zero w.toHeightWeight hGram hsq
  have hsum := (MomentLimit.sum (Finset.range (R + 1)) hterm).add hsharp
  have hDelta : Delta₂ P b θ ψ A.kern = (∑ r ∈ Finset.range (R + 1),
      (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd₂ P b θ r u) + 0 := by
    rw [add_zero]
    unfold Delta₂
    refine tsum_eq_sum fun r hr => ?_
    have hr' : R < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [WPB.word_kern_deg ψ A r hr']
  rw [hDelta]
  refine momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [eval_decomp hT hψ A hA z, star_add, star_sum, mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum]
  try rfl

end Mixed979
end
