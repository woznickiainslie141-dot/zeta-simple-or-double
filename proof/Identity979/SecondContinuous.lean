/- Extends the one-derivative evaluation by Kristian Muri Knausgård,
   STVA217, to both derivative orders. Includes adapted proofs of simplex,
   polarization and integration lemmas. See NOTICE for upstream locations.
   SPDX-License-Identifier: Apache-2.0 -/
import Identity979.Second

noncomputable section
namespace Mixed979
open Distinct67 Distinct67.WPD Distinct67.WPD.DeltaAux Distinct67.BCont Distinct67.MarkedMixed
open MeasureTheory Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

def taperC (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) (s : ℝ) :=
  f1GC P (Polynomial.X ^ r) θ s

theorem taperMoment_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ)
    (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    taperMoment P θ r s = taperC P θ r s := by
  rw [taperC, ← f1G_eq_f1GC hP hθ hs]
  simp only [taperMoment, f1G, Polynomial.eval_pow, Polynomial.eval_X]

def partC (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) (s y V U w : ℝ) : ℝ :=
  let D := PtC P θ s * (y^2 - 2*y^3/3 + 2*y*V - U - 1/3)
    + (y^2 - 1) * taperC P θ 0 s
  if r = 0 then D else
    w * D + (y^2 - 1) * taperC P θ r s
      + ((r : ℝ) - 1) / ((r : ℝ) + 1) * taperC P θ (r+1) s
      - ((r : ℝ) - 1) / (3 * ((r : ℝ) + 2)) * taperC P θ (r+2) s

def Dd₂C (P : Polynomial ℝ) (r : ℕ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    partC P θ r (∑ i ∈ S, u i) (∑ i ∈ Sᶜ, u i) (∑ i ∈ Sᶜ, u i ^ 2)
      (∑ i ∈ Sᶜ, u i ^ 3) (∑ i ∈ S, u i ^ r)


theorem Dd₂_eq_Dd₂C {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d c : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) : Dd₂ P c θ d u = Dd₂C P c θ d u := by
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  simp only [part₂, partC, Ptilde_eqOn hP hθ (Set.mem_Ici.mpr hs), taperMoment_eq hP hθ _ hs]
  rfl

theorem Dd₂C_continuousAt (P : Polynomial ℝ) (c d : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u₀ : Fin d → ℝ) :
    ContinuousAt (fun p : ℝ × (Fin d → ℝ) => Dd₂C P c p.1 d p.2) (θ₀, u₀) := by
  unfold Dd₂C
  refine tendsto_finsetSum _ fun S _ => ?_
  have hs : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ S, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hc2 : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
  have hpair : Continuous (fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i)) := continuous_fst.prodMk hs
  have h1 : ContinuousAt (fun p : ℝ × (Fin d → ℝ) => PtC P p.1 (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun r : ℝ × ℝ => PtC P r.1 r.2) (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (PtC_continuousAt P hθ₀.ne') hpair.continuousAt

  have hc3 : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ Sᶜ, p.2 i ^ 3 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 3
  have hmark : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i ∈ S, p.2 i ^ c :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow c
  have ht (r : ℕ) : ContinuousAt (fun p : ℝ × (Fin d → ℝ) =>
      taperC P p.1 r (∑ i ∈ S, p.2 i)) (θ₀, u₀) :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => f1GC P (Polynomial.X ^ r) q.1 q.2)
      (f := fun p : ℝ × (Fin d → ℝ) => (p.1, ∑ i ∈ S, p.2 i))
      (f1GC_continuousAt P (Polynomial.X ^ r) hθ₀) hpair.continuousAt
  have ha : Continuous fun p : ℝ × (Fin d → ℝ) =>
      (∑ i ∈ Sᶜ, p.2 i)^2 - 2*(∑ i ∈ Sᶜ, p.2 i)^3/3
        + 2*(∑ i ∈ Sᶜ, p.2 i)*(∑ i ∈ Sᶜ, p.2 i ^ 2) - (∑ i ∈ Sᶜ, p.2 i ^ 3) - 1/3 :=
    (((((hc.pow 2).sub ((continuous_const.mul (hc.pow 3)).div_const 3)).add
      ((continuous_const.mul hc).mul hc2)).sub hc3).sub continuous_const)
  have hD := (h1.mul ha.continuousAt).add
    (((hc.pow 2).sub (show Continuous (fun _ : ℝ × (Fin d → ℝ) => (1:ℝ)) from continuous_const)).continuousAt.mul (ht 0))
  by_cases hr : c = 0
  · simp only [partC, if_pos hr]
    exact continuousAt_const.mul hD
  · simp only [partC, if_neg hr]
    exact continuousAt_const.mul
      ((((hmark.continuousAt.mul hD).add (((hc.pow 2).sub continuous_const).continuousAt.mul (ht c))).add
        (continuousAt_const.mul (ht (c+1)))).sub (continuousAt_const.mul (ht (c+2))))
theorem Dd₂C_continuous (P : Polynomial ℝ) (c : ℕ) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) : Continuous (Dd₂C P c θ d) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact ContinuousAt.comp (g := fun p : ℝ × (Fin d → ℝ) => Dd₂C P c p.1 d p.2)
    (f := fun v : Fin d → ℝ => (θ, v))
    (Dd₂C_continuousAt P c d hθ u) (continuous_const.prodMk continuous_id).continuousAt
theorem integral_Dd₂C_continuousAt (P : Polynomial ℝ) (c : ℕ) {K : Kern} (hK : K.Regular) (r : ℕ)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * Dd₂C P c q.1 r (q.2 • w))
      (θ₀, ψ₀) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  set R' := max R 0
  set B : Set (Fin r → ℝ) := Set.Icc 0 (fun _ => R')
  have hcomp : IsCompact (Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R')) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun p : ℝ × (Fin r → ℝ) => Dd₂C P c p.1 r p.2)
    (fun p hp => (Dd₂C_continuousAt P c r (lt_of_lt_of_le (by linarith) hp.1.1) p.2).continuousWithinAt)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM0 : 0 ≤ M := by
    have hmem : ((θ₀, 0) : ℝ × (Fin r → ℝ)) ∈
        Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (0 : Fin r → ℝ) (fun _ => 2 * ψ₀ * R') :=
      ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, fun _ => by positivity⟩⟩
    exact (norm_nonneg _).trans (hM _ hmem)
  have hnhds : Set.Icc (θ₀ / 2) (2 * θ₀) ×ˢ Set.Icc (ψ₀ / 2) (2 * ψ₀) ∈ 𝓝 (θ₀, ψ₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  refine continuousAt_of_dominated (bound := B.indicator fun _ => C * M) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with q hq
    have hq1 : 0 < q.1 := lt_of_lt_of_le (by linarith) hq.1.1
    exact ((hK.reg r).meas.mul ((Dd₂C_continuous P c hq1 r).comp (continuous_const_smul q.2)).measurable).aestronglyMeasurable
  · filter_upwards [hnhds] with q hq
    refine Eventually.of_forall fun w => ?_
    by_cases hw : K.f r w = 0
    · rw [hw, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hC0 hM0) w
    · have hwR := hR w hw
      have hwB : w ∈ B := ⟨fun i => (hwR i).1, fun i => (hwR i).2.trans (le_max_left _ _)⟩
      rw [Set.indicator_of_mem hwB, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul (hC w) (hM (q.1, q.2 • w) ⟨hq.1, ⟨fun i => ?_, fun i => ?_⟩⟩) (norm_nonneg _) hC0
      · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by linarith [hq.2.1]) (hwR i).1
      · simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : w i ≤ R' := (hwR i).2.trans (le_max_left _ _)
        exact mul_le_mul hq.2.2 h1 (hwR i).1 (by linarith [hq.2.1])
  · exact ((integrableOn_const (μ := volume) (s := B) (C := C * M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc).restrict
  · refine Eventually.of_forall fun w => continuousAt_const.mul ?_
    exact ContinuousAt.comp (g := fun p : ℝ × (Fin r → ℝ) => Dd₂C P c p.1 r p.2)
      (f := fun q : ℝ × ℝ => (q.1, q.2 • w)) (Dd₂C_continuousAt P c r hθ₀ (ψ₀ • w))
      (continuous_fst.prodMk (continuous_snd.smul continuous_const)).continuousAt
theorem Delta₂_continuousAt {P : Polynomial ℝ} {c : ℕ} (hP0 : P.eval 0 = 0) {K : Kern} (hK : K.Regular)
    {θ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ₀) (hψ₀ : 0 < ψ₀) :
    ContinuousAt (fun q : ℝ × ℝ => Delta₂ P c q.1 q.2 K) (θ₀, ψ₀) := by
  obtain ⟨N, hN⟩ := hK.deg
  have hopen : {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∈ 𝓝 (θ₀, ψ₀) :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds
      ⟨hθ₀, hψ₀⟩
  have heq : (fun q : ℝ × ℝ => ∑ r ∈ Finset.range (N + 1), (r.factorial : ℝ)⁻¹ *
        ∫ w in Set.Ici (0 : Fin r → ℝ), K.f r w * Dd₂C P c q.1 r (q.2 • w)) =ᶠ[𝓝 (θ₀, ψ₀)]
      fun q : ℝ × ℝ => Delta₂ P c q.1 q.2 K := by
    filter_upwards [hopen] with q hq
    unfold Delta₂
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_dilate_Ici K hq.2 r]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun w hw => ?_
      have hw' : ∀ i, 0 ≤ (q.2 • w) i := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hq.2.le (hw i)
      rw [Dd₂_eq_Dd₂C hP0 hq.1 hw']
    · intro r hr
      have hr' : N < r := by simp at hr; omega
      have : ∀ u, (K.dilate q.2).f r u = 0 := fun u => by simp [Kern.dilate, hN r hr']
      simp [this]
  refine ContinuousAt.congr ?_ heq
  exact tendsto_finsetSum _ fun r _ => continuousAt_const.mul (integral_Dd₂C_continuousAt P c hK r hθ₀ hψ₀)
theorem Dd₂_continuousOn {P : Polynomial ℝ} {c : ℕ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    ContinuousOn (Dd₂ P c θ d) (Set.Ici 0) :=
  (Dd₂C_continuous P c hθ d).continuousOn.congr fun _ hu =>
    Dd₂_eq_Dd₂C hP0 hθ hu

end Mixed979
end
