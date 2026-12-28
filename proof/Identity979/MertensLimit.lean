/- Extension of the Mertens argument in the STVA217 proof by
   Kristian Muri Knausgård. The new functional is dimensionless, with a
   positive prime mark, the forward-prime correction and up to three
   additional coordinates. See NOTICE. SPDX-License-Identifier: Apache-2.0 -/
import Identity979.MertensPush
import Identity979.MertensFinite
import Identity979.SecondContinuous

noncomputable section
namespace Mixed979.Mertens
open MeasureTheory Filter Topology
open scoped BigOperators Real
open Distinct67 Distinct67.WPD Distinct67.WPD.MMAux Distinct67.WPB.MB
open Distinct67.MarkedMixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


open Set Distinct67.WPF

def ray (P : Polynomial ℝ) (b : ℕ) (θ s y w : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  density b r w t * (Pc P θ (s+t) * row2 y t (r+1))

theorem row2_cont (y : ℝ) (r : ℕ) : Continuous (fun v => row2 y v r) := by
  rcases r with _ | _ | _ | _ | r <;> simp only [row2] <;> fun_prop

theorem ray_integrable {P : Polynomial ℝ} (hP : P.eval 0 = 0)
    {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (b : ℕ) (y w : ℝ) (r : ℕ) :
    IntegrableOn (ray P b θ s y w r) (Ici 0) := by
  refine rayIntegrable (G := ray P b θ s y w r) (R := θ) ((density_cont b r w).mul
    (((Pc_continuous P θ).comp (continuous_const.add continuous_id)).mul (row2_cont y (r+1)))) ?_
  intro t ht
  simp [ray, Pc_eq_zero hP hθ (show θ ≤ s+t by linarith)]

theorem jr_ici (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P b θ r u = ∫ v in Ici (0 : Fin r → ℝ), Hr P b θ r u v := by
  unfold Jr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : Fin r → ℝ))]
  · refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    rw [Finset.prod_eq_one (fun i _ => ind_of_nonneg (show 0 ≤ v i from hv i)), one_mul]
  · intro v hv
    have h : ¬ ∀ i, 0 ≤ v i := fun h => hv (show (0 : Fin r → ℝ) ≤ v from h)
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_neg hi), zero_mul]

theorem jr_succ {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (r : ℕ) {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Jr P b θ (r+1) u = ∑ S : Finset (Fin d), (-1 : ℝ)^S.card *
      ∫ t in Ici (0:ℝ), ray P b θ (∑ i ∈ S, u i) (∑ i ∈ Sᶜ, u i) (∑ i ∈ S, u i^b) r t := by
  let Y (S : Finset (Fin d)) := ∑ i ∈ Sᶜ, u i
  let F (S : Finset (Fin d)) (t : ℝ) := Pc P θ ((∑ i ∈ S, u i) + t) * row2 (Y S) t (r+1)
  have hF (S) : Continuous (F S) :=
    ((Pc_continuous P θ).comp (continuous_const.add continuous_id)).mul (row2_cont _ _)
  have hz (S) (t) (ht : θ ≤ t) : F S t = 0 := by
    have hps : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    simp only [F, Pc_eq_zero hP hθ (show θ ≤ (∑ i ∈ S, u i)+t by linarith), zero_mul]
  let G (S : Finset (Fin d)) (v : Fin (r+1) → ℝ) :=
      (if b = 0 then 1 else (∑ i ∈ S, u i^b) + ∑ j, v j^b) * F S (∑ j, v j)
  have hi (S) : IntegrableOn (G S) (Ici 0) := by
    apply boxIntegrable (G := G S) (R := θ) ((weight_cont b _).mul ((hF S).comp (by fun_prop)))
    intro v _ hv
    simp only [G, hz _ _ hv, mul_zero]
  have hH : Hr P b θ (r+1) u =
      fun v => ∑ S : Finset (Fin d), (-1 : ℝ)^S.card * G S v := by
    funext v
    simp only [Hr, weight, G, F, Y, psi₂, region, Nat.succ_ne_zero, if_false, add_zero, mul_assoc]
  rw [jr_ici, hH, integral_finsetSum _ (fun S _ => (hi S).const_mul _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul]
  exact congrArg ((-1:ℝ)^S.card * ·) (push b r (∑ i ∈ S, u i^b) (hF S) hθ (hz S))

def sumY (y t : ℝ) (b : ℕ) : ℝ :=
  (y^2-1) * t^b + ((b:ℝ)-1)/((b:ℝ)+1) * t^(b+1)
    - ((b:ℝ)-1)/(3*((b:ℝ)+2)) * t^(b+2)

theorem density_eq (w y t : ℝ) (b : ℕ) :
    density b 0 w t * row2 y t 1 + 1/2 * (density b 1 w t * row2 y t 2)
        + 1/6 * (density b 2 w t * row2 y t 3) =
      if b = 0 then y^2-1 else w * (y^2-1) + sumY y t b := by
  by_cases h : b = 0
  · simp only [if_pos h, density]
    rw [← (total_unmarked y t).2]
    norm_num
    <;> ring
  · rw [if_neg h, sumY, ← (total_marked y t b).2]
    rw [show w*(y^2-1) = w * (row2 y t 1 + t/2 * row2 y t 2 + t^2/12 * row2 y t 3) from
      congrArg (w * ·) (total_unmarked y t).2.symm]
    simp only [density, if_neg h, Nat.factorial_succ, Nat.add_zero, pow_zero, Nat.factorial_zero]
    push_cast
    have hf : (b.factorial:ℝ) ≠ 0 := by positivity
    have hb : (b:ℝ)+1 ≠ 0 := by positivity
    have hb' : (b:ℝ)+2 ≠ 0 := by positivity
    field_simp
    <;> ring

def sumRay (P : Polynomial ℝ) (b : ℕ) (θ s y w t : ℝ) : ℝ :=
  ray P b θ s y w 0 t + 1/2 * ray P b θ s y w 1 t + 1/6 * ray P b θ s y w 2 t

theorem sumRay_eq (P : Polynomial ℝ) (b : ℕ) (θ s y w t : ℝ) :
    sumRay P b θ s y w t =
    (if b = 0 then y^2-1 else w * (y^2-1) + sumY y t b) * Pc P θ (s+t) := by
  rw [← density_eq]
  unfold sumRay ray
  ring

theorem intSumRay {P : Polynomial ℝ} (hP : P.eval 0 = 0)
    {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (b : ℕ) (y w : ℝ) :
    (∫ t in Ici (0:ℝ), ray P b θ s y w 0 t) +
     1/2 * (∫ t in Ici (0:ℝ), ray P b θ s y w 1 t) +
     1/6 * (∫ t in Ici (0:ℝ), ray P b θ s y w 2 t) =
    if b = 0 then (y^2-1)*taperMoment P θ 0 s else
      w*(y^2-1)*taperMoment P θ 0 s + (y^2-1)*taperMoment P θ b s +
      ((b:ℝ)-1)/((b:ℝ)+1)*taperMoment P θ (b+1) s -
      ((b:ℝ)-1)/(3*((b:ℝ)+2))*taperMoment P θ (b+2) s := by
  let F (k : ℕ) (t : ℝ) := t^k * Pc P θ (s+t)
  have hf (k) : IntegrableOn (F k) (Ici 0) := by
    refine rayIntegrable (G := F k) (R := θ) ((continuous_id.pow k).mul
      ((Pc_continuous P θ).comp (continuous_const.add continuous_id))) ?_
    intro t ht
    simp [F, Pc_eq_zero hP hθ (show θ ≤ s+t by linarith)]
  have he (k) : (∫ t in Ici (0:ℝ), F k t) = taperMoment P θ k s := by
    rw [integral_Ici_eq_integral_Ioi, taperMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Pc_eq hP hθ (add_nonneg hs (mem_Ioi.mp ht).le)]
  have hr := ray_integrable hP hθ hs b y w
  have h01 : IntegrableOn (fun t => ray P b θ s y w 0 t + 1/2 * ray P b θ s y w 1 t)
      (Ici 0) := (hr 0).add ((hr 1).const_mul (1/2:ℝ))
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hr 0) ((hr 1).const_mul _),
      ← integral_add h01 ((hr 2).const_mul _)]
  change (∫ t in Ici (0:ℝ), sumRay P b θ s y w t) = _
  by_cases hb : b = 0
  · rw [if_pos hb, ← he, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    simp only [sumRay_eq, hb, if_true, F, pow_zero, one_mul]
  · rw [if_neg hb]
    have hx : sumRay P b θ s y w = fun t =>
        w*(y^2-1)*F 0 t + (y^2-1)*F b t +
        ((b:ℝ)-1)/((b:ℝ)+1)*F (b+1) t -
        ((b:ℝ)-1)/(3*((b:ℝ)+2))*F (b+2) t := by
      funext t
      rw [sumRay_eq, if_neg hb, sumY]
      dsimp only [F]
      ring
    have h01' : IntegrableOn (fun t => w*(y^2-1)*F 0 t + (y^2-1)*F b t) (Ici 0) :=
      ((hf 0).const_mul (w*(y^2-1))).add ((hf b).const_mul (y^2-1))
    have h02 : IntegrableOn (fun t => w*(y^2-1)*F 0 t + (y^2-1)*F b t +
        ((b:ℝ)-1)/((b:ℝ)+1)*F (b+1) t) (Ici 0) :=
      h01'.add ((hf (b+1)).const_mul (((b:ℝ)-1)/((b:ℝ)+1)))
    rw [hx, integral_sub h02 ((hf (b+2)).const_mul _),
      integral_add h01' ((hf (b+1)).const_mul _),
      integral_add ((hf 0).const_mul _) ((hf b).const_mul _)]
    simp only [integral_const_mul, he]

theorem Jr_zero (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P b θ 0 u = Hr P b θ 0 u 0 := by
  rw [Jr, integral_fin0]
  simp

theorem J_identity_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Jr P b θ 0 u + Jr P b θ 1 u + 1/2 * Jr P b θ 2 u + 1/6 * Jr P b θ 3 u =
      Dd₂ P b θ d u := by
  rw [Jr_zero, jr_succ hP hθ 0 hu, jr_succ hP hθ 1 hu, jr_succ hP hθ 2 hu, Hr, Dd₂]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  have h := intSumRay hP hθ hs b (∑ i ∈ Sᶜ, u i) (∑ i ∈ S, u i^b)
  simp only [psi₂, region, row2, part₂, weight, if_true, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Pc_eq hP hθ hs]
  by_cases hb : b = 0
  · rw [if_pos hb] at h
    simp only [if_pos hb]
    linear_combination ((-1:ℝ)^S.card) * h
  · rw [if_neg hb] at h
    simp only [if_neg hb]
    linear_combination ((-1:ℝ)^S.card) * h

theorem Gr_append_eq (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ)
    (u : Fin d → ℝ) (v : Fin r → ℝ) :
    Gr P b θ K r (Fin.append u v) = K u * ((∏ j, ind (v j)) * Hr P b θ r u v) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  ring
theorem integral_Gr {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) :
    Integrable (fun u : Fin d → ℝ => K u * Jr P b θ r u) ∧
      ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P b θ K r x = ∫ u : Fin d → ℝ, K u * Jr P b θ r u := by
  have hG := Gr_regular (b := b) hP hθ hK r
  obtain ⟨h1, h2⟩ := integral_append (integrable_of_fnRegular hG)
  have he : (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, Gr P b θ K r (Fin.append u v)) =
      fun u => K u * Jr P b θ r u := by
    funext u
    simp only [Gr_append_eq]
    rw [integral_const_mul]
    rfl
  rw [he] at h1 h2
  exact ⟨h1, (setIntegral_Ici_of_fnRegular hG).trans h2⟩
theorem integral_identity_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) :
    ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P b θ K r x =
      ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P b θ d u := by
  have hI := fun r => integral_Gr (b := b) hP hθ hK r
  obtain ⟨R₀, hR₀⟩ := hK.supp
  calc ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P b θ K r x
      = ∑ r ∈ Finset.range 4, ∫ u : Fin d → ℝ, (r.factorial : ℝ)⁻¹ * (K u * Jr P b θ r u) :=
        Finset.sum_congr rfl fun r _ => by rw [(hI r).2, integral_const_mul]
    _ = ∫ u : Fin d → ℝ, ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ * (K u * Jr P b θ r u) :=
        (integral_finsetSum _ fun r _ => (hI r).1.const_mul _).symm
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ * (K u * Jr P b θ r u) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
        have hK0 : K u = 0 := by
          by_contra h
          exact hu (Set.mem_Ici.mpr fun i => (hR₀ u h i).1)
        simp [hK0]
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P b θ d u := by
        refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
        have hu' : ∀ i, 0 ≤ u i := fun i => Set.mem_Ici.mp hu i
        rw [← J_identity_second hP hθ hu']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
        ring
theorem second_mm_mertens (P : Polynomial ℝ) (b : ℕ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM₂ T (molCoef₂ P b θ T) (Distinct67.WPD.kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P b θ d u)) := by
  obtain ⟨R₀', hR₀'⟩ := hK.supp
  set R₀ : ℝ := max R₀' 0 with hR₀def
  have hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀ := fun u hu i =>
    ⟨(hR₀' u hu i).1, (hR₀' u hu i).2.trans (le_max_left _ _)⟩
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  set R : ℝ := ((d : ℝ) + 1) * max R₀ θ with hRdef
  have hm0 : 0 ≤ max R₀ θ := hR₀0.trans (le_max_left _ _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hle : max R₀ θ ≤ R := by rw [hRdef]; nlinarith
  have hθR : θ ≤ R := (le_max_right _ _).trans hle
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hle
  have hdR : (d : ℝ) * R₀ ≤ R := by
    rw [hRdef]
    have : (d : ℝ) * R₀ ≤ (d : ℝ) * max R₀ θ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd0
    nlinarith
  have hlim := ((tendsto_finsetSum (Finset.range 4) fun r _ =>
    (part_tendsto_second (b := b) hP hθ hK hR₀ hθR hR₀R r).const_mul ((r.factorial : ℝ)⁻¹)).const_mul
      ((d.factorial : ℝ)⁻¹))
  rw [← integral_identity_second (b := b) hP hθ hK]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact (MM_eq_second hP hθ hKs (fun u hu i => (hR₀ u hu i).2) hθR hdR hT).symm

theorem target : MertensTarget := by
  intro P b hP _ θ hθ _ d K hK hKs
  exact second_mm_mertens P b hP hθ d K hK hKs

end Mixed979.Mertens
end
