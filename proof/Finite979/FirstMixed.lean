import Finite979.Normalize
import Identity979.Words
import Finite979.Transport

namespace Gram979.Endpoint
open Distinct67 Distinct67.MarkedGram Distinct67.MarkedMixed
open Filter Topology

noncomputable section
set_option maxHeartbeats 1000000

def firstSpec (t : Fin 15) : DetectorSpec := basis30Spec (Fin.castLE (by decide) t)

def adjust (t : Fin 15) (θ : ℝ) : ℝ :=
  if mark (first t) = 0 then 1 else -(θ ^ power (first t))⁻¹

def firstB (ψ : ℝ) (t : Fin 15) (a : Fin 70) : ℝ :=
  adjust t (ψ/2) * DeltaSpec (firstSpec t) (ψ/2) ψ
    (lpKern Finite979.Cert.L (Finite979.Cert.poly a))

theorem firstSpec_eq (t : Fin 15) :
    firstSpec t = if mark (first t) = 0 then .std (power (first t))
      else .mk1 (power (first t)) (mark (first t)) :=
  (by decide +kernel : ∀ t : Fin 15,
    firstSpec t = if mark (first t) = 0 then .std (power (first t))
      else .mk1 (power (first t)) (mark (first t))) t

theorem firstSpec_valid (t : Fin 15) : specValid (firstSpec t) :=
  basis30Spec_valid _

theorem adjust_half (t : Fin 15) :
    adjust t (1/2) = (Finite979.Transport.invScale t.val : ℝ) := by
  have h : Finite979.Transport.invScale t.val =
      if mark (first t) = 0 then 1 else -((2:ℤ) ^ power (first t)) :=
    (by decide +kernel : ∀ t : Fin 15, Finite979.Transport.invScale t.val =
      if mark (first t) = 0 then 1 else -((2:ℤ) ^ power (first t))) t
  rw [h]
  unfold adjust
  split <;> simp

theorem first_f_eq (t : Fin 15) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) :
    f ψ T z (first t) =
      (adjust t (ψ/2) : ℂ) * detectorSpec (firstSpec t) (ψ/2) T z := by
  have he : f ψ T z (first t) = deriv riemannZeta z *
      Mixed979.mol₂ (Polynomial.X ^ power (first t)) (mark (first t)) (ψ/2) T z /
      (Real.log T : ℂ) := by
    rw [f, ord_first, detector_first, markedTapDetector, mol_eq _ (half_pos hψ) hT]
    ring
  rw [he, firstSpec_eq, adjust, Mixed979.mol₂]
  split
  · simp [detectorSpec, Distinct67.detector]
  · rw [detectorSpec, markedDetectorMono_eq_smul, markedDetector,
      Complex.ofReal_neg, Complex.ofReal_inv]
    have hne : (((ψ/2)^power (first t) : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast pow_ne_zero (power (first t)) (half_pos hψ).ne'
    rw [← mul_assoc, neg_mul, inv_mul_cancel₀ hne]
    ring

theorem firstB_lim (t : Fin 15) (a : Fin 70) :
    Tendsto (fun ψ => firstB ψ t a) (𝓝[<] 1) (𝓝 (firstB 1 t a)) := by
  have hθ : Tendsto (fun ψ : ℝ => ψ/2) (𝓝[<] 1) (𝓝 (1/2)) :=
    (tendsto_id.div_const 2).mono_left nhdsWithin_le_nhds
  have hψ : Tendsto (fun ψ : ℝ => ψ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have had : Tendsto (fun ψ : ℝ => adjust t (ψ/2)) (𝓝[<] 1) (𝓝 (adjust t (1/2))) := by
    by_cases h : mark (first t) = 0
    · simp only [adjust, h, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [adjust, h, ↓reduceIte]
      exact ((hθ.pow _).inv₀ (by positivity)).neg
  exact had.mul ((DeltaSpec_continuousAt (firstSpec t) (by
      rw [firstSpec_eq]
      by_cases hm : mark (first t) = 0
      · rw [ite_eq_left hm]
        exact power_pos (first t)
      · rw [ite_eq_right hm]
        exact power_pos (first t))
    (lpKern_regular _ Finite979.Cert.regular (Finite979.Cert.poly a))
    (half_pos one_pos) one_pos).tendsto.comp (hθ.prodMk_nhds hψ))

theorem firstB_mean (I : InputsM) (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (w : BHB.Weight) (t : Fin 15) (a : Fin 70) :
    MomentLimit w.toHeightWeight (fun T z =>
      (f ψ T z (first t) * star (Finite979.Cert.V ψ T z a)).re) (firstB ψ t a) := by
  have hm := MomentLimit.const_mul (adjust t (ψ/2))
    (poly_mixed_spec Finite979.Cert.L I w (firstSpec t) (firstSpec_valid t)
      (half_pos hψ) (by linarith : ψ/2 < 1/2) hψ hψ1 Finite979.Cert.regular
      (Finite979.Cert.poly a) (Finite979.Cert.poly_short a))
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm ε hε] with T hT h
  obtain ⟨v, hv, hb⟩ := h
  exact ⟨v, by simpa only [first_f_eq _ hψ hT, Finite979.Cert.v_eq, mul_assoc,
    Complex.re_ofReal_mul] using hv, hb⟩

end
end Gram979.Endpoint
