/- The seven second derivative probes. All limits at the evaluation
   point are by continuity from strictly shorter Dirichlet polynomials.
   SPDX-License-Identifier: Apache-2.0 -/
import Finite979.Normalize
import Identity979.MomentTransfer
import Identity979.SecondContinuous
import Identity979.Words

noncomputable section
namespace Gram979.Endpoint
open Distinct67 Filter Topology
open Finite979.Cert

set_option maxHeartbeats 2000000

def secondB (ψ : ℝ) (t : Fin 7) (a : Fin 70) : ℝ :=
  Mixed979.Delta₂ (Polynomial.X ^ power (second t)) (mark (second t))
    (ψ/2) ψ (lpKern L (poly a))

theorem tap_zero (i : Fin 22) : (Polynomial.X ^ power i : Polynomial ℝ).eval 0 = 0 := by
  rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.ne_of_gt (power_pos i))]

theorem tap_mark (i : Fin 22) : mark i = 0 ∨ 2 ≤ mark i :=
  (by decide +kernel : ∀ j : Fin 22, mark j = 0 ∨ 2 ≤ mark j) i

theorem secondB_lim (t : Fin 7) (a : Fin 70) :
    Tendsto (fun ψ => secondB ψ t a) (𝓝[<] 1) (𝓝 (secondB 1 t a)) := by
  have hθ : Tendsto (fun ψ : ℝ => ψ / 2) (𝓝[<] 1) (𝓝 (1/2)) :=
    (tendsto_id.div_const 2).mono_left nhdsWithin_le_nhds
  have hψ : Tendsto (fun ψ : ℝ => ψ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  exact (Mixed979.Delta₂_continuousAt (c := mark (second t)) (tap_zero (second t))
    (lpKern_regular L regular (poly a)) (half_pos one_pos) one_pos).tendsto.comp
      (hθ.prodMk_nhds hψ)

theorem secondB_mean (X : Mixed979.XuTarget) (hRH : RiemannHypothesis)
    (ψ : ℝ) (hψ : 0 < ψ) (h1 : ψ < 1) (w : BHB.Weight) (t : Fin 7) (a : Fin 70)
    (D : ℝ) (hD : MomentLimit w.toHeightWeight
      (fun T z => (f ψ T z (second t) * star (f ψ T z (second t))).re) D) :
    MomentLimit w.toHeightWeight (fun T z => (f ψ T z (second t) * star (V ψ T z a)).re)
      (secondB ψ t a) := by
  let P : Polynomial ℝ := Polynomial.X ^ power (second t)
  let b := mark (second t)
  have hz : P.eval 0 = 0 := tap_zero _
  have hb : b = 0 ∨ 2 ≤ b := tap_mark _
  have hg : MomentLimit w.toHeightWeight (fun T z =>
      (Mixed979.detector₂ P b (ψ/2) T z * star (Mixed979.detector₂ P b (ψ/2) T z)).re) D := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (1:ℝ), hD ε hε] with T hT h
    obtain ⟨v, hv, hh⟩ := h
    exact ⟨v, by simpa only [second_f_eq _ hψ hT, P, b] using hv, hh⟩
  have hm := Mixed979.poly_mixed L hz (half_pos hψ) hψ regular
    (Mixed979.word_mixed X hRH w P b hz hb (half_pos hψ) (by linarith) hψ h1 D hg)
    (poly a) (poly_short a)
  intro ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ), hm ε hε] with T hT h
  obtain ⟨v,hv,hh⟩ := h
  exact ⟨v, by simpa only [second_f_eq _ hψ hT, v_eq, P, b] using hv, hh⟩

end Gram979.Endpoint
end
