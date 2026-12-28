/- Extension of the Mertens argument in the STVA217 proof by
   Kristian Muri Knausgård. The new functional is dimensionless, with a
   positive prime mark, the forward-prime correction and up to three
   additional coordinates. See NOTICE. SPDX-License-Identifier: Apache-2.0 -/
import Raw979.DetA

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

theorem boxIntegrable {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Continuous G) {R : ℝ}
    (hs : ∀ v ∈ Ici (0 : Fin n → ℝ), R ≤ ∑ i, v i → G v = 0) :
    IntegrableOn G (Ici 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ))
    (b := fun _ => R)).exists_bound_of_continuousOn hG.continuousOn
  have hf : ∀ v ∈ Ici (0 : Fin n → ℝ), G v ≠ 0 → ∀ i, v i ≤ R := by
    intro v hv hn i
    have ht : ∑ j, v j < R := lt_of_not_ge fun h => hn (hs v hv h)
    exact (Finset.single_le_sum (fun j _ => (show 0 ≤ v j from hv j)) (Finset.mem_univ i)).trans ht.le
  refine MD.intOn_Ici_box hG.measurable (C := max C 0) ?_ hf
  intro v hv
  by_cases hn : G v = 0
  · simp [hn]
  have hm := hC v ⟨hv,hf v hv hn⟩
  rw [Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left _ _)

theorem rayIntegrable {G : ℝ → ℝ} (hG : Continuous G) {R : ℝ}
    (hs : ∀ y, R ≤ y → G y = 0) : IntegrableOn G (Ici 0) := by
  have hi : IntegrableOn G (Icc 0 R) := hG.integrableOn_Icc
  refine (hi.integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ici
  intro x hx
  by_cases h : x ≤ R
  · exact indicator_of_mem (show x ∈ Icc 0 R from ⟨hx,h⟩) _
  · rw [hs _ (le_of_not_ge h)]
    exact indicator_of_notMem (show x ∉ Icc (0:ℝ) R from fun hh => h hh.2) G

def density (b r : ℕ) (w t : ℝ) : ℝ :=
  let q := (1 / (r.factorial:ℝ)) * t ^ r
  if b = 0 then q else
    w * q + (((r:ℝ)+1) * b.factorial / ((b+r).factorial : ℝ)) * t ^ (b+r)

theorem density_cont (b r : ℕ) (w : ℝ) : Continuous (density b r w) := by
  unfold density
  split_ifs <;> fun_prop

theorem weight_cont (b : ℕ) (w : ℝ) {n : ℕ} :
    Continuous (fun v : Fin n → ℝ => if b = 0 then (1:ℝ) else w + ∑ i, v i ^ b) := by
  by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> fun_prop

theorem push (b r : ℕ) (w : ℝ) {φ : ℝ → ℝ} (hc : Continuous φ)
    {R : ℝ} (hR : 0 < R) (hz : ∀ y, R ≤ y → φ y = 0) :
    (∫ v in Ici (0 : Fin (r+1) → ℝ),
       (if b = 0 then 1 else w + ∑ i, v i ^ b) * φ (∑ i, v i)) =
    ∫ t in Ici (0 : ℝ), density b r w t * φ t := by
  let F : ℝ → ℝ := fun t => φ (max 0 t)
  have hf : Measurable F := (hc.comp (continuous_const.max continuous_id)).measurable
  have he {t : ℝ} (ht : 0 ≤ t) : F t = φ t := by simp [F,ht]
  have hs : ∃ y, ∀ t, y < t → F t = 0 :=
    ⟨R, fun t ht => by rw [he (le_trans hR.le ht.le), hz t ht.le]⟩
  have hb : ∃ C, ∀ t, |F t| ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ≤ R
    · have h := hC (max 0 t) ⟨le_max_left _ _, max_le hR.le ht⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · simp [F, hz _ ((le_of_not_ge ht).trans (le_max_right 0 t))]
  have hd (p : Fin (r+1) → ℕ) :
      (∫ v in Ici (0 : Fin (r+1) → ℝ), (∏ i, v i ^ p i) * φ (∑ i, v i)) =
      (∏ i, ((p i).factorial : ℝ)) / (((∑ i, p i) + r).factorial : ℝ) *
      ∫ y in Ici (0:ℝ), y ^ ((∑ i, p i) + r) * φ y := by
    convert Raw.dirichlet_sum r p F hf hb hs using 1
    · refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
      rw [he (MD.sum_Ici_nonneg hv)]
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [he (show 0 ≤ t from ht)]
  have hu := hd (fun _ => 0)
  simp only [pow_zero, Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one,
    Finset.sum_const_zero, zero_add] at hu
  by_cases h0 : b = 0
  · simp only [density, if_pos h0, one_mul]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    exact hu
  have hh (i : Fin (r+1)) :
      (∫ v in Ici (0 : Fin (r+1) → ℝ), v i ^ b * φ (∑ j, v j)) =
      (b.factorial:ℝ) / ((b+r).factorial : ℝ) * ∫ y in Ici (0:ℝ), y ^ (b+r) * φ y := by
    have h := hd (Pi.single i b)
    have hp : ∀ v : Fin (r+1) → ℝ, ∏ j, v j ^ (Pi.single i b : Fin (r+1) → ℕ) j = v i ^ b := by
      intro v
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
      simp
    have hfa : ∏ j, (((Pi.single i b : Fin (r+1) → ℕ) j).factorial : ℝ) = b.factorial := by
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
      simp
    have hsu : ∑ j, (Pi.single i b : Fin (r+1) → ℕ) j = b := by
      rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]
      simp
    simpa only [hp,hfa,hsu] using h
  have hi : IntegrableOn (fun v : Fin (r+1) → ℝ => φ (∑ i, v i)) (Ici 0) :=
    boxIntegrable (hc.comp (by fun_prop)) (R := R) fun v _ h => hz _ h
  have hm (i : Fin (r+1)) : IntegrableOn (fun v : Fin (r+1) → ℝ => v i ^ b * φ (∑ j, v j)) (Ici 0) :=
    boxIntegrable (by fun_prop) (R := R) fun v _ h => by simp [hz _ h]
  have ht (k : ℕ) : IntegrableOn (fun y : ℝ => y^k * φ y) (Ici 0) :=
    rayIntegrable (by fun_prop) (R := R) fun y h => by simp [hz _ h]
  have hl : (∫ v in Ici (0 : Fin (r+1) → ℝ),
      (if b = 0 then 1 else w + ∑ i, v i ^ b) * φ (∑ i, v i)) =
      w * (1 / (r.factorial:ℝ) * ∫ t in Ici (0:ℝ), t^r * φ t) +
      ((r:ℝ)+1) * ((b.factorial:ℝ) / ((b+r).factorial:ℝ) * ∫ t in Ici (0:ℝ), t^(b+r) * φ t) := by
    simp only [if_neg h0, add_mul, Finset.sum_mul]
    rw [integral_add (hi.const_mul w) (integrable_finsetSum _ fun i _ => hm i),
      integral_const_mul, hu, integral_finsetSum _ (fun i _ => hm i)]
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    <;> ring
  rw [hl]
  let A := (r:ℝ)+1
  let B := A * b.factorial / ((b+r).factorial:ℝ)
  have hdens : (fun t => density b r w t * φ t) =
      fun t => (w*(1/(r.factorial:ℝ))) * (t^r * φ t) + B * (t^(b+r) * φ t) := by
    funext t
    simp only [density, if_neg h0, B, A]
    ring
  rw [hdens, integral_add ((ht r).const_mul _) ((ht (b+r)).const_mul _),
    integral_const_mul, integral_const_mul]
  dsimp [B,A]
  ring


end Mixed979.Mertens
end
