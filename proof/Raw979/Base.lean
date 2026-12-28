/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Retained the window and raw moment definitions from chunks 25 and 27. Closed the truncated Base16Defs section.
-/
import Low90.Core
import Raw979.Values

def Distinct67.onNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) fun k => f (Nat.succ k)
theorem Distinct67.onNat_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    Distinct67.onNat n f = f n := by cases n <;> rfl
section Src_Distinct67_WPF_Base16Window
open MeasureTheory Filter Complex Set
open scoped BigOperators Real
noncomputable section
namespace Distinct67.WPF.B16
def legendre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * ((Nat.factorial (2 * n - 2 * k) : ℝ) /
    (2 ^ n * Nat.factorial k * Nat.factorial (n - k) * Nat.factorial (n - 2 * k))) * x ^ (n - 2 * k)
def xuLeg (z : ℝ) : ℝ := 1 - 4639 / 25000 * legendre 2 (2 * z) + 6847 / 100000 * legendre 4 (2 * z)
  - 2811 / 100000 * legendre 6 (2 * z) + 1861 / 100000 * legendre 8 (2 * z) - 67 / 5000 * legendre 10 (2 * z)
  + 13 / 1250 * legendre 12 (2 * z)
def xuPoly (z : ℝ) : ℝ := 2913211 / 2560000 - 8109651 / 1600000 * z ^ 2 + 1830353 / 20000 * z ^ 4
  - 5516049 / 5000 * z ^ 6 + 71095167 / 10000 * z ^ 8 - 28313857 / 1250 * z ^ 10 + 17577014 / 625 * z ^ 12
theorem xuLeg_eq (z : ℝ) : xuLeg z = xuPoly z := by
  simp only [xuLeg, xuPoly, legendre, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring
theorem xuLeg_eq' : xuLeg = xuPoly := funext xuLeg_eq
def g0R : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 2) (1 / 2)) xuLeg
def g0 (z : ℝ) : ℂ := (g0R z : ℂ)
theorem g0_supp (z : ℝ) (hz : g0 z ≠ 0) : |z| ≤ 1 / 2 := by
  unfold g0 g0R at hz
  by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · rw [Set.indicator_of_notMem h] at hz; simp at hz
theorem xuPoly_continuous : Continuous xuPoly := by unfold xuPoly; fun_prop
theorem g0R_meas : Measurable g0R := by
  unfold g0R; rw [xuLeg_eq']; exact xuPoly_continuous.measurable.indicator measurableSet_Icc
theorem g0_meas : Measurable g0 := Complex.measurable_ofReal.comp g0R_meas
def clampH (z : ℝ) : ℝ := max (-1 / 2) (min z (1 / 2))
theorem clampH_bv : BoundedVariationOn clampH Set.univ := by
  refine MonotoneOn.boundedVariationOn (C := (1 / 2 : ℝ)) (fun a _ b _ hab => ?_) fun x _ => ?_
  · exact max_le_max le_rfl (min_le_min hab le_rfl)
  · unfold clampH
    rw [abs_le]; constructor
    · have := le_max_left (-1 / 2 : ℝ) (min x (1 / 2)); linarith
    · exact max_le (by norm_num) (min_le_right _ _)
theorem bv_const (c : ℝ) : BoundedVariationOn (fun _ : ℝ => c) Set.univ := by
  unfold BoundedVariationOn
  rw [eVariationOn.constant_on]
  · exact ENNReal.zero_ne_top
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩; rfl
theorem bv_add_const {f : ℝ → ℝ} (hf : BoundedVariationOn f Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + f x) Set.univ :=
  (IsometryEquiv.addLeft c).isometry.lipschitz.comp_boundedVariationOn hf
theorem bv_horner {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + clampH x * clampH x * h x) Set.univ := by
  have := (clampH_bv.mul clampH_bv).mul hh
  exact bv_add_const this c
theorem xuPoly_clamp_bv : BoundedVariationOn (fun x => xuPoly (clampH x)) Set.univ := by
  have h := bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_const (17577014 / 625))
    (-28313857 / 1250)) (71095167 / 10000)) (-5516049 / 5000)) (1830353 / 20000)) (-8109651 / 1600000))
    (2913211 / 2560000)
  convert h using 1
  funext x
  simp only [xuPoly]
  ring
theorem g0R_bv : BoundedVariationOn g0R Set.univ := by
  have h := ((WPA.bv_indicator_Ici (-1 / 2)).mul (WPA.bv_indicator_Iic (1 / 2))).mul xuPoly_clamp_bv
  convert h using 1
  funext x
  simp only [Pi.mul_apply, g0R, xuLeg_eq']
  by_cases h1 : -1 / 2 ≤ x <;> by_cases h2 : x ≤ 1 / 2
  · have hc : clampH x = x := by
      unfold clampH; rw [min_eq_left h2, max_eq_right h1]
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) from ⟨h1, h2⟩),
      Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith)), hc]
    simp
  · rw [Set.indicator_of_notMem (fun h => h2 h.2),
      Set.indicator_of_notMem (show -x ∉ Set.Ici (-(1 / 2) : ℝ) from fun h => h2 (by
        have := Set.mem_Ici.mp h; linarith))]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp
theorem g0_bv : BoundedVariationOn g0 Set.univ :=
  Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn g0R_bv
def g0Window : Window := ⟨g0, g0_supp, g0_bv, g0_meas⟩
theorem integral_poly (c : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    ∫ z in a..b, ∑ k ∈ Finset.range n, c k * z ^ k =
      ∑ k ∈ Finset.range n, c k * ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun k z => c k * z ^ k) fun k _ =>
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
def cX : ℕ → ℝ
  | 0 => 2913211 / 2560000 | 2 => -8109651 / 1600000 | 4 => 1830353 / 20000 | 6 => -5516049 / 5000
  | 8 => 71095167 / 10000 | 10 => -28313857 / 1250 | 12 => 17577014 / 625 | _ => 0
def cX2 : ℕ → ℝ
  | 0 => 8486798330521 / 6553600000000 | 2 => -23625124499361 / 2048000000000
  | 4 => 598986888690101 / 2560000000000 | 6 => -110034121190301 / 32000000000
  | 8 => 2287338566116009 / 64000000000 | 10 => -651097221032093 / 2000000000
  | 12 => 5623973643508799 / 2000000000 | 14 => -5029403034963307 / 250000000
  | 16 => 10567056938564737 / 100000000 | 18 => -2400801073819863 / 6250000
  | 20 => 713247435531059 / 781250 | 22 => -497673060882998 / 390625
  | 24 => 308951421156196 / 390625 | _ => 0
theorem xuPoly_eq_sum (z : ℝ) : xuPoly z = ∑ k ∈ Finset.range 13, cX k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX, xuPoly]
  ring
theorem xuPoly_sq_eq_sum (z : ℝ) : xuPoly z * xuPoly z = ∑ k ∈ Finset.range 25, cX2 k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2, xuPoly]
  ring
theorem integral_xuPoly : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z = 1 := by
  simp_rw [xuPoly_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX]
  norm_num
theorem integral_xuPoly_sq : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z * xuPoly z =
    701372126819953 / 696150000000000 := by
  simp_rw [xuPoly_sq_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2]
  norm_num
theorem integral_indicator_half (f : ℝ → ℝ) :
    ∫ z, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) f z = ∫ z in (-1 / 2 : ℝ)..(1 / 2), f z := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]
theorem integral_g0 : ∫ z, g0 z = 1 := by
  unfold g0
  rw [integral_complex_ofReal]
  unfold g0R
  rw [integral_indicator_half, xuLeg_eq', integral_xuPoly]
  simp
theorem integral_g0_sq : ∫ z, g0 z * star (g0 z) = ((701372126819953 / 696150000000000 : ℝ) : ℂ) := by
  have e : (fun z => g0 z * star (g0 z)) =
      fun z => ((Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun z => xuPoly z * xuPoly z) z : ℝ) : ℂ) := by
    funext z
    unfold g0 g0R
    rw [xuLeg_eq']
    by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [e, integral_complex_ofReal, integral_indicator_half, integral_xuPoly_sq]
def wd (a : Fin 20) : ℝ := if (a : ℕ) = 0 then 1 else (a : ℝ) / 20
theorem wd_le (a : Fin 20) : wd a ≤ 1 := by
  unfold wd
  split_ifs
  · exact le_rfl
  · have : (a : ℝ) ≤ 19 := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    linarith
theorem wd_nonneg (a : Fin 20) : 0 ≤ wd a := by
  unfold wd; split_ifs <;> positivity
def W16 : Fin 21 → Window := Fin.cases g0Window fun a => stepWindow (wd a) (wd_le a)
@[simp] theorem W16_zero : W16 0 = g0Window := rfl
@[simp] theorem W16_succ (a : Fin 20) : W16 a.succ = stepWindow (wd a) (wd_le a) := rfl
theorem integral_stepG {w : ℝ} (hw : 0 ≤ w) : ∫ z, stepG w z = (w : ℂ) := by
  unfold stepG
  rw [show (1 : ℝ → ℂ) = fun _ => (1 : ℂ) from rfl, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc, Complex.real_smul, mul_one]
  congr 1
  rw [max_eq_left (by linarith)]
  ring
theorem phiW16_real (u : ℝ) : (phiW W16 1 0 0 u).im = 0 := by
  unfold phiW
  have e : (fun z => (W16 0).g z * star ((W16 0).g (z - u / 1))) =
      fun z => ((g0R z * g0R (z - u / 1) : ℝ) : ℂ) := by
    funext z
    simp [g0Window, g0]
  rw [e, integral_complex_ofReal]
  simp
def qLetter : Letter := Letter.J (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) 1
theorem qLetter_regular : qLetter.Regular := by
  have e : (fun u : ℝ => if 0 < u then (phiW W16 1 0 0 u).re else 0) =
      fun u => if 0 < u ∧ u ≤ 1 then (phiW W16 1 0 0 u).re else 0 := by
    funext u
    by_cases h0 : 0 < u
    · by_cases h1 : u ≤ 1
      · rw [if_pos h0, if_pos ⟨h0, h1⟩]
      · rw [if_pos h0, if_neg (fun h => h1 h.2),
          phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos h0]; exact not_le.mp h1)]
        simp
    · rw [if_neg h0, if_neg (fun h => h0 h.1)]
  refine ⟨one_pos, le_rfl, ?_, fun x hx => ?_⟩
  · rw [e]
    exact WPA.fnRegular_interval le_rfl (Complex.continuous_re.comp (phiW_continuous W16 one_pos 0 0))
  · rw [e] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2⟩
    · exact absurd rfl hx
end Distinct67.WPF.B16
end
end Src_Distinct67_WPF_Base16Window
section Src_Distinct67_WPF_Base16Defs
open MvPolynomial
noncomputable section
namespace Distinct67.WPF.B16
def xuLetters : List Letter := [letterY, letterX, letterP, letterK, letterS, letterT, letterV, letterA]
def hm (k : ℕ) : ℕ := if k < 9 then k else k + 1
def L16 (i : Fin 28) : Letter :=
  if (i : ℕ) < 8 then xuLetters.getD i letterY else if (i : ℕ) < 27 then hatLetter 20 (hm (i - 8)) else qLetter
def lenQ (i : ℕ) : ℚ := if i < 8 then 1 / 2 else if i < 27 then ((hm (i - 8) : ℚ) + 1) / 20 else 1
theorem L16_len (i : Fin 28) : (L16 i).len = (lenQ i : ℝ) := by
  fin_cases i <;>
    simp [L16, lenQ, xuLetters, hm, Letter.len, letterY, letterX, letterP, letterK, letterS, letterT, letterV,
      letterA, hatLetter, qLetter]
theorem L16_regular (i : Fin 28) : (L16 i).Regular := by
  obtain ⟨hY, hX, hP, hK, hS, hV, hT, hA, hh⟩ := config_letters_regular 20 (by norm_num)
  have hh' : ∀ k : ℕ, k < 19 → (hatLetter 20 (hm k)).Regular := fun k hk => hh _ (by unfold hm; split_ifs <;> omega)
  fin_cases i <;> simp only [L16, xuLetters] <;> norm_num
  all_goals first
    | assumption
    | exact qLetter_regular
    | exact hh' _ (by norm_num)
end Distinct67.WPF.B16
end
end Src_Distinct67_WPF_Base16Defs
section Src_Distinct67_WPF_MomRaw
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.Raw
open B16
def letterOf (i : ℕ) : Letter := L16 ⟨i % 28, Nat.mod_lt _ (by norm_num)⟩
def wkern (w : List ℕ) : Kern := (w.map fun i => (letterOf i).kern).prod
def tap (t : ℕ) : Polynomial ℝ := Polynomial.X ^ (t + 1)
def isJ (w : List ℕ) : Bool := w.all fun i => decide (i % 28 < 4 ∨ 8 ≤ i % 28)
def PairSlice (P : List ℕ → List ℕ → Prop) : Prop :=
  ∀ i j, i ≤ j → j < 227 → P (word i) (word j) → oVal i j = pairing (wkern (word i)) (wkern (word j))
def DetSliceStd (P : List ℕ → Prop) : Prop :=
  ∀ t, t < 6 → ∀ i, i < 227 → P (word i) → lVal t i = Delta (tap t) (1 / 2) 1 (wkern (word i))
def DetSliceMk : Prop :=
  ∀ k (hk : k < 9), ∀ i, i < 227 →
    lVal (6 + k) i = MarkedMixed.DeltaSpec (MarkedGram.basis30Spec ⟨6 + k, by omega⟩) (1 / 2) 1 (wkern (word i))
def DetSliceMk2 : Prop :=
  ∀ k (hk : k < 15), ∀ i, i < 227 →
    lVal (15 + k) i = MarkedMixed.DeltaSpec (MarkedGram.basis30Spec ⟨15 + k, by omega⟩) (1 / 2) 1 (wkern (word i))
def DetSlice (P : List ℕ → Prop) : Prop :=
  ∀ t (ht : t < 30), ∀ i, i < 227 → P (word i) →
    lVal t i = MarkedMixed.DeltaSpec (MarkedGram.basis30Spec ⟨t, ht⟩) (1 / 2) 1 (wkern (word i))
def NormOK : Prop := ∀ x ∈ nTab, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1)
structure RawOK : Prop where
  pair : PairSlice fun _ _ => True
  det : DetSlice fun _ => True
  norm : NormOK
theorem basis30Spec_std_eq (t : ℕ) (ht : t < 6) :
    MarkedGram.basis30Spec ⟨t, by omega⟩ = .std (t + 1) := by
  interval_cases t <;> rfl
theorem RawOK.of_slices (hJJ : PairSlice fun a b => isJ a = true ∧ isJ b = true)
    (hAJ : PairSlice fun a b => isJ a ≠ isJ b) (hAA : PairSlice fun a b => isJ a = false ∧ isJ b = false)
    (hdJ : DetSliceStd fun a => isJ a = true) (hdA : DetSliceStd fun a => isJ a = false)
    (hdM : DetSliceMk) (hdM2 : DetSliceMk2) (hn : NormOK) : RawOK where
  pair i j hij hj _ := by
    cases ha : isJ (word i) <;> cases hb : isJ (word j)
    · exact hAA i j hij hj ⟨ha, hb⟩
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hJJ i j hij hj ⟨ha, hb⟩
  det t ht i hi _ := by
    by_cases h6 : t < 6
    · have hsp : MarkedGram.basis30Spec ⟨t, ht⟩ = .std (t + 1) := basis30Spec_std_eq t h6
      rw [hsp]
      cases ha : isJ (word i)
      · exact hdA t h6 i hi ha
      · exact hdJ t h6 i hi ha
    · by_cases h15 : t < 15
      · have hk : t - 6 < 9 := by omega
        have he : 6 + (t - 6) = t := by omega
        have hm := hdM (t - 6) hk i hi
        simpa only [he] using hm
      · have hk : t - 15 < 15 := by omega
        have he : 15 + (t - 15) = t := by omega
        have hm := hdM2 (t - 15) hk i hi
        simpa only [he] using hm
  norm := hn
theorem letterOf_regular (i : ℕ) : (letterOf i).Regular := L16_regular _
theorem wkern_regular (w : List ℕ) : (wkern w).Regular := by
  induction w with
  | nil => exact Kern.regular_one
  | cons i w ih =>
    simp only [wkern, List.map_cons, List.prod_cons] at ih ⊢
    exact (Letter.kern_regular (letterOf_regular i)).mul ih
theorem wkern_nil : wkern [] = 1 := rfl
theorem wkern_cons (i : ℕ) (w : List ℕ) : wkern (i :: w) = (letterOf i).kern * wkern w := rfl
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomRaw
