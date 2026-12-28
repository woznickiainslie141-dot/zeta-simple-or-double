/-
Mollifier identities adapted from detector_X_pow_eq and
markedDetectorMono_eq_scale_tap in Kristian Muri Knausgård, STVA217, 25 Dec 2026.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Both identities are proved before multiplying by a derivative. This makes the
same normalization available for both derivative orders.
-/
import Finite979.Detectors
import Finite979.Vanish
import Identity979.Second

namespace Gram979.Endpoint
noncomputable section
open Distinct67 Distinct67.MarkedGram Distinct67.MarkedMixed Polynomial
set_option maxHeartbeats 700000

private theorem std_mol (j : ℕ) (hj : 1 ≤ j) (θ T : ℝ) (s : ℂ) :
    Distinct67.Bmol (Polynomial.X ^ j) θ T s
      = (((j : ℝ) + 1 : ℝ) : ℂ) * MK.BHB.Bmol (stdMonoTap j hj) θ T s := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  unfold Distinct67.Bmol MK.BHB.Bmol MK.BHB.bcoef
  have hbm : (∑ k ∈ BHB.Krange θ T,
        (((ArithmeticFunction.moebius k : ℝ) *
          (Polynomial.X ^ j : Polynomial ℝ).eval (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ)
          * (k : ℂ) ^ (-s))
      = (((j : ℝ) + 1 : ℝ) : ℂ) * ∑ k ∈ BHB.Krange θ T,
          ((bMarked (stdMonoTap j hj) (BHB.ymol θ T) k : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bMarked stdMonoTap
    simp only [MarkedTap.atoms, stdAtom, distPrimeSum, List.map_cons, List.map_nil, List.append_nil,
      List.sum_cons, List.sum_nil, List.length_nil, pow_zero, mul_one, add_zero, eval_smul, eval_pow,
      eval_X, smul_eq_mul]
    have hr : (ArithmeticFunction.moebius k : ℝ) * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j
        = ((j : ℝ) + 1) * ((ArithmeticFunction.moebius k : ℝ)
            * (((j : ℝ) + 1)⁻¹ * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j)) := by
      field_simp [hj1]
    have hrc : (((ArithmeticFunction.moebius k : ℝ) * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j : ℝ) : ℂ)
        = (((j : ℝ) + 1 : ℝ) : ℂ) * (((ArithmeticFunction.moebius k : ℝ)
            * (((j : ℝ) + 1)⁻¹ * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j) : ℝ) : ℂ) := by
      exact_mod_cast hr
    rw [hrc]; ring
  exact hbm

private theorem marked_mol {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)
    {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (s : ℂ) :
    -markedBmol (Polynomial.X ^ j) (Polynomial.X ^ c) θ T s =
      ((-(6 * ((j : ℝ) + 1) * θ ^ c) : ℝ) : ℂ) *
        MK.BHB.Bmol (markedMonoTap j c hj hc) θ T s := by
  have hsc_ne : (6 * ((j : ℝ) + 1) * θ ^ (j + c)) ≠ 0 := by positivity
  have hL : 0 < Real.log T := Real.log_pos hT
  have hbm : markedBmolMono j c θ T s
      = ((6 * ((j : ℝ) + 1) * θ ^ (j + c) : ℝ) : ℂ)
          * MK.BHB.Bmol (markedMonoTap j c hj hc) θ T s := by
    unfold markedBmolMono markedBmol MK.BHB.Bmol MK.BHB.bcoef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hky⟩ := BHB.MTP.SK.mem_Krange_real hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hu0 : 0 ≤ Distinct67.un T k := div_nonneg (Real.log_nonneg hk1') hL.le
    have huθ : Distinct67.un T k ≤ θ := by
      unfold Distinct67.un
      rw [div_le_iff₀ hL]
      have hly : Real.log (BHB.ymol θ T) = θ * Real.log T := BHB.MT.log_ymol (by linarith) θ
      rw [← hly]
      exact Real.log_le_log hk0 hky
    have hcoef : markedMolCoef (monoTapPoly j θ) (Polynomial.X ^ c) θ T k
        = (6 * ((j : ℝ) + 1) * θ ^ (j + c)) * bMarked (markedMonoTap j c hj hc) (BHB.ymol θ T) k := by
      rw [bMarked_markedMonoTap_theta hθ hT j c hj hc k]
      unfold markedMolCoef
      rw [Ptilde_monoTapPoly j hθ hu0 huθ]
      have hsum : ∑ p ∈ k.primeFactors, (Polynomial.X ^ c : Polynomial ℝ).eval (Distinct67.un T p)
          = ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log T) ^ c :=
        Finset.sum_congr rfl fun p _ => by simp [Distinct67.un]
      rw [hsum]; unfold Distinct67.un; field_simp [hsc_ne]
    rw [hcoef]; push_cast; ring
  unfold markedBmolMono monoTapPoly at hbm
  rw [markedBmol_smul, pow_add] at hbm
  apply mul_left_cancel₀ (show ((θ ^ j : ℝ) : ℂ) ≠ 0 by exact_mod_cast pow_ne_zero j hθ.ne')
  rw [mul_neg, hbm]
  push_cast
  ring

theorem mol_eq (i : Fin 22) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (z : ℂ) :
    Mixed979.mol₂ (Polynomial.X ^ power i) (mark i) θ T z =
      (scale i θ : ℂ) * MK.BHB.Bmol (tap i) θ T z := by
  by_cases hr : mark i = 0
  · simp only [Mixed979.mol₂, tap, scale, hr, ↓reduceIte, ↓reduceDIte]
    exact std_mol _ (power_pos i) θ T z
  · simp only [Mixed979.mol₂, tap, scale, hr, ↓reduceIte, ↓reduceDIte]
    exact marked_mol (power_pos i) (Nat.one_le_iff_ne_zero.mpr hr) hθ hT z

theorem second_f_eq (t : Fin 7) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) :
    f ψ T z (second t) = Mixed979.detector₂ (Polynomial.X ^ power (second t))
      (mark (second t)) (ψ/2) T z := by
  rw [f, ord_second, detector_second, Mixed979.detector₂, mol_eq _ (half_pos hψ) hT]
  ring

theorem f_vanish (ψ : ℝ) (_hψ : 0 < ψ) (_h1 : ψ < 1) (T : ℝ) (_hT : 1 < T)
    (z : Distinct67.Zc) (hz : 3 ≤ Zeta23.zeroMult z) (i : Fin 22) : f ψ T z i = 0 := by
  rw [f, detector_eq_zero_of_mult_ge_three _ _ _ _ _ hz, mul_zero]

end
end Gram979.Endpoint
