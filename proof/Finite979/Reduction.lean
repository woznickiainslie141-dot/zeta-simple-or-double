/-
Reduction to mixed moments with a joint projection on the simple and double zeros.

This file uses the Distinct67 framework from Kristian Muri Knausgård,
25 December 2026, STVA217 simple-or-double, Apache-2.0. The averaging
argument below adapts cor63_fixed. The pointwise lower bound, the use of
a fixed arbitrary fit, and the endpoint argument are changed here.
Source: https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
-/
import Low90.Core
import Finite979.Pointwise

namespace Finite979
noncomputable section

open Distinct67 Filter Topology
open scoped BigOperators

structure Reduction (n k : ℕ) where
  v : ℝ → ℝ → ℂ → Fin n → ℂ
  f : ℝ → ℝ → ℂ → Fin k → ℂ
  Z : Matrix (Fin n) (Fin n) ℝ
  Omega : Matrix (Fin n) (Fin n) ℝ
  fit : Matrix (Fin k) (Fin n) ℝ
  q : ℝ → ℝ → ℂ → ℝ
  e : ℝ → ℝ
  O : ℝ → Matrix (Fin n) (Fin n) ℝ
  B : ℝ → Matrix (Fin k) (Fin n) ℝ
  H : ℝ → Matrix (Fin k) (Fin k) ℝ

namespace Reduction

variable {n k : ℕ} (D : Reduction n k)

/-- The local term is required only on the complementary class. -/
def badQ (ψ T : ℝ) (s : ℂ) : ℝ :=
  if Zeta23.zeroMult s ≤ 2 then 0 else D.q ψ T s

def form (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) : ℝ :=
  ∑ a, ∑ b, A a b * (star (v a) * v b).re

structure Conditions : Prop where
  hZ : D.Z.PosSemidef
  vanish : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zc,
    3 ≤ Zeta23.zeroMult z → ∀ i, D.f ψ T z i = 0
  good : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zc,
    Zeta23.zeroMult z ≤ 2 → form D.Z (D.v ψ T z) - form D.Omega (D.v ψ T z) ≤ 1
  bad : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zc,
    3 ≤ Zeta23.zeroMult z → 0 ≤ form D.Omega (D.v ψ T z) - D.q ψ T z
  word_mean : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ (w : BHB.Weight) a b,
    MomentLimit w.toHeightWeight (fun T z => (D.v ψ T z a * star (D.v ψ T z b)).re) (D.O ψ a b)
  mixed_mean : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ (w : BHB.Weight) i b,
    MomentLimit w.toHeightWeight (fun T z => (D.f ψ T z i * star (D.v ψ T z b)).re) (D.B ψ i b)
  gram_mean : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ (w : BHB.Weight) i j,
    MomentLimit w.toHeightWeight (fun T z => (D.f ψ T z i * star (D.f ψ T z j)).re) (D.H ψ i j)
  qavg : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ (w : BHB.Weight) (η : ℝ), 0 < η →
    ∀ᶠ T : ℝ in atTop, Smb w.toHeightWeight (D.badQ ψ) T ∧
      -w.toHeightWeight.kap1 * D.e ψ - η ≤ avg w.toHeightWeight (D.badQ ψ) T
  O_lim : ∀ a b, Tendsto (fun ψ => D.O ψ a b) (𝓝[<] 1) (𝓝 (D.O 1 a b))
  B_lim : ∀ i b, Tendsto (fun ψ => D.B ψ i b) (𝓝[<] 1) (𝓝 (D.B 1 i b))
  H_lim : ∀ i j, Tendsto (fun ψ => D.H ψ i j) (𝓝[<] 1) (𝓝 (D.H 1 i j))
  e_lim : Tendsto D.e (𝓝[<] 1) (𝓝 0)

def target (ψ : ℝ) : ℝ := score D.Z D.Omega (D.O ψ) (D.H ψ) (D.B ψ) D.fit

def sampleGram {p q : ℕ} (x : Fin p → ℂ) (y : Fin q → ℂ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => (x i * star (y j)).re

def sample (ψ T : ℝ) (z : ℂ) : ℝ :=
  score D.Z D.Omega (sampleGram (D.v ψ T z) (D.v ψ T z))
    (sampleGram (D.f ψ T z) (D.f ψ T z)) (sampleGram (D.f ψ T z) (D.v ψ T z)) D.fit

def low (_T : ℝ) (z : ℂ) : ℝ := if Zeta23.zeroMult z ≤ 2 then 1 else 0

theorem sample_mean (h : D.Conditions) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (w : BHB.Weight) : MomentLimit w.toHeightWeight (D.sample ψ) (D.target ψ) := by
  refine MomentLimit.sub ?_ ?_
  · refine MomentLimit.sum _ fun a _ => MomentLimit.sum _ fun b _ => MomentLimit.const_mul _ ?_
    refine MomentLimit.sum _ fun i _ => MomentLimit.const_mul _ (MomentLimit.sub ?_ ?_)
    · exact MomentLimit.const_mul 2 (h.mixed_mean ψ hψ hψ1 w i b)
    · refine MomentLimit.sum _ fun j _ => ?_
      -- The Gram is multiplied on the right by the fixed real fit.
      simpa only [sampleGram, Matrix.of_apply, mul_comm (D.fit j b)] using
        MomentLimit.const_mul (D.fit j b) (h.gram_mean ψ hψ hψ1 w i j)
  · refine MomentLimit.sum _ fun a _ => MomentLimit.sum _ fun b _ => MomentLimit.const_mul _ ?_
    exact h.word_mean ψ hψ hψ1 w a b

theorem target_lim (h : D.Conditions) :
    Tendsto (fun ψ => D.target ψ - D.e ψ) (𝓝[<] 1) (𝓝 (D.target 1)) := by
  have ht : Tendsto D.target (𝓝[<] 1) (𝓝 (D.target 1)) := by
    unfold target score
    refine Tendsto.sub ?_ ?_
    · refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul ?_
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
      · exact tendsto_const_nhds.mul (h.B_lim i b)
      · exact tendsto_finsetSum _ fun j _ => (h.H_lim i j).mul tendsto_const_nhds
    · exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        tendsto_const_nhds.mul (h.O_lim a b)
  simpa only [sub_zero] using ht.sub h.e_lim

theorem pointwise (h : D.Conditions) {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hT : 1 < T) (z : Zc) : D.sample ψ T z + D.badQ ψ T z ≤ low T z :=
  Projection.sample_le D.Z D.fit D.Omega (D.v ψ T z) (D.f ψ T z) (D.q ψ T z)
    (Zeta23.zeroMult z) h.hZ (h.vanish ψ hψ hψ1 T hT z)
    (h.good ψ hψ hψ1 T hT z) (h.bad ψ hψ hψ1 T hT z)

private theorem low_smb {w : TMA.HeightWeight} {T : ℝ}
    (hs : Smb w (fun _ _ => 1) T) : Smb w low T := by
  unfold Smb at *
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (cw_nonneg _ T z) ?_)
    (fun z => mul_le_mul_of_nonneg_left ?_ (cw_nonneg w T z)) hs
  · unfold low
    split_ifs <;> norm_num
  · unfold low
    split_ifs <;> norm_num

theorem main_estimate (I : Inputs) (h : D.Conditions) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (w : BHB.Weight) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, w.toHeightWeight.kap1 * (D.target ψ - D.e ψ) - η ≤
       avg w.toHeightWeight low T := by
  have hs := D.sample_mean h hψ hψ1 w
  have ht := hs.tendsto.eventually (lt_mem_nhds
    (show w.toHeightWeight.kap1 * D.target ψ - η / 2 < w.toHeightWeight.kap1 * D.target ψ by linarith))
  filter_upwards [eventually_gt_atTop (1 : ℝ), (I.mass w.toHeightWeight).eventually_summable,
    hs.eventually_summable, ht, h.qavg ψ hψ hψ1 w (η / 2) (half_pos hη)]
    with T hT hmass hsample hl hQ
  have hs' : Smb w.toHeightWeight (D.sample ψ) T := hsample
  have hlow := low_smb (w := w.toHeightWeight) (T := T) hmass
  have hm := avg_mono hT (Smb.add hs' hQ.1) hlow (D.pointwise h hψ hψ1 hT)
  rw [avg_add hs' hQ.1] at hm
  linarith only [hl, hQ.2, hm]


/-- Convert the normalised weighted lower bound into the low-multiplicity statement
required for both counting intervals. This step uses only the mass and weight inputs. -/
theorem bound_of_avg (I : Inputs) {b : ℝ}
    (hm : ∀ (w : BHB.Weight) {η : ℝ}, 0 < η →
      ∀ᶠ T : ℝ in atTop, w.toHeightWeight.kap1 * b - η ≤ avg w.toHeightWeight low T) :
    LowBound b := by
  intro η hη
  let ε := η / (4 * (|1 - b| + 1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨w, hw⟩ := I.weight ε hε
  let W := w.toHeightWeight
  change W.kap1 ≤ 1 + ε at hw
  have hup : W.kap1 * (1 - b) ≤ (1 - b) + η / 4 := by
    have ha := mul_le_mul_of_nonneg_left (le_abs_self (1 - b)) (sub_nonneg.mpr (kap1_ge_one W))
    have hb := mul_le_mul_of_nonneg_right (show W.kap1 - 1 ≤ ε by linarith) (abs_nonneg (1 - b))
    have hc : ε * |1 - b| ≤ η / 4 := by
      unfold ε
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (1 - b)]
    linarith
  refine ⟨W, ?_⟩
  have hmass := I.mass W
  have hupper := hmass.tendsto.eventually (gt_mem_nhds
      (show W.kap1 * 1 < W.kap1 * 1 + η / 4 by linarith))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hmass.eventually_summable,
    hupper, hm w (show 0 < η / 4 by positivity)] with T hT hs hu hl
  have hsum : Smb W (fun _ _ => 1) T := hs
  have hlow := low_smb hsum
  change W.kap1 * b - η / 4 ≤ avg W low T at hl
  have hcalc : avg W (fun _ _ => 1) T - avg W low T ≤ 1 - b + η := by
    linarith only [hup, hu, hl, hη]
  refine ⟨_, (Smb.sub hsum hlow).hasSum, ?_⟩
  rw [← avg_mul_dsc (w := W) (f := fun T z => 1 - low T z) hT, avg_sub hsum hlow]
  exact mul_le_mul_of_nonneg_right hcalc (dsc_pos hT).le

theorem low_bound (I : Inputs) (h : D.Conditions) :
    LowBound (score D.Z D.Omega (D.O 1) (D.H 1) (D.B 1) D.fit) := by
  change LowBound (D.target 1)
  apply LowBound.of_lt
  intro b hb
  have hnear : ∀ᶠ ψ : ℝ in 𝓝[<] 1, b < D.target ψ - D.e ψ :=
    (D.target_lim h).eventually (lt_mem_nhds hb)
  have hpos : ∀ᶠ ψ : ℝ in 𝓝[<] 1, 0 < ψ :=
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ ψ : ℝ in 𝓝 1, 0 < ψ).filter_mono
      nhdsWithin_le_nhds
  have hlt : ∀ᶠ ψ : ℝ in 𝓝[<] 1, ψ < 1 := self_mem_nhdsWithin
  obtain ⟨ψ,hbψ,hψ,hψ1⟩ := (hnear.and (hpos.and hlt)).exists
  have hfixed : LowBound (D.target ψ - D.e ψ) :=
    bound_of_avg I (fun w _ hη => D.main_estimate I h hψ hψ1 w hη)
  exact hfixed.mono hbψ.le

theorem both_intervals (I : Inputs) (h : D.Conditions) {κ : ℝ}
    (hc : κ ≤ score D.Z D.Omega (D.O 1) (D.H 1) (D.B 1) D.fit) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (κ - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (κ - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T) :=
  record_of_low_bound ((D.low_bound I h).mono hc)

end Reduction
end
end Finite979
