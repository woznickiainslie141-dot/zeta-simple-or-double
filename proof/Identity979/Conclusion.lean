/- From the two limits to the asymptotic proportion with multiplicity.
   SPDX-License-Identifier: Apache-2.0 -/
import Finite979.Reduction
import Finite979.ScoreExact
import Finite979.FirstMixed
import Finite979.HBridge
import Identity979.SecondMean

namespace Joint979
noncomputable section
open Distinct67 Filter Topology
open Finite979 Finite979.Cert Gram979.Endpoint

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def bothB (ψ : ℝ) : Matrix (Fin 22) (Fin 70) ℝ :=
  Matrix.of fun i a =>
    if h : i.val < 15 then firstB ψ ⟨i.val,h⟩ a
    else secondB ψ ⟨i.val-15,by omega⟩ a

theorem bothB_first (ψ : ℝ) (t : Fin 15) (a : Fin 70) :
    bothB ψ (first t) a = firstB ψ t a := by
  rw [bothB, Matrix.of_apply, dif_pos (show (first t).val < 15 from t.isLt)]
  rfl

theorem bothB_second (ψ : ℝ) (t : Fin 7) (a : Fin 70) :
    bothB ψ (second t) a = secondB ψ t a := by
  rw [bothB, Matrix.of_apply, dif_neg (show ¬ (second t).val < 15 by unfold second; simp)]
  congr 1
  ext
  simp [second]

theorem split_row (i : Fin 22) : (∃ t, i = first t) ∨ (∃ t, i = second t) := by
  by_cases hi : i.val < 15
  · exact .inl ⟨⟨i.val,hi⟩,rfl⟩
  · refine .inr ⟨⟨i.val-15,by omega⟩, Fin.ext ?_⟩
    simp only [second]
    omega

def problem : Reduction 70 22 where
  v := V
  f := f
  Z := Z.real 70
  Omega := Omega.real 70
  fit := fit.real 22 70
  q := q L Xloc
  e := e L Xloc
  O := ordinary
  B := bothB
  H := fun ψ => Matrix.of (Gram979.Endpoint.gram ψ)

def HMean : Prop := ∀ (ψ : ℝ), 0 < ψ → ψ < 1 → ∀ (w : BHB.Weight) (i j : Fin 22),
  MomentLimit w.toHeightWeight (fun T z => (f ψ T z i * star (f ψ T z j)).re)
    (Gram979.Endpoint.gram ψ i j)

def HLimit : Prop := ∀ (i j : Fin 22),
  Tendsto (fun ψ => Gram979.Endpoint.gram ψ i j) (𝓝[<] 1) (𝓝 (Gram979.Endpoint.gram 1 i j))

theorem mixed (hRH : RiemannHypothesis) (X : Mixed979.XuTarget) (hGram : HMean)
    (ψ : ℝ) (hψ : 0 < ψ) (h1 : ψ < 1) (w : BHB.Weight) (i : Fin 22) (a : Fin 70) :
    MomentLimit w.toHeightWeight (fun T z => (f ψ T z i * star (V ψ T z a)).re)
      (bothB ψ i a) := by
  rcases split_row i with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [bothB_first]
    exact firstB_mean (inputsM_of_RH hRH) ψ hψ h1 w t a
  · rw [bothB_second]
    exact secondB_mean X hRH ψ hψ h1 w t a _ (hGram ψ hψ h1 w _ _)

theorem bothB_lim (i : Fin 22) (a : Fin 70) :
    Tendsto (fun ψ => bothB ψ i a) (𝓝[<] 1) (𝓝 (bothB 1 i a)) := by
  rcases split_row i with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · simp only [bothB_first]
    exact firstB_lim t a
  · simp only [bothB_second]
    exact secondB_lim t a

theorem conditions (hRH : RiemannHypothesis) (X : Mixed979.XuTarget)
    (hGram : HMean) (hlim : HLimit) : problem.Conditions where
  hZ := Z_posDef.posSemidef
  vanish := f_vanish
  good := fun ψ _ _ T _ z _ => good_point ψ T z
  bad := fun _ hψ h1 _ hT z _ => bad_point hψ h1 hT z
  word_mean := fun ψ hψ h1 w => ordinary_mean (inputs_of_RH hRH) ψ hψ h1 w.toHeightWeight
  mixed_mean := mixed hRH X hGram
  gram_mean := hGram
  qavg := fun ψ hψ h1 w => q_avg L Xloc (inputsM_of_RH hRH) regular xloc_short
    ψ hψ h1 w.toHeightWeight
  O_lim := ordinary_lim
  B_lim := bothB_lim
  H_lim := hlim
  e_lim := e_lim L Xloc regular

def κ : ℝ :=
  197330982474706958729601533343606977031629800518221358809689 /
  201562366658238881722503186528337920000000000000000000000000

theorem κ_margin : 979 / 1000 + 7 / 1000000 < κ := by
  rw [κ, ← score_exact]
  exact score_margin

def Claim (c : ℝ) : Prop :=
  (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (c - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T)) ∧
  (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (c - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T)

theorem conclude (hRH : RiemannHypothesis) (X : Mixed979.XuTarget)
    (hGram : HMean) (hlim : HLimit)
    (ho : ∀ a b, ordinary 1 a b = O.real 70 a b)
    (hh : ∀ i j, Gram979.Endpoint.gram 1 i j = H.real 22 i j)
    (hb1 : ∀ t a, firstB 1 t a = B.real 22 70 (first t) a)
    (hb2 : ∀ t a, secondB 1 t a = B.real 22 70 (second t) a)
    {c : ℝ} (hc : c ≤ κ) : Claim c := by
  have hO : problem.O 1 = O.real 70 := Matrix.ext ho
  have hH : problem.H 1 = H.real 22 := Matrix.ext hh
  have hB : problem.B 1 = B.real 22 70 := by
    apply Matrix.ext
    intro i a
    change bothB 1 i a = _
    rcases split_row i with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rw [bothB_first, hb1]
    · rw [bothB_second, hb2]
  apply problem.both_intervals (inputs_of_RH hRH) (conditions hRH X hGram hlim)
  rw [hO, hH, hB]
  exact hc.trans_eq score_exact.symm

end
end Joint979
