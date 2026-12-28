import GramDetector
import Low90.Core

/- The 22 tapers are dimensionless functions of log(y/k)/log y.
   Positive marks undo the negative sign in bMarked_markedMonoTap_theta.
   There is no additional factor θ^j in the standard normalization. -/
namespace Gram979.Endpoint
noncomputable section
open Distinct67.MarkedGram

def power (i : Fin 22) : ℕ :=
  [1,2,3,4,5,6,1,1,1,2,2,2,3,3,3,1,3,4,5,1,1,2].getD i.val 1

def mark (i : Fin 22) : ℕ :=
  [0,0,0,0,0,0,2,3,4,2,3,4,2,3,4,0,0,0,0,2,4,2].getD i.val 0

def ord (i : Fin 22) : Order := if i.val < 15 then .first else .second

theorem power_pos (i : Fin 22) : 1 ≤ power i :=
  (by decide +kernel : ∀ i : Fin 22, 1 ≤ power i) i

def tap (i : Fin 22) : MarkedTap :=
  if hr : mark i = 0 then stdMonoTap (power i) (power_pos i)
    else markedMonoTap (power i) (mark i) (power_pos i) (Nat.one_le_iff_ne_zero.mpr hr)

def scale (i : Fin 22) (θ : ℝ) : ℝ :=
  if mark i = 0 then (power i : ℝ) + 1 else -(6 * ((power i : ℝ) + 1) * θ ^ mark i)

def f (ψ T : ℝ) (z : ℂ) (i : Fin 22) : ℂ :=
  (scale i (ψ/2) : ℂ) * detector (ord i) (tap i) (ψ/2) T z

abbrev first (t : Fin 15) : Fin 22 := Fin.castLE (by decide) t
abbrev second (t : Fin 7) : Fin 22 := ⟨15 + t.val, by omega⟩

theorem ord_first (t : Fin 15) : ord (first t) = .first :=
  ite_eq_left t.isLt

theorem ord_second (t : Fin 7) : ord (second t) = .second :=
  ite_eq_right (by change ¬15 + t.val < 15; omega)

theorem scale_cont (i : Fin 22) : Continuous (scale i) := by
  unfold scale
  by_cases h : mark i = 0
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    fun_prop

theorem tap_shape (i : Fin 22) : (tap i).marks2 = [] := by
  unfold tap
  split <;> rfl

end
end Gram979.Endpoint
