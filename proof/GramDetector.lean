import Low90.Fourth

/- Shared interface for the two derivative orders. The first constructor
   reduces definitionally to the original marked detector. -/
noncomputable section
open Distinct67.MarkedGram

namespace Gram979

inductive Order where
  | first
  | second
  deriving DecidableEq, Repr

def Order.n : Order → ℕ
  | .first => 1
  | .second => 2

def detector (ord : Order) (g : MarkedTap) (θ T : ℝ) (s : ℂ) : ℂ :=
  match ord with
  | .first => markedTapDetector g θ T s
  | .second =>
    deriv (deriv riemannZeta) s * MK.BHB.Bmol g θ T s / (Real.log T : ℂ)^2

@[simp] theorem detector_first (g : MarkedTap) (θ T : ℝ) (s : ℂ) :
    detector .first g θ T s = markedTapDetector g θ T s := rfl

theorem detector_second (g : MarkedTap) (θ T : ℝ) (s : ℂ) :
    detector .second g θ T s =
      deriv (deriv riemannZeta) s * MK.BHB.Bmol g θ T s / (Real.log T : ℂ)^2 := rfl

end Gram979
end
