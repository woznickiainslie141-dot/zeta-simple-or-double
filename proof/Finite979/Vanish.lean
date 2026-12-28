/-
Multiplicity controls both derivative orders for every marked taper. No RH
or moment hypothesis is used in this file.
-/
import GramDetector
import Finite979.VanishBase

namespace Gram979
open Distinct67.MarkedGram

theorem detector_eq_zero_of_order_lt_mult (ord : Order) (g : MarkedTap) (θ T : ℝ)
    (s : ℂ) (h : ord.n < Zeta23.zeroMult s) :
    detector ord g θ T s = 0 := by
  cases ord with
  | first =>
    have hd := zeta_iterated_eq_zero (s := s) (m := 1) h
    rw [iteratedDeriv_one] at hd
    simp only [detector_first, markedTapDetector, hd, zero_mul, zero_div]
  | second =>
    have hd := zeta_iterated_eq_zero (s := s) (m := 1 + 1) h
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hd
    simp only [detector_second, hd, zero_mul, zero_div]

theorem detector_eq_zero_of_mult_ge_three (ord : Order) (g : MarkedTap) (θ T : ℝ)
    (s : ℂ) (h : 3 ≤ Zeta23.zeroMult s) : detector ord g θ T s = 0 := by
  apply detector_eq_zero_of_order_lt_mult
  exact lt_of_lt_of_le (show ord.n < 3 by cases ord <;> decide) h

/-- The vanishing field of Finite979.Reduction.Conditions for arbitrary tap lists,
taper-length functions and complex row normalisations. -/
theorem scaled_vanish {k : ℕ} (ord : Fin k → Order) (tap : Fin k → MarkedTap)
    (scale : ℝ → ℝ → Fin k → ℂ) (θ : ℝ → ℝ) :
    ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ z : Zeta23.zetaZeroConfig.carrier,
      3 ≤ Zeta23.zeroMult z → ∀ i,
      scale ψ T i * detector (ord i) (tap i) (θ ψ) T z = 0 := by
  intro ψ _ _ T _ z hz i
  rw [detector_eq_zero_of_mult_ge_three _ _ _ _ _ hz, mul_zero]

end Gram979
