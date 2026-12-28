/-
SPDX-License-Identifier: Apache-2.0
The dimensionless arithmetic functional and the two analytic interfaces.
-/
import MixedTable
import Identity979.Second

noncomputable section
namespace Mixed979
open Distinct67 MeasureTheory Filter Topology

def molCoef₂ (P : Polynomial ℝ) (r : ℕ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) *
    (if r = 0 then 1 else ∑ p ∈ k.primeFactors, (un T p)^r)

def ckn₂ (T : ℝ) (k n : ℕ) : ℝ :=
  let H := k / Nat.gcd k n
  let Z := n / Nat.gcd k n
  let u := un T Z
  let v := un T H
  let V := ∑ p ∈ Z.primeFactors, (un T p)^2
  let U := ∑ p ∈ Z.primeFactors, (un T p)^3
  (ArithmeticFunction.moebius H : ℝ) *
    (∏ p ∈ H.primeFactors, un T p / ((p:ℝ)-1)) *
    (row2 u v H.primeFactors.card + (if H = 1 then -u^3 + 2*u*V - U else 0))

def MM₂ (T : ℝ) (x a : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, ∑' n : ℕ, x k * a n / n * ckn₂ T k n

def MertensTarget : Prop :=
  ∀ (P : Polynomial ℝ) (r : ℕ), P.eval 0 = 0 → (r = 0 ∨ 2 ≤ r) →
    ∀ {θ : ℝ}, 0 < θ → θ < 1/2 → ∀ (d : ℕ) (K : (Fin d → ℝ) → ℝ),
    FnRegular K → FnSymm K →
    Tendsto (fun T => MM₂ T (molCoef₂ P r θ T) (WPD.kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P r θ d u))

def XuTarget : Prop :=
  RiemannHypothesis → ∀ (w : BHB.Weight) (P : Polynomial ℝ) (r : ℕ),
    P.eval 0 = 0 → (r = 0 ∨ 2 ≤ r) →
    ∀ {θ ψ : ℝ}, 0 < θ → θ < 1/2 → 0 < ψ → ψ < 1 →
    ∀ D_GG : ℝ, MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P r θ T z * star (detector₂ P r θ T z)).re) D_GG →
    ∀ (d : ℕ) (K : (Fin d → ℝ) → ℝ), FnRegular K → FnSymm K →
      (∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) →
    MomentLimit w.toHeightWeight
      (fun T z => (detector₂ P r θ T z * star (WPD.Xpoly (WPD.kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd₂ P r θ d u)

end Mixed979
end
