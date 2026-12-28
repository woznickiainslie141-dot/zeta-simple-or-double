/- Mixed moment for a dimensionless, positively marked taper.
   The unmarked row has r = 0. The public markedBmol includes a minus
   sign and markedBmolMono includes θ^j. Here P = X^j on every row.
   Depends on Distinct67 by Kristian Muri Knausgård, Apache-2.0. -/
import Low90.Core

noncomputable section
namespace Mixed979
open Distinct67 MeasureTheory

def taperMoment (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), v ^ r * Ptilde P θ (s + v)

def part₂ (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) (s y V U w : ℝ) : ℝ :=
  let D := Ptilde P θ s * (y^2 - 2*y^3/3 + 2*y*V - U - 1/3)
    + (y^2 - 1) * taperMoment P θ 0 s
  if r = 0 then D else
    w * D + (y^2 - 1) * taperMoment P θ r s
      + ((r : ℝ) - 1) / ((r : ℝ) + 1) * taperMoment P θ (r+1) s
      - ((r : ℝ) - 1) / (3 * ((r : ℝ) + 2)) * taperMoment P θ (r+2) s

def Dd₂ (P : Polynomial ℝ) (r : ℕ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    part₂ P θ r (∑ i ∈ S, u i) (∑ i ∈ Sᶜ, u i) (∑ i ∈ Sᶜ, u i ^ 2)
      (∑ i ∈ Sᶜ, u i ^ 3) (∑ i ∈ S, u i ^ r)

def Delta₂ (P : Polynomial ℝ) (r : ℕ) (θ ψ : ℝ) (K : Kern) : ℝ :=
  ∑' d : ℕ, (d.factorial : ℝ)⁻¹ *
    ∫ u in Set.Ici (0 : Fin d → ℝ), (K.dilate ψ).f d u * Dd₂ P r θ d u

def mol₂ (P : Polynomial ℝ) (r : ℕ) (θ T : ℝ) (z : ℂ) : ℂ :=
  if r = 0 then Bmol P θ T z
  else -MarkedMixed.markedBmol P (Polynomial.X ^ r) θ T z

def detector₂ (P : Polynomial ℝ) (r : ℕ) (θ T : ℝ) (z : ℂ) : ℂ :=
  deriv (deriv riemannZeta) z * mol₂ P r θ T z / (Real.log T : ℂ)^2

end Mixed979
end
