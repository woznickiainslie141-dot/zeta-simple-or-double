import Finite979.Detectors
import GramOrdered

/- The normalized Gram entry as a function of the common dilation. -/
namespace Gram979.Endpoint
noncomputable section

def part (i j : Fin 22) (θ : ℝ) (d : ℕ) : ℝ :=
  ((ord i).n.factorial : ℝ) * ((ord j).n.factorial : ℝ) *
    (fixedCoefficient (ord i).n (ord j).n d (tap i) (tap j) θ 1).re

def gram (ψ : ℝ) (i j : Fin 22) : ℝ :=
  scale i (ψ/2) * scale j (ψ/2) *
    (part i j (ψ/2) 0 + part i j (ψ/2) 1 + part j i (ψ/2) 1)

end
end Gram979.Endpoint
