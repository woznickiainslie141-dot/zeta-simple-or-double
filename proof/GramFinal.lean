import GramIntegral
import Finite979.HBridge

/- Evaluation on the 22 prescribed normalized detector rows. -/
noncomputable section

namespace Gram979.Endpoint

def row (i : Fin 22) : Row := ⟨ord i,tap i,tap_shape i⟩

theorem gram_mean (hRH : RiemannHypothesis) (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (w : BHB.Weight) (i j : Fin 22) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (f ψ T z i * star (f ψ T z j)).re) (gram ψ i j) := by
  have hm := (row i).moment (row j) hRH w (by linarith : 0 < ψ/2) (by linarith : ψ/2 < 1/2)
  apply (hm.const_mul (scale i (ψ/2) * scale j (ψ/2))).congr
  intro T z
  simp only [f,row,Row.value,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

#print axioms gram_mean
end Gram979.Endpoint
end
