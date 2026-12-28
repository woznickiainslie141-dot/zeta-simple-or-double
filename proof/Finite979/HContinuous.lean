import Finite979.HBridge
import Finite979.HResidue

/- Continuity of the normalized Gram matrix at the endpoint.  A fixed
   contour suffices after rescaling the five shifts in the lead term. -/
namespace Gram979.Residue
noncomputable section
open Filter Topology Distinct67.MarkedGram
set_option maxHeartbeats 480000

def leadModel (l r : MarkedTap) (θ : ℝ) : C(ℂ × ℂ × ℂ × ℂ × ℂ, ℂ) :=
  ⟨fun p => ordLead l r θ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
    continuous_ordLead l r θ⟩

def leadAlg (l r : MarkedTap) (θ : ℝ) : Alg :=
  (leadModel l r θ).comp ⟨fun p : Domain => (ε p, α p+β p, β p, τ p, β p), by fun_prop⟩

theorem op_leadAlg (i j d : ℕ) (l r : MarkedTap) (θ : ℝ) :
    op i j d (leadAlg l r θ) = fixedCoefficient i j d l r θ 1 := by
  rw [op_eq i j d (leadAlg l r θ) (fun e a b t => ordLead l r θ e (a+b) b t b) (fun _ => rfl),
    fixedCoefficient_eq]
  simp only [Lambda, inner, integrand, pull, R, ρ, Complex.ofReal_one, mul_one]

def dilated (l r : MarkedTap) : C(ℝ × Domain,ℂ) :=
  (leadModel l r 1).comp ⟨fun z : ℝ × Domain =>
    (ε z.2 * (z.1:ℂ), (α z.2 + β z.2) * (z.1:ℂ), β z.2 * (z.1:ℂ),
      τ z.2 * (z.1:ℂ), β z.2 * (z.1:ℂ)), by fun_prop⟩

theorem leadAlg_eq (l r : MarkedTap) {θ : ℝ} (hθ : 0 < θ) :
    leadAlg l r θ = (θ:ℂ)⁻¹ • (dilated l r).curry θ := by
  apply ContinuousMap.ext
  intro p
  have h := rescale_ordLead hθ l r 1 (ε p * θ) ((α p + β p) * θ)
    (β p * θ) (τ p * θ) (β p * θ)
  have hn : (θ:ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  simp only [mul_one, mul_div_cancel_right₀ _ hn] at h
  simp only [leadAlg, leadModel, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.curry_apply, dilated]
  exact h

theorem fixedCoefficient_lim (i j d : ℕ) (l r : MarkedTap) :
    Tendsto (fun ψ : ℝ => fixedCoefficient i j d l r (ψ/2) 1)
      (𝓝[<] 1) (𝓝 (fixedCoefficient i j d l r (1/2) 1)) := by
  have hψ : Tendsto (fun ψ : ℝ => ψ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hθ := hψ.div_const 2
  have ha := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hθ).inv₀
    (by norm_num)).smul ((dilated l r).curry.continuous.continuousAt.tendsto.comp hθ)
  rw [← op_leadAlg, leadAlg_eq _ _ (half_pos one_pos)]
  refine ((op i j d).continuous.continuousAt.tendsto.comp ha).congr' ?_
  filter_upwards [hψ.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with ψ hp
  simp only [Function.comp_apply, ← op_leadAlg, leadAlg_eq _ _ (half_pos
    (show (0:ℝ) < ψ from hp))]

end
end Gram979.Residue


namespace Gram979.Endpoint
open Filter Topology

theorem part_lim (i j : Fin 22) (d : ℕ) :
    Tendsto (fun ψ : ℝ => part i j (ψ/2) d) (𝓝[<] 1) (𝓝 (part i j (1/2) d)) :=
  tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
    (Residue.fixedCoefficient_lim (ord i).n (ord j).n d (tap i) (tap j)))

theorem gram_lim (i j : Fin 22) :
    Tendsto (fun ψ => gram ψ i j) (𝓝[<] 1) (𝓝 (gram 1 i j)) := by
  have hθ : Tendsto (fun ψ : ℝ => ψ/2) (𝓝[<] 1) (𝓝 (1/2)) :=
    (tendsto_id.div_const 2).mono_left nhdsWithin_le_nhds
  have hs (a : Fin 22) := (scale_cont a).continuousAt.tendsto.comp hθ
  exact ((hs i).mul (hs j)).mul (((part_lim i j 0).add
    (part_lim i j 1)).add (part_lim j i 1))

end Gram979.Endpoint
#print axioms Gram979.Endpoint.gram_lim
