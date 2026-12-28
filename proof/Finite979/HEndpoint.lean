import Finite979.HBox
import Finite979.HBridge
import Finite979.HGrid
import Finite979.HCv
import Finite979.HContinuous
import Raw979.HResult

/- Combine the public pair configurations and both tap normalizations. -/

namespace Gram979.Residue
noncomputable section
open Distinct67.MarkedGram Distinct67.MarkedGram.TPL Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

abbrev Shape := ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

theorem config_sum (r s : ℕ) (F : Shape) :
    ((pairConfigs (slot r) (slot s)).map fun (sg,L,u,v) =>
      sg • boxInt L u v F).sum =
    ((hConfigs r s).map fun (sg,L,u,v) =>
      sg • boxInt (common L) (slot u) (slot v) F).sum := by
  have he (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) :
      (X:Polynomial ℝ) * X^(i-1) * X^(j-1) = X^(i+j-1) := by
    rw [← pow_succ', ← pow_add, show i-1+1+(j-1)=i+j-1 by omega]
  have e1 : List.range 1 = [0] := rfl
  have e0 : List.range 0 = [] := rfl
  by_cases hr : r = 0 <;> by_cases hs : s = 0
  all_goals
    simp [pairConfigs, hConfigs, slot, common, hr, hs, subSplits, mergeDist, e1, e0,
      Complex.real_smul]
  all_goals try rw [he _ _ hr hs]
  all_goals ring

theorem box_ignore (L u : List (Polynomial ℝ)) (v : ℕ) (F : Shape) :
    boxInt L u (slot v) F =
      boxInt L u (slot v) (fun x y _ U V => F x y 0 U V) := by
  unfold slot
  split <;> rfl

end
end Gram979.Residue

namespace Gram979.Endpoint
noncomputable section
open Distinct67.MarkedGram Polynomial
set_option maxHeartbeats 800000

def tapCoeff (i : Fin 22) : ℝ :=
  if mark i = 0 then 1 / ((power i:ℝ)+1) else 1 / (6*((power i:ℝ)+1))

def signFactor (r : ℕ) : ℝ := (-1:ℝ)^(if r = 0 then 0 else 1 : ℕ) / 2^r

theorem scale_coeff (i : Fin 22) : scale i (1/2) * tapCoeff i = signFactor (mark i) := by
  by_cases h : mark i = 0
  · simp only [tapCoeff, scale, signFactor, h, ↓reduceIte, pow_zero]
    field_simp
  · simp only [tapCoeff, scale, signFactor, h, ↓reduceIte, pow_one, div_pow, one_pow]
    field_simp

theorem scale_mul (i j : Fin 22) :
    scale i (1/2) * scale j (1/2) * (tapCoeff i * tapCoeff j) =
      hScale (mark i) (mark j) := by
  rw [mul_mul_mul_comm, scale_coeff, scale_coeff, signFactor, signFactor,
    div_mul_div_comm, ← pow_add, ← pow_add]
  rfl

theorem tap_sum (i : Fin 22) (F : TapAtom → ℂ) (V : ℕ → ℂ)
    (h : ∀ (l : TapAtom) (c : ℝ) (r : ℕ),
      l.q = c • (X:Polynomial ℝ)^power i →
      l.ks = Residue.slot r → F l = (c:ℂ) * V r) :
    ((tap i).atoms.map F).sum = (tapCoeff i:ℂ) * V (mark i) := by
  by_cases hr : mark i = 0
  · simp only [tap, hr, ↓reduceDIte, MarkedTap.atoms, stdMonoTap, List.map_nil,
      List.append_nil, List.map_cons, List.sum_cons, List.sum_nil, add_zero]
    exact h _ _ _ (by simp [tapCoeff, hr, stdAtom]) rfl
  · have hz (a : TapAtom) (hq : a.q = 0) (hk : a.ks = []) : F a = 0 := by
      simpa using h a 0 0 (by rw [hq, zero_smul]) hk
    rw [tap, dite_eq_right hr]
    simp only [MarkedTap.atoms, markedMonoTap, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hz _ rfl rfl, zero_add]
    exact h _ _ _ (by simp [tapCoeff, hr, mk1Atom]) (by simp [mk1Atom, Residue.slot, hr])

end
end Gram979.Endpoint

/- Integrate the residue of each monomial to recover the finite moment formula. -/

namespace Gram979.Residue
noncomputable section
open MeasureTheory NormedSpace Distinct67.MarkedGram
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem phase_joint : Continuous (fun z : ℝ × ℝ => phase z.1 z.2) := by
  unfold phase
  fun_prop

def convTerm (k a t q : ℕ) (x y Y u : ℝ) : Alg :=
  (Y-2*u)^q • (poly 1 a 0 t k * exp (u • σ) * phase x y)

theorem conv_cont (k a t q : ℕ) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      convTerm k a t q z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  unfold convTerm phase
  fun_prop

theorem conv_cont_at (k a t q : ℕ) (x y Y : ℝ) : Continuous (convTerm k a t q x y Y) :=
  (conv_cont k a t q).comp (show Continuous fun u : ℝ => ((x,y,Y),u) by fun_prop)

def segment (k a t p q : ℕ) (x y X Y : ℝ) : Alg :=
  (X^p/2) • (Y^q • (poly 0 a 0 t k * phase x y) +
    ∫ u in (0:ℝ)..(Y/2), convTerm k a t q x y Y u)

theorem segment_cont (k a t p q : ℕ) :
    Continuous (fun z : Vars => segment k a t p q z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ =>
      ∫ u in (0:ℝ)..(z.2.2/2), convTerm k a t q z.1 z.2.1 z.2.2 u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : ℝ × ℝ × ℝ => convTerm k a t q z.1 z.2.1 z.2.2)
      (conv_cont _ _ _ _) (by fun_prop)
  unfold segment
  have hX : Continuous (fun z : Vars => z.2.2.1^p/2) := by fun_prop
  have hY : Continuous (fun z : Vars => z.2.2.2^q) := by fun_prop
  have hg : Continuous (fun z : Vars => poly 0 a 0 t k * phase z.1 z.2.1) := by
    unfold phase
    fun_prop
  exact hX.smul ((hY.smul hg).add (hc.comp
    (show Continuous fun z : Vars => (z.1,z.2.1,z.2.2.2) by fun_prop)))

theorem segment_cont_at (k a t p q : ℕ) (x y U V : ℝ) :
    Continuous (fun v : ℝ => segment k a t p q x y (1-U-v) (1-V-v)) :=
  (segment_cont k a t p q).comp (show Continuous fun v : ℝ => (x,y,1-U-v,1-V-v) by fun_prop)

def base (k a t p q : ℕ) : C(Vars,Alg) :=
  ⟨fun z => ∫ v in (0:ℝ)..(1-max z.2.2.1 z.2.2.2),
    segment k a t p q z.1 z.2.1 (1-z.2.2.1-v) (1-z.2.2.2-v),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : Vars => fun v : ℝ =>
        segment k a t p q z.1 z.2.1 (1-z.2.2.1-v) (1-z.2.2.2-v))
      ((segment_cont _ _ _ _ _).comp (show Continuous fun z : Vars × ℝ =>
        (z.1.1,z.1.2.1,1-z.1.2.2.1-z.2,1-z.1.2.2.2-z.2) by fun_prop))
      (by fun_prop)⟩

def full (m n : ℕ) : C(Vars,Alg) :=
  ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) => (c*b) • base k a t p q).sum).sum

def packetAlg (m n r s : ℕ) : Alg := hScale r s • configs r s (full m n)

def gWeight (i j d k a t E h pa pb : ℕ) : ℝ :=
  hWeight i j d k a t E h pa pb *
    ((-1:ℝ)^pa / (2^(1+pa+pb) * (pa.factorial:ℝ) * (pb.factorial:ℝ)))

def fieldVal (i j d k a t E h : ℕ) (x y : ℝ) : ℝ :=
  ∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7,
    gWeight i j d k a t E h pa pb * (x^pa * y^pb)

def fieldMap (i j d k a t E h p q : ℕ) : C(Vars,ℝ) :=
  ∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7,
    gWeight i j d k a t E h pa pb • basis pa pb p q

def betaVal (q h : ℕ) : ℝ :=
  (q.factorial:ℝ) / (2^(h+1) * ((q+(h+1)).factorial:ℝ))

theorem fieldMap_apply (i j d k a t E h p q : ℕ) (z : Vars) :
    fieldMap i j d k a t E h p q z =
      fieldVal i j d k a t E h z.1 z.2.1 * I_mono p q z.2.2.1 z.2.2.2 := by
  simp only [fieldMap, fieldVal, ContinuousMap.sum_apply, ContinuousMap.smul_apply, basis,
    ContinuousMap.coe_mk, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem fieldMap_mom (i j d k a t E h p q r s h0 : ℕ) :
    mom r s (fieldMap i j d k a t E h p (q+h0)) =
      hGrid i j d k a t p q r s h0 E h := by
  simp only [fieldMap, gWeight, map_sum, map_smul, smul_eq_mul, mom_basis, hGrid, range_sum]

variable {i j d : ℕ}

theorem twice_field (i j d k a t E h : ℕ) (x y : ℝ) :
    (∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7,
      hWeight i j d k a t E h pa pb * (coeff (-x/2) pa * coeff (y/2) pb)) =
    2 * fieldVal i j d k a t E h x y := by
  simp only [fieldVal, Finset.mul_sum, grid_coeff]
  refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun pb _ => ?_
  unfold gWeight
  ring

theorem reOp_flat (ho : Orders i j d) (k a t : ℕ) (x y : ℝ) :
    reOp i j d (poly 0 a 0 t k * phase x y) = 2 * fieldVal i j d k a t 0 0 x y := by
  have h := phase_rule ho k a t 0 0 x y
  rw [pow_zero, mul_one, twice_field] at h
  exact h

theorem reOp_conv (ho : Orders i j d) (k a t q : ℕ) (x y Y u : ℝ) :
    reOp i j d (convTerm k a t q x y Y u) =
      ∑ h ∈ Finset.range 7, (coeff u h * (Y-2*u)^q) *
        (2 * fieldVal i j d k a t 1 h x y) := by
  rw [convTerm, map_smul, smul_eq_mul, conv_phase_rule ho, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [twice_field]
  ring

theorem reOp_int_conv (ho : Orders i j d) (k a t q : ℕ) (x y Y : ℝ) :
    reOp i j d (∫ u in (0:ℝ)..(Y/2), convTerm k a t q x y Y u) =
      ∑ h ∈ Finset.range 7, betaVal q h * Y^(q+(h+1)) *
        (2 * fieldVal i j d k a t 1 h x y) := by
  rw [← (reOp i j d).intervalIntegral_comp_comm
    ((conv_cont_at k a t q x y Y).intervalIntegrable _ _)]
  simp only [reOp_conv ho, coeff]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_mul_const, int_coeff]
    rfl
  · intro h _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem reOp_segment (ho : Orders i j d) (k a t p q : ℕ) (x y X Y : ℝ) :
    reOp i j d (segment k a t p q x y X Y) =
      fieldVal i j d k a t 0 0 x y * (X^p * Y^q) +
      ∑ h ∈ Finset.range 7, (betaVal q h * fieldVal i j d k a t 1 h x y) *
        (X^p * Y^(q+(h+1))) := by
  rw [segment, map_smul, map_add, map_smul, reOp_flat ho, reOp_int_conv ho,
    smul_eq_mul, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun h _ => ?_
    ring

theorem reOp_base (ho : Orders i j d) (k a t p q : ℕ) :
    atMap (reOp i j d) (base k a t p q) =
      fieldMap i j d k a t 0 0 p q +
      ∑ h ∈ Finset.range 7, betaVal q h • fieldMap i j d k a t 1 h p (q+(h+1)) := by
  ext z
  rcases z with ⟨x,y,U,V⟩
  change reOp i j d (∫ v in (0:ℝ)..(1-max U V),
    segment k a t p q x y (1-U-v) (1-V-v)) = _
  rw [← (reOp i j d).intervalIntegral_comp_comm
    ((segment_cont_at k a t p q x y U V).intervalIntegrable _ _)]
  simp only [reOp_segment ho, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, fieldMap_apply, smul_eq_mul]
  have hc (h : ℕ) : Continuous (fun v : ℝ =>
      betaVal q h * fieldVal i j d k a t 1 h x y *
        ((1-U-v)^p * (1-V-v)^(q+(h+1)))) := by fun_prop
  have hf : Continuous (fun v : ℝ =>
      fieldVal i j d k a t 0 0 x y * ((1-U-v)^p * (1-V-v)^q)) := by fun_prop
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun h _ => hc h).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun h _ => (hc h).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, I_mono, mul_assoc]

theorem reOp_inner (ho : Orders i j d) (k a t p q r s : ℕ) :
    mom r s (atMap (reOp i j d) (base k a t p q)) =
      hInner i j d k a t p q r s := by
  have hz := fieldMap_mom i j d k a t 0 0 p q r s 0
  rw [Nat.add_zero] at hz
  rw [reOp_base ho, map_add, map_sum, hz,
    hInner, range_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, smul_eq_mul, fieldMap_mom]
  rfl

theorem reOp_packet (ho : Orders i j d) (m n r s : ℕ) :
    reOp i j d (packetAlg m n r s) = hPacket i j d m n r s := by
  rw [packetAlg, map_smul, smul_eq_mul, configs_map, ← mom_apply]
  simp only [full, hPacket, hLeft, hRight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_add, map_zero, map_smul, smul_eq_mul, reOp_inner ho]

end
end Gram979.Residue

/- Point evaluation transports the Banach-algebra kernel to the ordered
   two-taper integral from the explicit formula. -/
namespace Gram979.Residue
noncomputable section
open MeasureTheory Distinct67.MarkedGram Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

def atPoint (P : Domain) : Alg →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ P

theorem eval_exp (P : Domain) (f : Alg) :
    (NormedSpace.exp f) P = Complex.exp (f P) := by
  let M : Alg →+* ℂ :=
    { toFun := fun F => F P
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp M (atPoint P).continuous f

theorem eval_phase (P : Domain) (x y : ℝ) :
    phase x y P =
      Complex.exp (-(ε P + β P) * (((1/2:ℝ) * x : ℝ) : ℂ)) *
      (1 - BHB.MTP.msh (ε P) (α P+β P) (β P) (τ P) (β P) ((1/2)*y)) := by
  simp only [phase, ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.neg_apply,
    ContinuousMap.sub_apply, ContinuousMap.one_apply, eval_exp, ContinuousMap.smul_apply,
    Complex.real_smul, σ, BHB.MTP.msh, sub_self, zero_mul, Complex.exp_zero]
  push_cast
  ring_nf

def wave (q : ℕ) (e b : ℂ) (Y : ℝ) : ℂ :=
  (Y:ℂ)^q + e * ∫ u in (0:ℝ)..(Y/2), Complex.exp ((e+b)*u) * ((Y-2*u:ℝ):ℂ)^q

theorem eval_segment (P : Domain) (k a t p q : ℕ) (x y X Y : ℝ) :
    segment k a t p q x y X Y P =
    ((X:ℂ)^p/2) * ((α P)^a * (τ P)^t * (σ P)^k * phase x y P) *
      wave q (ε P) (β P) Y := by
  have hc : (∫ u in (0:ℝ)..(Y/2), convTerm k a t q x y Y u) P =
      (α P)^a * (τ P)^t * (σ P)^k * phase x y P * (ε P *
        ∫ u in (0:ℝ)..(Y/2), Complex.exp ((ε P+β P)*u) * ((Y-2*u:ℝ):ℂ)^q) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    change atPoint P (∫ u in (0:ℝ)..(Y/2), convTerm k a t q x y Y u) = _
    rw [← (atPoint P).intervalIntegral_comp_comm
      ((conv_cont_at k a t q x y Y).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change convTerm k a t q x y Y u P = _
    simp only [convTerm, poly, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.smul_apply, Complex.real_smul, eval_exp, σ, ContinuousMap.add_apply,
      pow_one, pow_zero, Complex.ofReal_pow, ContinuousMap.one_apply]
    rw [mul_comm (u:ℂ)]
    ring
  rw [segment, ContinuousMap.smul_apply, ContinuousMap.add_apply, hc]
  simp only [poly, wave, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.smul_apply, Complex.real_smul, pow_zero, ContinuousMap.one_apply]
  push_cast
  ring

theorem qfull_wave (n : ℕ) (e a b t : ℂ) (Y : ℝ) :
    qfull n e a b t Y =
      2*(n:ℂ) * wave (n-1) e b Y + (a+t) * wave n e b Y +
      a*t/(2*((n:ℂ)+1)) * wave (n+1) e b Y := by
  let W (q : ℕ) (u : ℝ) := Complex.exp ((e+b)*u) * ((Y-2*u:ℝ):ℂ)^q
  have hc (c : ℂ) (q : ℕ) : Continuous (fun u => c * W q u) := by unfold W; fun_prop
  have hi : (∫ u in (0:ℝ)..(Y/2), Complex.exp ((e+b)*u) * qflat n a t (Y-2*u)) =
      (∫ u in (0:ℝ)..(Y/2), 2*(n:ℂ) * W (n-1) u + (a+t) * W n u +
        a*t/(2*((n:ℂ)+1)) * W (n+1) u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold W qflat
    ring
  have hsum : Continuous (fun u => 2*(n:ℂ) * W (n-1) u + (a+t) * W n u) :=
    (hc _ _).add (hc _ _)
  rw [intervalIntegral.integral_add (hsum.intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  rw [qfull, hi]
  unfold W qflat wave
  ring

def sample (P : Domain) (x y U V : ℝ) (k a t p q : ℕ) : C(ℝ,ℂ) :=
  ⟨fun v => segment k a t p q x y (1-U-v) (1-V-v) P,
    (atPoint P).continuous.comp (segment_cont_at _ _ _ _ _ _ _ _ _)⟩

def integrate (c : ℝ) : C(ℝ,ℂ) →ₗ[ℝ] ℂ where
  toFun f := ∫ v in (0:ℝ)..c, f v
  map_add' f g := intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
    (g.continuous.intervalIntegrable _ _)
  map_smul' r f := intervalIntegral.integral_smul r f

def sampleSum (P : Domain) (x y U V : ℝ) (m n : ℕ) : C(ℝ,ℂ) :=
  ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) => (c*b) • sample P x y U V k a t p q).sum).sum

theorem eval_full (P : Domain) (x y U V : ℝ) (m n : ℕ) :
    full m n (x,y,U,V) P = ∫ v in (0:ℝ)..(1-max U V), sampleSum P x y U V m n v := by
  let L : C(Vars,Alg) →L[ℝ] ℂ :=
    (atPoint P).comp (ContinuousMap.evalCLM ℝ (x,y,U,V))
  have hb (k a t p q : ℕ) : L (base k a t p q) =
      integrate (1-max U V) (sample P x y U V k a t p q) :=
    ((atPoint P).intervalIntegral_comp_comm
      ((segment_cont_at k a t p q x y U V).intervalIntegrable _ _)).symm
  change L (full m n) = integrate (1-max U V) (sampleSum P x y U V m n)
  simp only [full, sampleSum, hLeft, hRight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_zero, map_add, map_smul, hb]

def leftVal (m : ℕ) (S : ℂ) (X : ℝ) : ℂ :=
  2*(m:ℂ)*(X:ℂ)^(m-1) + S*(X:ℂ)^m

theorem sampleSum_eval (P : Domain) (x y U V : ℝ) (m n : ℕ) (v : ℝ) :
    sampleSum P x y U V m n v =
      (phase x y P / 2) * (leftVal m (σ P) (1-U-v) *
        qfull n (ε P) (α P) (β P) (τ P) (1-V-v)) := by
  rw [qfull_wave]
  simp only [sampleSum, hLeft, hRight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    Complex.real_smul, sample, ContinuousMap.coe_mk, eval_segment, pow_zero, pow_one, leftVal]
  push_cast
  ring

theorem U0_half (c b : ℝ) (m n : ℕ) (hn : 1 ≤ n) (e a w t : ℂ)
    (U V : ℝ) (hU : U ≤ 1) (hV : V ≤ 1) :
    U0Pair (c • (X : Polynomial ℝ)^m) (b • (X : Polynomial ℝ)^n)
      (1/2) e (a+w) w t w ((1/2)*U) ((1/2)*V) =
    ((c:ℂ)*b/2) * ∫ v in (0:ℝ)..(1-max U V),
      leftVal m (e+w) (1-U-v) * qfull n e a w t (1-V-v) := by
  let F : ℝ → ℂ := fun u =>
    AAmPoly (c • (X : Polynomial ℝ)^m) (1/2) (e+w) ((1/2)-(1/2)*U-u) *
    QQmPoly (b • (X : Polynomial ℝ)^n) (1/2) e (a+w) w t w ((1/2)-(1/2)*V-u)
  have he : 1/2 - max ((1/2)*U) ((1/2)*V) = (1-max U V)/2 := by
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hf : (∫ v in (0:ℝ)..(1-max U V), F (v/2)) =
      (2:ℝ) • ∫ u in (0:ℝ)..((1-max U V)/2), F u := by
    rw [intervalIntegral.integral_comp_div F (by norm_num : (2:ℝ) ≠ 0), zero_div]
  have hv : (∫ v in (0:ℝ)..(1-max U V), F (v/2)) =
      (c:ℂ)*b * ∫ v in (0:ℝ)..(1-max U V),
        leftVal m (e+w) (1-U-v) * qfull n e a w t (1-V-v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (sub_nonneg.mpr (max_le hU hV))] at hv
    have hs : (0:ℝ) ≤ 1/2 - (1/2)*V - v/2 := by
      linarith only [hv.2, le_max_right U V]
    unfold F
    rw [left_formula, right_formula _ _ hn _ _ _ _ hs,
      show 2*(1/2-1/2*U-v/2) = 1-U-v by ring,
      show 2*(1/2-1/2*V-v/2) = 1-V-v by ring]
    unfold leftVal
    ring
  rw [U0Pair, he]
  rw [hf, Complex.real_smul, Complex.ofReal_ofNat] at hv
  change (∫ u in (0:ℝ)..((1-max U V)/2), F u) = _
  linear_combination hv / 2

theorem CoreKernel2_eq (P : Domain) (c b : ℝ) (m n : ℕ) (hn : 1 ≤ n)
    (x y U V : ℝ) (hU : U ≤ 1) (hV : V ≤ 1) :
    CoreKernel2 (c • (X : Polynomial ℝ)^m) (b • (X : Polynomial ℝ)^n)
      (1/2) (ε P) (α P+β P) (β P) (τ P) (β P) x y 0 U V =
      ((c:ℂ)*b) * full m n (x,y,U,V) P := by
  rw [CoreKernel2, U0_half _ _ _ _ hn _ _ _ _ _ _ hU hV, ← eval_phase,
    eval_full]
  have h0 (e a w t : ℂ) : BHB.MTP.msh e (a+w) w t w ((1/2)*0) = 0 := by
    simp [BHB.MTP.msh]
  simp only [sampleSum_eval, intervalIntegral.integral_const_mul, σ,
    ContinuousMap.add_apply, h0]
  ring

end
end Gram979.Residue

/- Identify the contour function with the prescribed taps. -/

namespace Gram979.Residue
noncomputable section
open Distinct67.MarkedGram Distinct67.MarkedGram.TPL Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem box_kernel (P : Domain) (c b : ℝ) (m n : ℕ) (hn : 1 ≤ n)
    (L : List ℕ) (u v : ℕ) :
    boxInt (common L) (slot u) (slot v)
      (CoreKernel2 (c • (X : Polynomial ℝ)^m) (b • (X : Polynomial ℝ)^n)
        (1/2) (ε P) (α P+β P) (β P) (τ P) (β P)) =
      ((c:ℂ)*b) * box L u v (atMap (atPoint P) (full m n)) := by
  rw [box_ignore, box, boxInt_mul_left]
  refine boxInt_congr_on _ _ _ fun x y _ U V _ _ _ hu hv => ?_
  exact CoreKernel2_eq P c b m n hn x y U V hu.2 hv.2

theorem atom_eval (P : Domain) (l z : TapAtom) (c b : ℝ) (m n r s : ℕ)
    (hn : 1 ≤ n)
    (hl : l.q = c • (X:Polynomial ℝ)^m) (hl' : l.ks = slot r)
    (hz : z.q = b • (X:Polynomial ℝ)^n) (hz' : z.ks = slot s) :
    SSleadAtom l z (1/2) (ε P) (α P+β P) (β P) (τ P) (β P) =
      ((c:ℂ)*b) * atPoint P (configs r s (full m n)) := by
  rw [SSleadAtom, hl, hl', hz, hz', config_sum, configs_map]
  unfold configs
  induction hConfigs r s with
  | nil => simp
  | cons v vs ih =>
    rcases v with ⟨sg,L,u,v⟩
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [box_kernel P c b m n hn, Complex.real_smul]
    ring

end
end Gram979.Residue

namespace Gram979.Endpoint
noncomputable section
open Distinct67.MarkedGram
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem lead_at (i j : Fin 22) (P : Residue.Domain) :
    Residue.leadAlg (tap i) (tap j) (1/2) P =
      ((tapCoeff i:ℂ) * tapCoeff j) *
      Residue.atPoint P (Residue.configs (mark i) (mark j)
        (Residue.full (power i) (power j))) := by
  let V (r s : ℕ) := Residue.atPoint P
    (Residue.configs r s (Residue.full (power i) (power j)))
  let F (l z : TapAtom) := SSleadAtom l z (1/2) (Residue.ε P)
    (Residue.α P+Residue.β P) (Residue.β P) (Residue.τ P) (Residue.β P)
  change ((tap i).atoms.map fun l => ((tap j).atoms.map (F l)).sum).sum =
    ((tapCoeff i:ℂ) * tapCoeff j) * V (mark i) (mark j)
  rw [mul_assoc]
  refine tap_sum i _ (fun r => (tapCoeff j:ℂ) * V r (mark j)) ?_
  intro l c r hl hl'
  rw [mul_left_comm]
  refine tap_sum j _ (fun s => (c:ℂ) * V r s) ?_
  intro z b s hz hz'
  rw [mul_left_comm, ← mul_assoc]
  exact Residue.atom_eval P l z c b (power i) (power j) r s (power_pos j) hl hl' hz hz'

theorem packet_eq (i j : Fin 22) :
    Residue.packetAlg (power i) (power j) (mark i) (mark j) =
      (scale i (1/2) * scale j (1/2)) • Residue.leadAlg (tap i) (tap j) (1/2) := by
  apply ContinuousMap.ext
  intro P
  rw [Residue.packetAlg, ContinuousMap.smul_apply, ContinuousMap.smul_apply, lead_at,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, scale_mul]
  rfl

theorem order_le_two (i : Fin 22) : (ord i).n ≤ 2 := by
  cases ord i <;> decide

theorem scaled_part_eq (i j : Fin 22) (d : ℕ) (hd : d ≤ 1) :
    scale i (1/2) * scale j (1/2) * part i j (1/2) d =
      ((ord i).n.factorial:ℝ) * ((ord j).n.factorial:ℝ) *
        hPacket (ord i).n (ord j).n d (power i) (power j) (mark i) (mark j) := by
  have ho : Residue.Orders (ord i).n (ord j).n d :=
    ⟨order_le_two i,order_le_two j,hd⟩
  rw [← Residue.reOp_packet ho, packet_eq, map_smul, smul_eq_mul, part,
    ← Residue.op_leadAlg]
  unfold Residue.reOp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply]
  ring

theorem gram_formula (i j : Fin 22) :
    gram 1 i j = hGram (ord i).n (ord j).n (power i) (power j) (mark i) (mark j) := by
  rw [gram, mul_add, mul_add, scaled_part_eq i j 0 (by decide),
    scaled_part_eq i j 1 (by decide), mul_comm (scale i _) (scale j _),
    scaled_part_eq j i 1 (by decide), hGram]
  ring

end
end Gram979.Endpoint

/- Match all ordered entries to the exact table. -/

namespace Gram979.Endpoint

theorem gram_eq (i j : Fin 22) : gram 1 i j = Finite979.H.real 22 i j :=
  (gram_formula i j).trans (hGram_eq i j)

end Gram979.Endpoint

#print axioms Gram979.Endpoint.gram_eq
#print axioms Gram979.Endpoint.gram_lim
