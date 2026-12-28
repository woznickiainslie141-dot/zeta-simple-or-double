/-
The ordered contour residue at the endpoint.  The outer contour is the
square for ε. The four shifts passed to the public kernel are a+b, b, t, b.
-/
import Raw979.HFormula
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace Gram979.Residue
noncomputable section
open MeasureTheory Complex BHB.MTP
open scoped Real BigOperators
set_option maxHeartbeats 1400000

def ρ : ℝ := 1/50/2
def R : ℝ := 4*(1/50)
theorem ρ_pos : 0 < ρ := by norm_num [ρ]
theorem R_pos : 0 < R := by norm_num [R]

theorem outside {e : ℂ} (he : e ∈ sqBdy R) : 3 * ρ < ‖e‖ := by
  have h : R ≤ ‖e‖ := by
    change max |e.re| |e.im| = R at he
    rw [← he]
    exact max_le (abs_re_le_norm _) (abs_im_le_norm _)
  exact lt_of_lt_of_le (by norm_num [ρ,R]) h

theorem dominates {e z : ℂ} (he : ρ < ‖e‖) (hz : ‖z‖ ≤ ρ) : e + z ≠ 0 := by
  intro h
  have := eq_neg_of_add_eq_zero_left h
  rw [this, norm_neg] at he
  exact not_lt.mpr hz he

theorem outside_add {e b : ℂ} (he : 3 * ρ < ‖e‖) (hb : ‖b‖ ≤ ρ) :
    ρ < ‖e+b‖ := by
  have h := norm_sub_le (e+b) b
  rw [add_sub_cancel_right] at h
  linarith only [h, he, hb, ρ_pos]

theorem shifted_diff {e : ℂ} (he : ρ < ‖e‖) (P : ℤ) :
    DifferentiableOn ℂ (fun z => (e+z)^P) (Metric.closedBall (0 : ℂ) ρ) := by
  exact ((differentiableOn_const e).add differentiableOn_id).zpow
    (Or.inl fun z hz => dominates he (by simpa using hz))

theorem cc_mul_pow (n m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) :
    cc ρ n (fun z => z^m * f z) = if m ≤ n then cc ρ (n-m) f else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero =>
      rw [cc_zero_eq ρ_pos (show DifferentiableOn ℂ (fun z => z^(m+1)*f z) _ from ((differentiableOn_id.pow _).mul hf))]
      simp
    | succ n =>
      simp only [pow_succ', mul_assoc, cc_succ_mul_id, ih, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]

theorem bin0 (P : ℤ) : hBin P 0 = 1 := by
  unfold hBin
  split <;> simp

theorem bin1 (P : ℤ) : hBin P 1 = (P : ℝ) := by
  unfold hBin
  by_cases h : 0 ≤ P
  · rw [ite_eq_left h, Nat.choose_one_right, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [ite_eq_right h]
    rw [show 1 + (-P).toNat - 1 = (-P).toNat by omega]
    rw [pow_one, Nat.choose_one_right, ← Int.cast_natCast, Int.toNat_of_nonneg
      (by omega : 0 ≤ -P), Int.cast_neg]
    ring

theorem bin2 (P : ℤ) : hBin P 2 = (P : ℝ) * (P - 1) / 2 := by
  unfold hBin
  by_cases h : 0 ≤ P
  · rw [ite_eq_left h, Nat.cast_choose_two, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [ite_eq_right h]
    rw [show 2 + (-P).toNat - 1 = (-P).toNat + 1 by omega, Nat.cast_choose_two]
    rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg
      (by omega : 0 ≤ -P), Int.cast_neg]
    ring

theorem cc_zpow (n : ℕ) (hn : n ≤ 2) (P : ℤ) {e : ℂ} (he : ρ < ‖e‖) :
    cc ρ n (fun z => (e+z)^P) = (hBin P n : ℂ) * e^(P - (n:ℤ)) := by
  have he0 : e ≠ 0 := norm_pos_iff.mp (ρ_pos.trans he)
  rw [cc_eq_iteratedDeriv ρ_pos n (shifted_diff he P),
    iteratedDeriv_comp_const_add n (fun z : ℂ => z^P) e]
  simp only [add_zero]
  interval_cases n
  · simp [bin0]
  · simp [bin1, iteratedDeriv_one, deriv_zpow]
  · rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_zpow',
      ((hasDerivAt_zpow (P-1) e (Or.inl he0)).const_mul (P:ℂ)).deriv]
    rw [show (1+1:ℕ) = 2 by rfl, bin2, show P - 1 - 1 = P - (2:ℕ) by omega]
    norm_num
    ring

def weight (n : ℕ) (x : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * deriv (circleMap 0 ρ) x / circleMap 0 ρ x ^ (n+1)

theorem cc_weight (n : ℕ) (f : ℂ → ℂ) :
    cc ρ n f = ∫ x in (0:ℝ)..(2*π), weight n x * f (circleMap 0 ρ x) := by
  unfold cc circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [smul_eq_mul, weight]
  ring

theorem cc_swap (i j : ℕ) (f : ℂ → ℂ → ℂ)
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2)
      (Metric.sphere (0:ℂ) ρ ×ˢ Metric.sphere (0:ℂ) ρ)) :
    cc ρ i (fun a => cc ρ j (f a)) = cc ρ j (fun b => cc ρ i (fun a => f a b)) := by
  simp_rw [cc_weight j]
  let g := fun (x : ℝ) (a : ℂ) => weight j x * f a (circleMap 0 ρ x)
  have hg : ContinuousOn (fun p : ℝ × ℂ => g p.1 p.2)
      (Set.Icc (0:ℝ) (2*π) ×ˢ Metric.sphere (0:ℂ) ρ) := by
    have hw : Continuous (weight j) := by
      have hd : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I :=
        funext (fun θ => deriv_circleMap 0 ρ θ)
      unfold weight
      rw [hd]
      exact (continuous_const.mul ((continuous_circleMap _ _).mul continuous_const)).div
        ((continuous_circleMap _ _).pow _) (fun _ => pow_ne_zero _ (circleMap_ne_center ρ_pos.ne'))
    exact (hw.comp continuous_fst).continuousOn.mul
      (hf.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.2, circleMap 0 ρ p.1)).continuousOn
        (fun p hp => ⟨hp.2, circleMap_mem_sphere 0 ρ_pos.le _⟩))
  rw [SQ.cc_intervalIntegral ρ_pos i (by positivity) hg]
  simp only [g, cc_const_mul]



abbrev Fn := ℂ → ℂ → ℂ → ℂ → ℂ

def inner (i j d : ℕ) (F : Fn) (e : ℂ) : ℂ :=
  cc ρ i fun a => cc ρ j fun b => cc ρ d fun t =>
    Zl e (a+b) b t * F e a b t

def Lambda (i j d : ℕ) (F : Fn) : ℂ :=
  (2 * π * I)⁻¹ * sqInt R (fun e => exp e * inner i j d F e)

def mono (E A B T K : ℕ) : Fn :=
  fun e a b t => e^E * a^A * b^B * t^T * (e+b)^K

def deg (i d A T K : ℕ) : ℤ := (K:ℤ) - 1 - (((i-A)+(d-T) : ℕ):ℤ)
def ord (i j d E A B T K : ℕ) : ℤ :=
  ((j-B : ℕ):ℤ) - deg i d A T K - E

theorem cc_pow_inv (n u : ℕ) {S : ℂ} (hS : ρ < ‖S‖) :
    cc ρ n (fun z => z^u * (S+z)⁻¹) = if u ≤ n then (-1)^(n-u) / S^(n-u+1) else 0 := by
  have hd : DifferentiableOn ℂ (fun z => (S+z)⁻¹) (Metric.closedBall (0:ℂ) ρ) := by
    simpa using shifted_diff hS (-1)
  rw [cc_mul_pow n u _ hd, cc_inv_add ρ_pos _ hS]

def fac (d E B T K : ℕ) (e b : ℂ) : ℂ :=
  (-1)^(d-T) * (e^E/e) * b^B * (e+b)^K / (e+b)^(d-T)

theorem inner_t (d E A B T K : ℕ) (e a b : ℂ) (hS : ρ < ‖e+b‖) :
    cc ρ d (fun t => Zl e (a+b) b t * mono E A B T K e a b t) =
      if T ≤ d then fac d E B T K e b * (a^A * (e+b+a)⁻¹) else 0 := by
  have heq : (fun t => Zl e (a+b) b t * mono E A B T K e a b t) =
      (fun t : ℂ => ((e+b) * e^E * a^A * b^B * (e+b)^K / (e * (e+b+a))) *
        (t^T * (e+b+t)⁻¹)) := by
    funext t
    unfold Zl mono
    rw [show e+(a+b) = e+b+a by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, cc_const_mul, cc_pow_inv d T hS]
  split
  · have hS0 : e+b ≠ 0 := norm_pos_iff.mp (ρ_pos.trans hS)
    unfold fac
    rw [pow_succ (e+b) (d-T)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  · exact mul_zero _

theorem cc_zero (n : ℕ) : cc ρ n (fun _ => 0) = 0 := by
  simpa using cc_const ρ_pos n 0

theorem inner_a (i d E A B T K : ℕ) (e b : ℂ) (hS : ρ < ‖e+b‖) :
    cc ρ i (fun a => fac d E B T K e b * (a^A * (e+b+a)⁻¹)) =
      if A ≤ i then
        (-1)^((i-A)+(d-T)) * (e^E/e) * (b^B * (e+b)^(deg i d A T K))
      else 0 := by
  rw [cc_const_mul, cc_pow_inv i A hS]
  split
  · have hS0 : e+b ≠ 0 := norm_pos_iff.mp (ρ_pos.trans hS)
    unfold deg fac
    rw [zpow_sub₀ hS0, zpow_sub₀ hS0, zpow_natCast, zpow_natCast, zpow_one,
      pow_add (-1:ℂ), pow_add (e+b) (i-A) (d-T), pow_succ (e+b) (i-A)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · exact mul_zero _

theorem phase_cont (d E A B T K : ℕ) {e : ℂ} (he : 3 * ρ < ‖e‖) :
    ContinuousOn (fun p : ℂ × ℂ => fac d E B T K e p.2 *
      (p.1^A * (e+p.2+p.1)⁻¹))
      (Metric.sphere (0:ℂ) ρ ×ˢ Metric.sphere (0:ℂ) ρ) := by
  have hS : ∀ p ∈ Metric.sphere (0:ℂ) ρ ×ˢ Metric.sphere (0:ℂ) ρ,
      ρ < ‖e+p.2‖ :=
    fun p hp => outside_add he (le_of_eq (by simpa using hp.2))
  unfold fac
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      pow_ne_zero _ (norm_pos_iff.mp (ρ_pos.trans (hS p hp)))
  · exact ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun p hp =>
      dominates (hS p hp) (le_of_eq (by simpa using hp.1)))

theorem inner_formula (i j d E A B T K : ℕ) (hj : j ≤ 2)
    {e : ℂ} (he : e ∈ sqBdy R) :
    inner i j d (mono E A B T K) e =
    if A ≤ i ∧ B ≤ j ∧ T ≤ d then
      (-1)^((i-A)+(d-T)) * (hBin (deg i d A T K) (j-B) : ℂ) *
        e^(-(ord i j d E A B T K + 1))
    else 0 := by
  have hE := outside he
  have hE' : ρ < ‖e‖ := by linarith only [ρ_pos,hE]
  have he0 := norm_pos_iff.mp (ρ_pos.trans hE')
  have ht : inner i j d (mono E A B T K) e = cc ρ i (fun a => cc ρ j fun b =>
      if T ≤ d then fac d E B T K e b * (a^A * (e+b+a)⁻¹) else 0) := by
    exact cc_congr ρ_pos.le _ fun a _ => cc_congr ρ_pos.le _ fun b hb =>
      inner_t _ _ _ _ _ _ _ _ _ (outside_add hE hb.le)
  rw [ht]
  by_cases htd : T ≤ d
  · simp only [htd, ↓reduceIte, and_true]
    rw [cc_swap i j (fun a b => fac d E B T K e b * (a^A * (e+b+a)⁻¹))
      (phase_cont _ _ _ _ _ _ hE)]
    have ha := cc_congr ρ_pos.le j (fun b hb => inner_a i d E A B T K e b (outside_add hE hb.le))
    rw [ha]
    by_cases hai : A ≤ i
    · simp only [hai, ↓reduceIte, true_and]
      rw [cc_const_mul, cc_mul_pow _ _ _ (shifted_diff hE' _)]
      split
      · rw [cc_zpow _ (by omega) _ hE']
        unfold ord
        rw [show -((((j-B:ℕ):ℤ) - deg i d A T K - E) + 1) =
          ((E:ℤ) - 1) + (deg i d A T K - ((j-B:ℕ):ℤ)) by omega,
          zpow_add₀ he0, zpow_sub₀ he0 (E:ℤ), zpow_natCast, zpow_one]
        ring
      · exact mul_zero _
    · simp [hai, cc_zero]
  · simp [htd, cc_zero]

theorem outer_formula (n : ℤ) :
    (2 * π * I)⁻¹ * sqInt R (fun e => exp e * e^(-(n+1))) =
      if 0 ≤ n then (1:ℂ) / (n.toNat.factorial : ℂ) else 0 := by
  cases n with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) by rfl, ite_eq_left (by omega)]
    have h := sqInt_exp_div_pow R_pos 1 n
    simp only [one_mul, one_pow] at h
    simp only [Int.toNat_natCast, show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    rw [h, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  | negSucc n =>
    rw [ite_eq_right (by omega), show -(Int.negSucc n + 1) = (n : ℤ) by omega]
    simp only [zpow_natCast]
    rw [sqInt_eq_zero_of_differentiable R_pos.le (by fun_prop), mul_zero]

theorem Lambda_mono (i j d E A B T K : ℕ) (hj : j ≤ 2) :
    Lambda i j d (mono E A B T K) = (hResidue i j d E A B T K : ℂ) := by
  let c : ℂ := (-1)^((i-A)+(d-T)) * (hBin (deg i d A T K) (j-B) : ℂ)
  let n := ord i j d E A B T K
  have heq : hResidue i j d E A B T K =
      if A ≤ i ∧ B ≤ j ∧ T ≤ d ∧ 0 ≤ n then
        (-1:ℝ)^((i-A)+(d-T)) * hBin (deg i d A T K) (j-B) / (n.toNat.factorial:ℝ)
      else 0 := rfl
  rw [heq, Lambda]
  by_cases h : A ≤ i ∧ B ≤ j ∧ T ≤ d
  · have he : ∀ e ∈ sqBdy R, exp e * inner i j d (mono E A B T K) e =
        c * (exp e * e^(-(n+1))) := by
      intro e he
      rw [inner_formula i j d E A B T K hj he, ite_eq_left h]
      exact mul_left_comm _ c _
    rw [sqInt_congr R_pos.le he, sqInt_const_mul,
      mul_left_comm ((2 * π * I)⁻¹) c, outer_formula]
    simp only [h.1,h.2.1,h.2.2,true_and]
    split
    · unfold c
      push_cast
      ring
    · simp
  · have he : ∀ e ∈ sqBdy R, exp e * inner i j d (mono E A B T K) e = 0 := by
      intro e he
      rw [inner_formula i j d E A B T K hj he, ite_eq_right h, mul_zero]
    rw [sqInt_congr R_pos.le he, sqInt_eq_zero_of_differentiable R_pos.le (by fun_prop),
      ite_eq_right (by tauto), mul_zero, Complex.ofReal_zero]

end
end Gram979.Residue


/- A bounded contour functional on the algebra of continuous functions on the
   product of the four contours. This allows us to pass each real interval
   integral, and each convergent exponential series, through the functional. -/
namespace Gram979.Residue
noncomputable section
open MeasureTheory Complex BHB.MTP
open scoped Real BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

abbrev Edge := ↥(sqBdy R)
abbrev Circ := ↥(Metric.sphere (0:ℂ) ρ)

instance edgeCompact : CompactSpace Edge := by
  have hc : IsClosed (sqBdy R) := isClosed_eq
    ((Complex.continuous_re.abs).max (Complex.continuous_im.abs)) continuous_const
  have hs : sqBdy R ⊆ Metric.closedBall (0:ℂ) (3/2*R) := by
    intro z hz
    simpa using norm_le_of_mem_sqBdy hz
  exact isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).of_isClosed_subset hc hs)

abbrev Domain := ((Edge × Circ) × Circ) × Circ
abbrev Alg := C(Domain, ℂ)

def ε : Alg := ⟨fun p => p.1.1.1.val, by fun_prop⟩
def α : Alg := ⟨fun p => p.1.1.2.val, by fun_prop⟩
def β : Alg := ⟨fun p => p.1.2.val, by fun_prop⟩
def τ : Alg := ⟨fun p => p.2.val, by fun_prop⟩
def σ : Alg := ε + β

def poly (E A B T K : ℕ) : Alg := ε^E * α^A * β^B * τ^T * σ^K

private def extend {s : Set ℂ} (f : C(s,ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ s then f ⟨z,hz⟩ else 0

private theorem extend_eq {s : Set ℂ} (f : C(s,ℂ)) (z : ℂ) (hz : z ∈ s) :
    extend f z = f ⟨z,hz⟩ := by simp [extend,hz]

private theorem extend_cont {s : Set ℂ} (f : C(s,ℂ)) : ContinuousOn (extend f) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr (fun z => (extend_eq f z z.property).symm)

def ccOp (n : ℕ) : C(Circ,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => cc ρ n (extend f)
       map_add' := by
         intro f g
         rw [← cc_add ρ_pos n (extend_cont f) (extend_cont g)]
         refine cc_congr ρ_pos.le n fun z hz => ?_
         have h : z ∈ Metric.sphere (0:ℂ) ρ := by simpa using hz
         simp only [extend_eq _ z h, ContinuousMap.add_apply]
       map_smul' := by
         intro c f
         change cc ρ n (extend (c • f)) = c * cc ρ n (extend f)
         rw [← cc_const_mul]
         refine cc_congr ρ_pos.le n fun z hz => ?_
         have h : z ∈ Metric.sphere (0:ℂ) ρ := by simpa using hz
         simp only [extend_eq _ z h, ContinuousMap.smul_apply, smul_eq_mul]
    } : C(Circ,ℂ) →ₗ[ℂ] ℂ) (1/ρ^n) (by
      intro f
      change ‖cc ρ n (extend f)‖ ≤ _
      rw [one_div, inv_mul_eq_div]
      refine norm_cc_le ρ_pos n fun z hz => ?_
      have h : z ∈ Metric.sphere (0:ℂ) ρ := by simpa using hz
      rw [extend_eq f z h]
      exact f.norm_coe_le_norm _)

def edgeOp : C(Edge,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => sqInt R (extend f)
       map_add' := by
         intro f g
         rw [← sqInt_add R_pos.le (extend_cont f) (extend_cont g)]
         refine sqInt_congr R_pos.le fun z hz => ?_
         simp only [extend_eq _ z hz, ContinuousMap.add_apply]
       map_smul' := by
         intro c f
         change sqInt R (extend (c • f)) = c * sqInt R (extend f)
         rw [← sqInt_const_mul]
         refine sqInt_congr R_pos.le fun z hz => ?_
         simp only [extend_eq _ z hz, ContinuousMap.smul_apply, smul_eq_mul]
    } : C(Edge,ℂ) →ₗ[ℂ] ℂ) (8*R) (by
      intro f
      change ‖sqInt R (extend f)‖ ≤ _
      refine norm_sqInt_le R_pos.le fun z hz => ?_
      rw [extend_eq f z hz]
      exact f.norm_coe_le_norm _)

theorem ccOp_eq (n : ℕ) (f : C(Circ,ℂ)) (g : ℂ → ℂ) (h : ∀ z : Circ, f z = g z) :
    ccOp n f = cc ρ n g := by
  change cc ρ n (extend f) = _
  refine cc_congr ρ_pos.le n fun z hz => ?_
  have hz' : z ∈ Metric.sphere (0:ℂ) ρ := by simpa using hz
  rw [extend_eq f z hz']
  exact h ⟨z,hz'⟩

theorem edgeOp_eq (f : C(Edge,ℂ)) (g : ℂ → ℂ) (h : ∀ z : Edge, f z = g z) :
    edgeOp f = sqInt R g := by
  change sqInt R (extend f) = _
  refine sqInt_congr R_pos.le fun z hz => ?_
  rw [extend_eq f z hz]
  exact h ⟨z,hz⟩

def along (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (n : ℕ) :
    C(X × Circ, ℂ) →L[ℂ] C(X, ℂ) :=
  (ContinuousLinearMap.compLeftContinuous ℂ X (ccOp n)).comp
    ({ toFun := ContinuousMap.curry
       map_add' := by intro f g; rfl
       map_smul' := by intro c f; rfl
       cont := ContinuousMap.continuous_curry
    } : C(X × Circ,ℂ) →L[ℂ] C(X, C(Circ,ℂ)))

theorem along_eq {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (n : ℕ) (f : C(X × Circ,ℂ)) (x : X) (g : ℂ → ℂ)
    (h : ∀ z : Circ, f (x,z) = g z) : along X n f x = cc ρ n g :=
  ccOp_eq n (ContinuousMap.curry f x) g h

def density : Alg where
  toFun p := exp (ε p) * Zl (ε p) (α p + β p) (β p) (τ p)
  continuous_toFun := by
    unfold Zl
    refine (Complex.continuous_exp.comp ε.continuous).mul
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
    have hε : 3 * ρ < ‖ε p‖ := outside p.1.1.1.property
    have hb : ‖β p‖ ≤ ρ := le_of_eq (by simp [β])
    have hε0 : ε p ≠ 0 := norm_pos_iff.mp (by linarith only [hε,ρ_pos])
    refine mul_ne_zero (mul_ne_zero hε0 ?_) ?_
    · rw [show ε p + (α p + β p) = ε p + β p + α p by ring]
      exact dominates (outside_add hε hb) (le_of_eq (by simp [α]))
    · exact dominates (outside_add hε hb) (le_of_eq (by simp [τ]))

def op (i j d : ℕ) : Alg →L[ℂ] ℂ :=
  (2 * π * I : ℂ)⁻¹ •
    (edgeOp.comp ((along Edge i).comp ((along (Edge × Circ) j).comp
      ((along ((Edge × Circ) × Circ) d).comp (ContinuousLinearMap.mul ℂ Alg density)))))

theorem op_eq (i j d : ℕ) (f : Alg) (F : Fn)
    (hf : ∀ p : Domain, f p = F (ε p) (α p) (β p) (τ p)) :
    op i j d f = Lambda i j d F := by
  change _ * edgeOp (along _ i (along _ j (along _ d (density * f)))) = _
  rw [Lambda]
  refine congrArg (fun v => (2 * π * I : ℂ)⁻¹ * v) ?_
  refine edgeOp_eq _ _ fun e => ?_
  rw [inner, ← cc_const_mul]
  refine along_eq _ _ _ _ fun a => ?_
  rw [← cc_const_mul]
  refine along_eq _ _ _ _ fun b => ?_
  rw [← cc_const_mul]
  refine along_eq _ _ _ _ fun t => ?_
  rw [ContinuousMap.mul_apply, hf, ← mul_assoc]
  rfl

theorem op_poly (i j d E A B T K : ℕ) (hj : j ≤ 2) :
    op i j d (poly E A B T K) = (hResidue i j d E A B T K : ℂ) := by
  rw [← Lambda_mono i j d E A B T K hj]
  refine op_eq _ _ _ _ _ fun p => ?_
  simp only [poly, mono, σ, ContinuousMap.pow_apply, ContinuousMap.mul_apply,
    ContinuousMap.add_apply]

end
end Gram979.Residue
