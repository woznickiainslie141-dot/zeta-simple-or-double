import GramPoisson
import MixedTruncCore
section



/- SPDX-License-Identifier: Apache-2.0
   Summing the ordered pair estimates over the marked tapers.
   Elementary harmonic estimates adapted from STVA217 part 15,
   as cited in GramOrdered.lean. -/

noncomputable section
open Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 900000
namespace Gram979.Poisson

def avg (left right : MarkedTap) (θ T : ℝ) (F : ℕ → ℕ → ℂ) :=
  ∑ h ∈ Krange θ T, ∑ k ∈ Krange θ T,
    ((MK.BHB.bcoef left θ T h * MK.BHB.bcoef right θ T k : ℝ):ℂ) * F h k

theorem avg_sub (left right : MarkedTap) (θ T : ℝ) (F G : ℕ → ℕ → ℂ) :
    avg left right θ T F - avg left right θ T G =
      avg left right θ T (fun h k => F h k - G h k) := by
  simp only [avg,mul_sub, Finset.sum_sub_distrib]

theorem harmonic_Krange {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ h ∈ Krange θ T, ((h:ℝ))⁻¹ ≤ 1 + θ*Real.log T := by
  have hT0 : 0 < T := by linarith
  have hy1 : 1 < T ^ θ := Real.one_lt_rpow hT hθ
  have hN : 0 < ⌊ymol θ T⌋₊ := Nat.floor_pos.mpr hy1.le
  calc ∑ k ∈ Krange θ T, ((k:ℝ))⁻¹
      = ((harmonic ⌊ymol θ T⌋₊ : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ 1 + Real.log (⌊ymol θ T⌋₊ : ℝ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log (T ^ θ) := by
        have : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le (by unfold ymol; linarith only [hy1])
        have := Real.log_le_log (by exact_mod_cast hN) this
        linarith only [this]
    _ = 1 + θ * Real.log T := by rw [Real.log_rpow hT0]

theorem avg_le (left right : MarkedTap) {θ T M : ℝ} (hθ : 0 < θ) (hT : 1 < T)
    (hM : 0 ≤ M) {F : ℕ → ℕ → ℂ}
    (hF : ∀ h ∈ Krange θ T, ∀ k ∈ Krange θ T, ‖F h k‖ ≤ M / h) :
    ‖avg left right θ T F‖ ≤ (1+θ*Real.log T)*T^θ*M := by
  have ht : 0 < T := by linarith
  have hl := Real.log_nonneg hT.le
  unfold avg
  calc _ ≤ ∑ h ∈ Krange θ T, ∑ _ ∈ Krange θ T, M / h := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hF h hh k hk)
          exact mul_le_one₀ (abs_bMarked_le_one_of_mem_Krange left hh) (abs_nonneg _)
            (abs_bMarked_le_one_of_mem_Krange right hk)
    _ = (∑ h ∈ Krange θ T, (h:ℝ)⁻¹) * (Krange θ T).card * M := by
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_const,nsmul_eq_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (harmonic_Krange hθ hT) (BD.card_Krange_le ht.le) (by positivity) (by positivity)) hM

theorem avg_back (left right : MarkedTap) (i j : Order) {d : ℕ} (hd : d ≤ 1) (w : Weight)
    (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (starRingEnd ℂ) (avg left right θ T (back i j d w T)) =
      dual false w left right θ T (fun _ => raw i.n j.n d) := by
  unfold avg dual
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [map_mul,Complex.conj_ofReal,back_eq i j hd w hT (one_le_of_mem_Krange hh)
    (one_le_of_mem_Krange hk)]
  push_cast
  ring

theorem bound_R {T θ ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε)
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hkT : (k:ℝ) ≤ T ^ θ) :
    ((k:ℝ)*Xtr T/h)^(1+ε) ≤ (k*Xtr T/h) * T ^ ((θ + 3/2)*ε) := by
  have ht : 0 < T := by linarith
  have hx := Xtr_pos ht
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hR : 0 < (k:ℝ)*Xtr T/h := by positivity
  have hR' : (k:ℝ)*Xtr T/h ≤ T^θ * Xtr T :=
    (div_le_self (by positivity) hh').trans (mul_le_mul_of_nonneg_right hkT hx.le)
  rw [Real.rpow_add hR,Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hR.le hR' hε.le).trans ?_) hR.le
  rw [Xtr, ← Real.rpow_add ht, ← Real.rpow_mul ht.le]

theorem avg_estimate (left right : MarkedTap) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1/2) :
    ∃ C a T₀ : ℝ, a < 1 ∧ ∀ T : ℝ, T₀ ≤ T → ∀ i j : Order, ∀ d : ℕ,
      ‖avg left right θ T (front i j d w T) - avg left right θ T (back i j d w T)‖ ≤
      C * T^a * Real.log T^3 := by
  let ε := (1/2 - θ)/3
  have hε : 0 < ε := by unfold ε; linarith
  have hε' : ε ≤ 1/2 := by unfold ε; linarith
  obtain ⟨C,T₀,hC,h₀,hest⟩ := pair_estimate w hθ hθ' hε hε'
  let a := 1/2 + (θ+3/2)*ε
  have ha : θ+a < 1 := by
    have hne := mul_lt_mul_of_pos_right (show θ+3/2 < 3 by linarith) hε
    unfold a
    unfold ε at *
    linarith
  refine ⟨8*C,θ+a,max T₀ 3,ha,fun T hT i j d => ?_⟩
  have hT₃ : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have ht : 0 < T := by linarith
  have ht' : 1 < T := by linarith
  have hx := Xtr_pos ht
  have hl := one_le_log_of_three_le hT₃
  have hl' : 0 ≤ Real.log T := by linarith
  let M := C * T^a * (1+Real.log T)^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hF : ∀ h ∈ Krange θ T, ∀ k ∈ Krange θ T,
      ‖front i j d w T h k - back i j d w T h k‖ ≤ M / h := by
    intro h hh k hk
    have h1 := one_le_of_mem_Krange hh
    have h2 := one_le_of_mem_Krange hk
    have h1T := le_of_mem_Krange ht.le hh
    have h2T := le_of_mem_Krange ht.le hk
    have hk' : (0:ℝ) < k := by exact_mod_cast h2
    have hh' : (0:ℝ) < h := by exact_mod_cast h1
    refine (hest T hT₀ h k h1 h1T h2 h2T i j d).trans ?_
    calc _ ≤ C/(k*T) * ((k*Xtr T/h) * T ^ ((θ+3/2)*ε)) * (1+Real.log T)^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (bound_R ht'.le hε h1 h2 h2T) (by positivity)) (by positivity)
      _ = M / h := by
        unfold M Xtr a
        rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.rpow_add_one ht.ne',
          show (1/2:ℝ) + 1 = 3/2 by norm_num, Real.rpow_add ht (1/2)]
        field_simp
  rw [avg_sub]
  refine (avg_le left right hθ ht' hM hF).trans ?_
  have hx1 : 1+θ*Real.log T ≤ 2*Real.log T := by nlinarith
  have hx2 : 1+Real.log T ≤ 2*Real.log T := by linarith
  unfold M
  calc _ ≤ 2*Real.log T * T^θ * (C * T^a * (2*Real.log T)^2) := by gcongr
    _ = _ := by rw [Real.rpow_add ht θ a]; ring

theorem avg_error (left right : MarkedTap) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1/2) (i j : Order) (d : ℕ) :
    Tendsto (fun T : ℝ =>
      ((starRingEnd ℂ) (avg left right θ T (front i j d w T) -
        avg left right θ T (back i j d w T))) / (T:ℂ) / (Real.log T:ℂ)^(i.n+j.n+d))
      atTop (𝓝 0) := by
  obtain ⟨C,a,T₀,ha,h⟩ := avg_estimate left right w hθ hθ'
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₁,h₁⟩ := eventually_power_le ha 3 C (half_pos hδ)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop T₁,
    eventually_ge_atTop (3:ℝ)] with T hT ht hT3
  have hT0 : 0 < T := by linarith
  have hl := one_le_log_of_three_le hT3
  rw [dist_zero_right,norm_div,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hT0, norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log T)]
  refine lt_of_le_of_lt (div_le_self (by positivity) (one_le_pow₀ hl)) ?_
  rw [div_lt_iff₀ hT0]
  exact lt_of_le_of_lt ((h T hT i j d).trans (h₁ T ht)) (mul_lt_mul_of_pos_right (half_lt_self hδ) hT0)

theorem avg_limit (left right : MarkedTap) (hright : right.marks2 = [])
    (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (i j : Order) {d : ℕ} (hd : d ≤ 1) :
    Tendsto (fun T : ℝ =>
      (starRingEnd ℂ) (avg left right θ T (front i j d w T)) /
        (T:ℂ) / (Real.log T:ℂ)^(i.n+j.n+d)) atTop
      (𝓝 ((w.kap1:ℂ)/(2 * π) * constituent i.n j.n d left right θ)) := by
  have ht := (avg_error left right w hθ hθ' i j d).add
    (dual_scaledRaw_limit left right hright hRH w hθ hθ' i j hd)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [Pi.add_apply,map_sub,avg_back left right i j hd w θ hT]
  unfold scaledRaw
  rw [dual_smul false w left right θ T (fun _ => raw i.n j.n d)
    (fun T => ((Real.log T:ℂ)^(i.n+j.n+d))⁻¹)]
  ring

end Gram979.Poisson
end

end

section


noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real Nat
set_option maxHeartbeats 1600000

namespace Gram979
open Poisson EF

structure Row where
  ord : Order
  tap : MarkedTap
  shape : tap.marks2 = []

def Row.scale (a : Row) (T : ℝ) := (-1:ℝ)^a.ord.n / Real.log T ^ a.ord.n

def Row.coef (a : Row) (θ T : ℝ) (h m : ℕ) :=
  a.scale T * MK.BHB.bcoef a.tap θ T h * cut a.ord T m

def Row.tr (a : Row) (θ T : ℝ) := gen_Ztr (a.coef θ T) θ T

def Row.value (a : Row) (θ T : ℝ) := detector a.ord a.tap θ T

def Row.part (a b : Row) (θ : ℝ) (d : ℕ) : ℝ :=
  (a.ord.n ! : ℝ) * (b.ord.n ! : ℝ) *
    (fixedCoefficient a.ord.n b.ord.n d a.tap b.tap θ 1).re

def Row.gram (a b : Row) (θ : ℝ) :=
  a.part b θ 0 + a.part b θ 1 + b.part a θ 1

theorem main_expand (a b : Row) (d : ℕ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    main d (a.coef θ T) (b.coef θ T) w θ T =
      ((a.scale T*b.scale T:ℝ):ℂ) * avg a.tap b.tap θ T (front a.ord b.ord d w T) := by
  unfold main avg front
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(sum_packet b.ord w hT (one_le_of_mem_Krange hh) (one_le_of_mem_Krange hk)
    (one_le_of_mem_Mrange hm) (fun n => (weight d n:ℂ))).2,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold Row.coef
  push_cast
  ring

theorem main_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) {d : ℕ} (hd : d ≤ 1) :
    Tendsto (fun T : ℝ => (main d (a.coef θ T) (b.coef θ T) w θ T).re /
      T / Real.log T^d) atTop (𝓝 (w.kap1/(2*π) * ((-1:ℝ)^d * a.part b θ d))) := by
  have ha := (avg_limit a.tap b.tap b.shape hRH w hθ hθ' a.ord b.ord hd).const_mul
    ((-1:ℂ)^(a.ord.n+b.ord.n))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ha
  simp only [Function.comp_def,constituent,← mul_assoc] at hr
  have hsign : (-1:ℂ)^(a.ord.n+b.ord.n) * ((w.kap1:ℂ)/(2*π)) *
      (-1:ℂ)^(a.ord.n+b.ord.n+d) = ((w.kap1/(2*π)*(-1:ℝ)^d:ℝ):ℂ) := by
    have h1 : (-1:ℂ)^(a.ord.n+b.ord.n) * (-1:ℂ)^(a.ord.n+b.ord.n) = 1 := by
      rw [← mul_pow]; norm_num
    rw [pow_add _ (a.ord.n+b.ord.n) d]
    push_cast
    linear_combination ((w.kap1:ℂ)/(2*π) * (-1:ℂ)^d) * h1
  have he : w.kap1/(2*π) * ((-1:ℝ)^d * a.part b θ d) =
      ((((-1:ℂ)^(a.ord.n+b.ord.n) * ((w.kap1:ℂ)/(2*π)) *
        (-1:ℂ)^(a.ord.n+b.ord.n+d) * (a.ord.n ! : ℂ) * (b.ord.n ! : ℂ)) *
        fixedCoefficient a.ord.n b.ord.n d a.tap b.tap θ 1)).re := by
    rw [hsign]
    unfold Row.part
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im]
    ring
  rw [he]
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [main_expand a b d w θ hT]
  let M := avg a.tap b.tap θ T (front a.ord b.ord d w T)
  have h1 : (-1:ℂ)^(a.ord.n+b.ord.n) *
      ((starRingEnd ℂ) M / T / (Real.log T:ℂ)^(a.ord.n+b.ord.n+d)) =
      (starRingEnd ℂ) ((((a.scale T*b.scale T:ℝ):ℂ) * M) / T / ((Real.log T^d:ℝ):ℂ)) := by
    unfold Row.scale
    simp only [map_div₀,map_mul,Complex.conj_ofReal]
    push_cast
    simp only [pow_add, div_eq_mul_inv,mul_inv]
    ring
  have h2 := congrArg Complex.re h1
  simp only [Complex.conj_re, Complex.div_ofReal_re] at h2
  exact h2

end Gram979
end

end

section


/- Polarizing the explicit formula. -/

noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1300000
namespace Gram979
open EF

abbrev Z := Zeta23.zetaZeroConfig.carrier
abbrev ArrayR := ℕ → ℕ → ℝ

def prod (z z' : ℂ) := (z * star z').re
def zeros (w : Weight) (T : ℝ) (F G : ℂ → ℂ) :=
  ∑' z : Z, TMA.cw w.h T z * prod (F z) (G z)
def line (w : Weight) (T : ℝ) (V : ℝ → ℝ) (F G : ℂ → ℂ) :=
  (1 / (2*π)) * ∫ t : ℝ, w.h (t/T) * V t *
      prod (F (1/2+(t:ℂ)*I)) (G (1/2+(t:ℂ)*I))

theorem prod_self (z : ℂ) : prod z z = ‖z‖^2 := by
  rw [prod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem prod_comm (z z' : ℂ) : prod z z' = prod z' z := by
  simp only [prod,Complex.star_def, Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem prod_le (z z' : ℂ) : |prod z z'| ≤ ‖z‖ * ‖z'‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]

theorem prod_polar (z z' : ℂ) :
    prod z z' = (‖z + z'‖^2 - ‖z‖^2 - ‖z'‖^2) / 2 := by
  rw [←prod_self, ←prod_self, ←prod_self]
  simp only [prod,star_add,add_mul,mul_add,Complex.add_re]
  have h := prod_comm z z'
  unfold prod at h
  linarith

theorem tr_add (A B : ArrayR) (θ T : ℝ) (s : ℂ) :
    gen_Ztr (A+B) θ T s = gen_Ztr A θ T s + gen_Ztr B θ T s := by
  simp only [gen_Ztr, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

def mass (A : ArrayR) (θ T : ℝ) :=
  ∑ h ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), |A h m|

theorem tr_le (A : ArrayR) (θ T : ℝ) {s : ℂ} (hs : s.re = 1/2) :
    ‖gen_Ztr A θ T s‖ ≤ mass A θ T := by
  unfold gen_Ztr mass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_natCast_cpow_line_le (one_le_mul_of_mem hh hm) hs)

theorem cont_tr (A : ArrayR) (θ T : ℝ) :
    Continuous (fun t : ℝ => gen_Ztr A θ T (1/2+(t:ℂ)*I)) := by
  unfold gen_Ztr
  exact continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_natCast_cpow_line _)

theorem summable_tr (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ}
    (hT : 2 ≤ T) (A : ArrayR) :
    Summable (fun z : Z => TMA.cw w.h T z * ‖gen_Ztr A θ T z‖^2) := by
  obtain ⟨C,hC⟩ := zero_sum_poly w 0
  have h := (hC T hT).1
  have he : Summable (fun z : Z => TMA.cw w.h T z) := by
    simpa only [TMA.cw,pow_zero,mul_one] using h
  have hw : ∀ z : Z, 0 ≤ TMA.cw w.h T z := fun z => mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (hw z) (sq_nonneg _))
    (fun z => ?_) (he.mul_right (mass A θ T ^ 2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (tr_le A θ T (zero_re hRH z)) 2) (hw z)

theorem polar_tr (A B : ArrayR) (θ T : ℝ) (s : ℂ) (x : ℝ) :
    x * prod (gen_Ztr A θ T s) (gen_Ztr B θ T s) =
      (x * ‖gen_Ztr (A+B) θ T s‖^2 - x * ‖gen_Ztr A θ T s‖^2 - x * ‖gen_Ztr B θ T s‖^2) / 2 := by
  rw [prod_polar,tr_add]
  ring

theorem zero_polar (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ}
    (hT : 2 ≤ T) (A B : ArrayR) :
    Summable (fun z : Z => TMA.cw w.h T z * prod (gen_Ztr A θ T z) (gen_Ztr B θ T z)) ∧
    zeros w T (gen_Ztr A θ T) (gen_Ztr B θ T) =
      (gen_S2D (A+B) w.h θ T - gen_S2D A w.h θ T - gen_S2D B w.h θ T) / 2 := by
  have hs := summable_tr hRH w θ hT
  have he : ∀ D : ArrayR, gen_S2D D w.h θ T =
      ∑' z : Z, TMA.cw w.h T z * ‖gen_Ztr D θ T z‖^2 := by
    intro D; refine tsum_congr fun z => ?_
    unfold TMA.cw; ring
  simp only [zeros, polar_tr A B,he]
  refine ⟨(((hs (A+B)).sub (hs A)).sub (hs B)).div_const 2, ?_⟩
  rw [tsum_div_const,((hs (A+B)).sub (hs A)).tsum_sub (hs B),(hs (A+B)).tsum_sub (hs A)]

theorem integrable_tr {U : ℝ → ℝ} (h : Integrable U) (θ T : ℝ) (A : ArrayR) :
    Integrable (fun t : ℝ => U t * ‖gen_Ztr A θ T (1/2+(t:ℂ)*I)‖^2) := by
  refine h.mul_bdd (c := mass A θ T ^ 2) ((cont_tr A θ T).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (tr_le A θ T (line_re t)) 2

theorem line_polar (w : Weight) (θ T : ℝ) {V : ℝ → ℝ}
    (hV : Integrable (fun t : ℝ => w.h (t/T) * V t)) (A B : ArrayR) :
    Integrable (fun t : ℝ => w.h (t/T) * V t *
      prod (gen_Ztr A θ T (1/2+(t:ℂ)*I)) (gen_Ztr B θ T (1/2+(t:ℂ)*I))) ∧
    line w T V (gen_Ztr A θ T) (gen_Ztr B θ T) =
      (line w T V (gen_Ztr (A+B) θ T) (gen_Ztr (A+B) θ T) -
        line w T V (gen_Ztr A θ T) (gen_Ztr A θ T) -
        line w T V (gen_Ztr B θ T) (gen_Ztr B θ T))/2 := by
  have hi := integrable_tr hV θ T
  simp only [line,prod_self,polar_tr A B]
  refine ⟨(((hi (A+B)).sub (hi A)).sub (hi B)).div_const 2, ?_⟩
  have hs := integral_sub ((hi (A+B)).sub (hi A)) (hi B)
  simp only [Pi.sub_apply] at hs
  rw [integral_div,hs,integral_sub (hi (A+B)) (hi A)]
  ring

theorem plain_int (w : Weight) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => w.h (t/T) * (1:ℝ)) := by
  simpa using w.h_int.comp_div hT.ne'

theorem gamma_int (w : Weight) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => w.h (t/T) * Zeta23.EF.gammaBracket t) := by
  simpa using (integrable_Gam w hT 1).re

theorem line_gamma_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (A B : ArrayR) :
    line w T Zeta23.EF.gammaBracket (gen_Ztr A θ T) (gen_Ztr B θ T) =
      (gen_M2tr (A+B) w.h θ T - gen_M2tr A w.h θ T - gen_M2tr B w.h θ T)/2 := by
  simpa only [line,prod_self,gen_M2tr] using (line_polar w θ T (gamma_int w hT) A B).2


theorem main_add (d : ℕ) (A B : ArrayR) (w : Weight) (θ T : ℝ) :
    main d (A+B) (A+B) w θ T =
      main d A A w θ T + main d B B w θ T + main d A B w θ T + main d B A w θ T := by
  unfold main
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem main_point (A B : ArrayR) (w : Weight) (θ T : ℝ) :
    main 0 A B w θ T = ∑ h ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ k ∈ Krange θ T,
      ∑ l ∈ Mrange (Xtr T), ((A h m * B k l:ℝ):ℂ) * Poisson.kernel w T h k m 1 l := by
  unfold main
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [tsum_eq_single 1]
  · simp [Poisson.weight]
  · intro n hn; simp [Poisson.weight,hn]

theorem main_symm (A B : ArrayR) (w : Weight) (θ T : ℝ) :
    (main 0 A B w θ T).re = (main 0 B A w θ T).re := by
  have he : main 0 A B w θ T = (starRingEnd ℂ) (main 0 B A w θ T) := by
    rw [main_point,main_point,sum4_swap (Krange θ T) (Mrange (Xtr T))
      (fun h m k l => ((A h m * B k l:ℝ):ℂ) * Poisson.kernel w T h k m 1 l)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hf : Poisson.freq k h l 1 m = - Poisson.freq h k m 1 l := by
      simp only [Poisson.freq,Nat.cast_one,one_mul,←Real.log_inv, inv_div]
    have hs : (l:ℝ)*k*m*h = (m:ℝ)*h*l*k := by ring
    simp only [Poisson.kernel, map_mul,Complex.conj_ofReal,hf,mul_neg,k_neg,
      Nat.cast_one,mul_one,hs]
    rw [mul_comm (A k l)]
  rw [he,Complex.conj_re]

theorem line_plain_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (A B : ArrayR) :
    line w T (fun _ => 1) (gen_Ztr A θ T) (gen_Ztr B θ T) =
      (main 0 A B w θ T).re := by
  have ht : ∀ D : ArrayR, line w T (fun _ => 1) (gen_Ztr D θ T) (gen_Ztr D θ T) =
      (main 0 D D w θ T).re := by
    intro D
    simp only [main_zero D w θ hT,Complex.ofReal_re,plain,line,prod_self,mul_one]
  rw [(line_polar w θ T (plain_int w hT) A B).2,ht,ht,ht,main_add]
  simp only [Complex.add_re]
  rw [main_symm B A w θ T]
  ring

def pole (w : Weight) (θ T : ℝ) (A B : ArrayR) : ℝ :=
  ((gen_P2 (A+B) w θ T).re - (gen_P2 A w θ T).re - (gen_P2 B w θ T).re)/2

theorem formula (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ}
    (hT : 2 ≤ T) (A B : ArrayR) :
    zeros w T (gen_Ztr A θ T) (gen_Ztr B θ T) =
      line w T Zeta23.EF.gammaBracket (gen_Ztr A θ T) (gen_Ztr B θ T) +
      pole w θ T A B - (main 1 A B w θ T).re - (main 1 B A w θ T).re := by
  have ht : 0 < T := by linarith
  rw [(zero_polar hRH w θ hT A B).2,line_gamma_eq w θ ht]
  simp only [gen_S2D_eq _ hRH w θ ht, ← main_one,main_add,Complex.add_re,pole]
  ring

end Gram979
end

end

section


/- Residue terms from t = ±i/2. -/

noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 900000

namespace Gram979
open Poisson EF

theorem log_X_est {T : ℝ} (hT : 3 ≤ T) :
    1 + Real.log (2 * Xtr T) ≤ 4 * Real.log T := by
  have ht : 0 < T := by linarith
  rw [Real.log_mul (by norm_num) (Xtr_pos ht).ne',log_Xtr ht]
  linarith only [one_le_log_of_three_le hT,
    Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ T)]

theorem rowcoef_le (a : Row) {θ T : ℝ} (hT : 3 ≤ T)
    {h m : ℕ} (hh : h ∈ Krange θ T) (hm : m ∈ Mrange (Xtr T)) :
    |a.coef θ T h m| ≤ 9 := by
  have ht : 0 < T := by linarith
  have hl := one_le_log_of_three_le hT
  have hm0 : (0:ℝ) < m := by exact_mod_cast one_le_of_mem_Mrange hm
  have hx := Xtr_pos ht
  have hm' : Real.log m ≤ 3*Real.log T := by
    have hx' := Real.log_le_log hm0 (mem_Mrange_le hx.le hm)
    rw [Real.log_mul (by norm_num) hx.ne',log_Xtr ht] at hx'
    linarith only [hx',Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ T),hl]
  have hln : 0 < Real.log T := by linarith
  have hlog := Real.log_natCast_nonneg m
  have hvc := vcut_nonneg ((m:ℝ)/Xtr T)
  have hb : |MK.BHB.bcoef a.tap θ T h| ≤ 1 := abs_bMarked_le_one_of_mem_Krange _ hh
  rw [Row.coef,Row.scale,cut_eq,powLog,abs_mul,abs_mul,abs_div,abs_pow,abs_neg,
    abs_one,one_pow,abs_pow,abs_of_pos hln,abs_mul,abs_pow,abs_of_nonneg hlog,
    abs_of_nonneg (vcut_nonneg _)]
  calc _ ≤ 1 / Real.log T^a.ord.n * 1 * ((3*Real.log T)^a.ord.n * 1) := by
          gcongr
          exact vcut_le_one _
    _ = (3:ℝ)^a.ord.n := by rw [mul_pow]; field_simp
    _ ≤ 9 := by cases a.ord <;> norm_num [Order.n]

theorem harmonic_Mrange {T : ℝ} (hT : 3 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), (m:ℝ)⁻¹ ≤ 4 * Real.log T := by
  have hX := one_le_Xtr (by linarith : 1 ≤ T)
  have hN : 0 < ⌊2*Xtr T⌋₊ := Nat.floor_pos.mpr (by linarith)
  calc ∑ m ∈ Mrange (Xtr T), (m:ℝ)⁻¹
      = ((harmonic ⌊2*Xtr T⌋₊ : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ 1 + Real.log (⌊2*Xtr T⌋₊ : ℝ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log (2*Xtr T) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := log_X_est hT

theorem row_zero_le (a : Row) (θ : ℝ) {T : ℝ} (hT : 3 ≤ T) :
    ‖a.tr θ T 0‖ ≤ 18 * Xtr T * T^θ := by
  have ht : 0 < T := by linarith
  have hx := Xtr_pos ht
  have hcard : ((Mrange (Xtr T)).card:ℝ) ≤ 2*Xtr T := by
    rw [Mrange,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  rw [Row.tr,gen_Ztr_zero]
  calc _ ≤ ∑ _ ∈ Krange θ T, ∑ _ ∈ Mrange (Xtr T), (9:ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [Complex.norm_real,Real.norm_eq_abs]; exact rowcoef_le a hT hh hm
    _ ≤ T^θ * (2*Xtr T * 9) := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact BD.card_Krange_le ht.le
    _ = _ := by ring

theorem row_one_le (a : Row) {θ T : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) (hT : 3 ≤ T) :
    ‖a.tr θ T 1‖ ≤ 72 * (Real.log T)^2 := by
  have ht : 1 < T := by linarith
  have hl := one_le_log_of_three_le hT
  have hp : 0 ≤ Real.log T := by linarith
  have hk : ∑ h ∈ Krange θ T, (h:ℝ)⁻¹ ≤ 2*Real.log T :=
    (harmonic_Krange hθ ht).trans (by nlinarith)
  rw [Row.tr,gen_Ztr_one]
  calc _ ≤ ∑ h ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), 9 * (h:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Complex.norm_natCast]
        exact (div_le_div_of_nonneg_right (rowcoef_le a hT hh hm) (by positivity)).trans_eq (by ring)
    _ = 9 * (∑ h ∈ Krange θ T, (h:ℝ)⁻¹) * (∑ m ∈ Mrange (Xtr T), (m:ℝ)⁻¹) := by
        rw [Finset.sum_comm,Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ 9 * (2*Real.log T) * (4*Real.log T) := by gcongr; exact harmonic_Mrange hT
    _ = _ := by ring

theorem pole_eq (w : Weight) (θ T : ℝ) (A B : ArrayR) :
    pole w θ T A B =
      ((Hc w (I/(2*T)) + Hc w (-I/(2*T))) *
       (gen_Ztr A θ T 0 * gen_Ztr B θ T 1 + gen_Ztr B θ T 0 * gen_Ztr A θ T 1)).re/2 := by
  unfold pole gen_P2
  rw [tr_add,tr_add,←Complex.sub_re,←Complex.sub_re]
  congr 2
  ring

theorem pole_le (a b : Row) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |pole w θ T (a.coef θ T) (b.coef θ T)| ≤ C * T^(1/2+θ) * Real.log T^2 := by
  obtain ⟨C,T₀,hC⟩ := norm_Hc_le w
  refine ⟨2*|C| * 18 * 72,max T₀ 3,fun T hT => ?_⟩
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have ht : 0 < T := by linarith
  have hx := Xtr_pos ht
  obtain ⟨hp,hm⟩ := hC T ((le_max_left _ _).trans hT)
  have he : ‖Hc w (I/(2*T)) + Hc w (-I/(2*T))‖ ≤ 2 * |C| / T := by
    have h₁ := div_le_div_of_nonneg_right (le_abs_self C) ht.le
    have h₂ := (norm_add_le _ _).trans (add_le_add (hp.trans h₁) (hm.trans h₁))
    exact h₂.trans_eq (by ring)
  rw [pole_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by norm_num)).trans ?_
  rw [norm_mul]
  have hb : ‖gen_Ztr (a.coef θ T) θ T 0 * gen_Ztr (b.coef θ T) θ T 1 +
      gen_Ztr (b.coef θ T) θ T 0 * gen_Ztr (a.coef θ T) θ T 1‖ ≤
      18 * Xtr T * T^θ * (72 * Real.log T^2) + 18 * Xtr T * T^θ * (72 * Real.log T^2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (row_zero_le a θ hT3) (row_one_le b hθ hθ' hT3)
      (norm_nonneg _) (by positivity)) (mul_le_mul (row_zero_le b θ hT3) (row_one_le a hθ hθ' hT3)
      (norm_nonneg _) (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul he hb (norm_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have hx' : Xtr T = T * T^(1/2:ℝ) := by
    rw [Xtr, mul_comm, ← Real.rpow_add_one ht.ne']
    norm_num
  rw [hx',Real.rpow_add ht]
  field_simp
  ring

end Gram979
end

end

section



/- Pointwise comparison for products of the two derivative orders. -/

noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000
namespace Gram979
open Poisson EF

def Dζ : Order → ℂ → ℂ
  | .first => deriv riemannZeta
  | .second => deriv (deriv riemannZeta)

def Dpoly (T : ℝ) : Order → ℂ → ℂ
  | .first => fun z => -Dtr (Xtr T) z
  | .second => D2tr (Xtr T)

theorem Dζ_bound (i : Order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Dζ i (critical t)‖ ≤ C * (1+|t|) := by
  cases i with
  | first =>
    obtain ⟨C,hC⟩ := norm_deriv_zeta_le
    exact ⟨|C|,abs_nonneg _,fun t =>
      (hC t).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  | second => exact ⟨512,by norm_num,norm_second_le⟩

theorem combine_err {x u p q A B D : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (h : x ≤ p+q)
    (hp : u*p ≤ A) (hq : u*q ≤ B) (hp' : p^2 ≤ A) (hq' : q^2 ≤ B)
    (hle : 2*(A+B) ≤ D) : u*x ≤ D ∧ x^2 ≤ D := by
  have h₁ := mul_le_mul_of_nonneg_left h hu
  have h₂ := pow_le_pow_left₀ hx h 2
  constructor
  · linarith only [h₁,hp,hq,hp',hq',sq_nonneg p,sq_nonneg q,hle]
  · linarith only [h₂,hp',hq',sq_nonneg (p-q),hle]

theorem first_err :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
      (1+|t|) * ‖Dζ .first (critical t) - Dpoly T .first (critical t)‖ ≤ C * Dfn T t ∧
      ‖Dζ .first (critical t) - Dpoly T .first (critical t)‖^2 ≤ C * Dfn T t := by
  obtain ⟨P,hP0,hP⟩ := ptr_bounds
  obtain ⟨E,hE0,hE⟩ := Etr_bounds
  refine ⟨2*(P+E),by positivity,fun T hT t => ?_⟩
  have ht : 0 < T := by linarith
  have hu : 0 < 1+|t| := by positivity
  have hi := ind_nonneg T t
  have hd1 : 0 ≤ T^2/(1+|t|)^4 := by positivity
  have hd2 : 0 ≤ (1+|t|)/T^3 + (1+|t|)^4 * (if T^(5/4:ℝ) < |t| then 1 else 0) := by positivity
  have he : Dζ .first (critical t) - Dpoly T .first (critical t) =
      ptr (Xtr T) (critical t) + Etr (Xtr T) (critical t) := by
    unfold Dζ Dpoly Etr
    ring
  rw [he]
  refine combine_err hu.le (norm_nonneg _) (norm_add_le _ _) (hP T hT t).1
    (hE T hT t).1 (hP T hT t).2 (hE T hT t).2 ?_
  unfold Dfn
  rw [add_assoc (T^2/(1+|t|)^4)]
  have hp := mul_nonneg hP0 hd2
  have he' := mul_nonneg hE0 hd1
  simp only [div_eq_mul_inv] at hp he' ⊢
  linarith only [hp,he']

theorem second_err_low {T u P x : ℝ} (hT : 1 ≤ T) (hu : 1 ≤ u)
    (hp : 0 ≤ P) (hx : 0 ≤ x) (h : x ≤ P/T^8 + P*T/u^5) :
    u*x ≤ 2 * (P+P^2) * (T^2/u^4 + u/T^3) ∧
    x^2 ≤ 2 * (P+P^2) * (T^2/u^4 + u/T^3) := by
  have ht : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  let K := P+P^2
  have hk : 0 ≤ K := by unfold K; positivity
  have hp1 : P ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  have hp2 : P^2 ≤ K := le_add_of_nonneg_left hp
  refine combine_err hu0.le hx h (A := K*(u/T^3)) (B := K*(T^2/u^4)) ?_ ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc, mul_comm u,← mul_div_assoc]
    gcongr <;> norm_num
  · rw [← mul_div_assoc,← mul_div_assoc]
    field_simp
    nlinarith only [le_mul_of_one_le_right hk hT,hp1]
  · rw [div_pow,← pow_mul,←mul_div_assoc]
    have hnum := le_trans hp2 (le_mul_of_one_le_right hk hu)
    refine (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ T^(8*2:ℕ))).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hT (by norm_num))
  · rw [div_pow,mul_pow,← pow_mul,←mul_div_assoc]
    gcongr <;> norm_num
  · unfold K; exact le_of_eq (by ring)

theorem second_err :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
      (1+|t|) * ‖Dζ .second (critical t) - Dpoly T .second (critical t)‖ ≤ C * Dfn T t ∧
      ‖Dζ .second (critical t) - Dpoly T .second (critical t)‖^2 ≤ C * Dfn T t := by
  obtain ⟨P,hP,h⟩ := norm_sub_D2tr_low
  let K := 2*(P+P^2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K+2048^2,by positivity,fun T hT t => ?_⟩
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hu : 1 ≤ 1+|t| := by simp
  have hd := Dfn_nonneg ht' t
  by_cases high : T^(5/4:ℝ) < |t|
  · have he := norm_sub_D2tr_high ht high.le
    have hsq : (1+|t|)^2 ≤ Dfn T t := by
      rw [Dfn,if_pos high,mul_one]
      exact (pow_le_pow_right₀ hu (by norm_num : 2 ≤ 4)).trans
        (le_add_of_nonneg_left (by positivity))
    have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+|t| by positivity)
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) he 2
    unfold Dζ Dpoly
    constructor <;> linarith only [h₁,h₂,hsq,mul_nonneg hK hd,hd]
  · have he := second_err_low ht hu hP (norm_nonneg _) (h T hT t (le_of_not_gt high))
    have hd' : K * (T^2/(1+|t|)^4 + (1+|t|)/T^3) ≤ (K+2048^2)*Dfn T t := by
      rw [Dfn,if_neg high,mul_zero,add_zero]; gcongr; linarith
    exact ⟨he.1.trans hd',he.2.trans hd'⟩

theorem deriv_err (i : Order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
      (1+|t|) * ‖Dζ i (critical t) - Dpoly T i (critical t)‖ ≤ C * Dfn T t ∧
      ‖Dζ i (critical t) - Dpoly T i (critical t)‖^2 ≤ C * Dfn T t := by
  cases i
  · exact first_err
  · exact second_err

end Gram979
end

end

section


/- SPDX-License-Identifier: Apache-2.0
   Detector normalization and pointwise inequalities.
   The mollifier norm adapts STVA217 part 15 to marked tapers. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1300000
namespace Gram979
open Poisson EF

theorem sum_tap_sqrt (g : MarkedTap) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ k ∈ Krange θ T, |MK.BHB.bcoef g θ T k| / Real.sqrt k ≤ 2 * T ^ (θ / 2) := by
  have hT0 : 0 ≤ T := by linarith
  have hy0 : 0 ≤ T ^ θ := Real.rpow_nonneg hT0 θ
  calc ∑ k ∈ Krange θ T, |MK.BHB.bcoef g θ T k| / Real.sqrt k
      ≤ ∑ k ∈ Krange θ T, 1 / Real.sqrt k := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact div_le_div_of_nonneg_right (abs_bMarked_le_one_of_mem_Krange g hk) (Real.sqrt_nonneg _)
    _ ≤ 2 * Real.sqrt (⌊ymol θ T⌋₊ : ℝ) := BD.sum_Icc_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt (T ^ θ) := by
        have : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le hy0
        have := Real.sqrt_le_sqrt this
        linarith
    _ = 2 * T ^ (θ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
        congr 2
        ring
theorem norm_moll (g : MarkedTap) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖MK.BHB.Bmol g θ T s‖ ≤ 2 * T ^ (θ / 2) := by
  unfold MK.BHB.Bmol
  calc ‖∑ k ∈ Krange θ T, (MK.BHB.bcoef g θ T k : ℂ) * (k : ℂ) ^ (-s)‖
      ≤ ∑ k ∈ Krange θ T, ‖(MK.BHB.bcoef g θ T k : ℂ) * (k : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Krange θ T, |MK.BHB.bcoef g θ T k| / Real.sqrt k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : 0 < k := one_le_of_mem_Krange hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hk0,
          Complex.neg_re, hs, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg k)]
        exact (div_eq_mul_inv _ _).symm
    _ ≤ 2 * T ^ (θ / 2) := sum_tap_sqrt g hθ hT

def Row.moll (a : Row) (θ T : ℝ) (s : ℂ) : ℂ :=
  MK.BHB.Bmol a.tap θ T s / (Real.log T : ℂ)^a.ord.n

theorem Row.norm_moll_le (a : Row) {θ T : ℝ} (hθ : 0 < θ) (hT : 3 ≤ T)
    {s : ℂ} (hs : s.re = 1/2) : ‖a.moll θ T s‖ ≤ 2*T^(θ/2) := by
  have hl := one_le_log_of_three_le hT
  rw [Row.moll,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hl)).trans
    (norm_moll a.tap hθ (by linarith : 1 < T) hs)

theorem Row.value_eq (a : Row) (θ T : ℝ) (s : ℂ) :
    a.value θ T s = Dζ a.ord s * a.moll θ T s := by
  unfold Row.value Row.moll
  cases a.ord <;> simp [Dζ,detector,markedTapDetector,Order.n,mul_div_assoc]

theorem Dpoly_eq (i : Order) (T : ℝ) (s : ℂ) :
    Dpoly T i s = (-1:ℂ)^i.n *
      ∑ m ∈ Mrange (Xtr T), (cut i T m:ℂ) * (m:ℂ)^(-s) := by
  cases i <;> simp [Dpoly,Order.n,Dtr,D2tr,dlog,cut,extra]

theorem Row.tr_eq (a : Row) (θ T : ℝ) (s : ℂ) :
    a.tr θ T s = Dpoly T a.ord s * a.moll θ T s := by
  rw [Row.tr,gen_Ztr,Row.moll,Dpoly_eq,MK.BHB.Bmol,Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Row.coef,Row.scale,Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem complex_prod_error (x y p q : ℂ) :
    ‖x*star y - p*star q‖ ≤
      ‖x‖ * ‖y-q‖ + ‖x-p‖ * ‖y‖ + ‖x-p‖ * ‖y-q‖ := by
  have he : x*star y - p*star q =
      (x * star (y-q) + (x-p) * star y) - (x-p)*star (y-q) := by
    rw [star_sub]; ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  apply add_le_add
  · refine (norm_add_le _ _).trans ?_; rw [norm_mul,norm_mul,norm_star,norm_star]
  · rw [norm_mul,norm_star]

theorem raw_prod_le (i j : Order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
      ‖Dζ i (critical t) * star (Dζ j (critical t)) -
        Dpoly T i (critical t) * star (Dpoly T j (critical t))‖ ≤ C * Dfn T t := by
  obtain ⟨A,hA,h₁⟩ := Dζ_bound i
  obtain ⟨B,hB,h₂⟩ := Dζ_bound j
  obtain ⟨P,hP,h₃⟩ := deriv_err i
  obtain ⟨Q,hQ,h₄⟩ := deriv_err j
  refine ⟨A*Q+B*P+(P+Q)/2,by positivity,fun T hT t => ?_⟩
  obtain ⟨p,p'⟩ := h₃ T hT t
  obtain ⟨q,q'⟩ := h₄ T hT t
  let x := Dζ i (critical t)
  let y := Dζ j (critical t)
  let u := Dpoly T i (critical t)
  let v := Dpoly T j (critical t)
  have h₅ := mul_le_mul_of_nonneg_right (h₁ t) (norm_nonneg (y-v))
  have h₆ := mul_le_mul_of_nonneg_left (h₂ t) (norm_nonneg (x-u))
  have h₇ := mul_le_mul_of_nonneg_left q hA
  have h₈ := mul_le_mul_of_nonneg_left p hB
  refine (complex_prod_error x y u v).trans ?_
  unfold x y u v at *
  linarith only [h₅,h₆,h₇,h₈,p',q',sq_nonneg
    (‖Dζ i (critical t) - Dpoly T i (critical t)‖ - ‖Dζ j (critical t) - Dpoly T j (critical t)‖)]

theorem prod_error_le (a b : Row) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 3 ≤ T → ∀ t : ℝ,
      |prod (a.value θ T (critical t)) (b.value θ T (critical t)) -
       prod (a.tr θ T (critical t)) (b.tr θ T (critical t))| ≤ C*T^θ*Dfn T t := by
  obtain ⟨C,hC,h⟩ := raw_prod_le a.ord b.ord
  refine ⟨4*C,by positivity,fun T hT t => ?_⟩
  have ht : 0 < T := by linarith
  have hd := Dfn_nonneg ht t
  let s := critical t
  have he : a.value θ T s * star (b.value θ T s) - a.tr θ T s * star (b.tr θ T s) =
      (Dζ a.ord s * star (Dζ b.ord s) -
       Dpoly T a.ord s * star (Dpoly T b.ord s)) * (a.moll θ T s * star (b.moll θ T s)) := by
    rw [Row.value_eq,Row.value_eq,Row.tr_eq,Row.tr_eq,star_mul,star_mul]
    ring
  rw [prod,prod,←Complex.sub_re,he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  refine (mul_le_mul (h T (by linarith) t)
    (mul_le_mul (a.norm_moll_le hθ hT (critical_re t)) (b.norm_moll_le hθ hT (critical_re t))
      (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm (2:ℝ) _ 2, ← Real.rpow_add ht, add_halves]
  ring

end Gram979
end

end

section



noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 900000
namespace Gram979
open EF

theorem tendsto_power {f : ℝ → ℝ} {a : ℝ} (ha : a < 1) (b : ℕ)
    (h : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |f T| ≤ C * T^a * Real.log T^b) :
    Tendsto (fun T : ℝ => f T / T / Real.log T) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₀,h₀⟩ := negl_of_power (f := fun t => |f t|) ha b h (half_pos hδ)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (3:ℝ)] with T hT hT3
  have ht : 0 < T := by linarith
  have hl := one_le_log_of_three_le hT3
  rw [dist_zero_right,Real.norm_eq_abs, abs_div,abs_div,abs_of_pos ht,abs_of_nonneg (by linarith : 0 ≤ Real.log T)]
  refine lt_of_le_of_lt (div_le_self (by positivity) hl) ?_
  rw [div_lt_iff₀ ht]
  exact lt_of_le_of_lt (h₀ T hT) (mul_lt_mul_of_pos_right (half_lt_self hδ) ht)

theorem pole_limit (a b : Row) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => pole w θ T (a.coef θ T) (b.coef θ T) / T / Real.log T)
      atTop (𝓝 0) :=
  tendsto_power (f := fun T => pole w θ T (a.coef θ T) (b.coef θ T))
    (by linarith : 1/2+θ < 1) 2 (pole_le a b w hθ hθ')

theorem zeros_close (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T →
      Summable (fun z : Z => TMA.cw w.h T z * prod (a.value θ T z) (b.value θ T z)) ∧
      |zeros w T (a.value θ T) (b.value θ T) - zeros w T (a.tr θ T) (b.tr θ T)| ≤ C*T^θ := by
  obtain ⟨C,hC,h⟩ := prod_error_le a b hθ
  obtain ⟨D,hD⟩ := zero_sum_Dfn w
  refine ⟨C*D,fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have ht2 : 2 ≤ T := by linarith
  let P := fun z : Z => TMA.cw w.h T z * prod (a.value θ T z) (b.value θ T z)
  let Q := fun z : Z => TMA.cw w.h T z * prod (a.tr θ T z) (b.tr θ T z)
  let V := fun z : Z => (Zeta23.zeroMult z:ℝ) * Dfn T (z:ℂ).im * w.h ((z:ℂ).im/T)
  have hsQ : Summable Q := (zero_polar hRH w θ ht2 (a.coef θ T) (b.coef θ T)).1
  have hsV : Summable V := (hD T ht2).1
  have hpt : ∀ z : Z, ‖P z - Q z‖ ≤ C*T^θ * V z := by
    intro z
    have hcw : 0 ≤ TMA.cw w.h T z := mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
    have hz : critical (z:ℂ).im = (z:ℂ) := (zero_eq hRH z).symm
    have hh := h T hT (z:ℂ).im
    rw [hz] at hh
    unfold P Q
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hcw]
    refine (mul_le_mul_of_nonneg_left hh hcw).trans_eq ?_
    unfold TMA.cw V; ring
  have hsD : Summable (fun z => ‖P z - Q z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsV.mul_left _)
  have hsP : Summable P := (hsD.of_norm.add hsQ).congr (fun z => sub_add_cancel _ _)
  refine ⟨hsP,?_⟩
  change |∑' z, P z - ∑' z, Q z| ≤ _
  rw [← hsP.tsum_sub hsQ,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsD).trans ((hsD.tsum_le_tsum hpt (hsV.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (hD T ht2).2 (by positivity : 0 ≤ C*T^θ)).trans_eq (by ring)

theorem zero_error_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => (zeros w T (a.value θ T) (b.value θ T) -
      zeros w T (a.tr θ T) (b.tr θ T)) / T / Real.log T) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := zeros_close a b hRH w hθ
  refine tendsto_power (f := fun T => zeros w T (a.value θ T) (b.value θ T) -
    zeros w T (a.tr θ T) (b.tr θ T)) (by linarith : θ < 1) 0 ⟨C,3,fun T hT => ?_⟩
  simpa only [pow_zero,mul_one] using (h T hT).2

theorem plain_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => line w T (fun _ => 1) (a.tr θ T) (b.tr θ T) / T)
      atTop (𝓝 (w.kap1/(2*π) * a.part b θ 0)) := by
  have h := main_limit a b hRH w hθ hθ' (by norm_num : 0 ≤ 1)
  simp only [pow_zero, one_mul,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [Row.tr,Row.tr,line_plain_eq w θ hT]

end Gram979
end

end

section


/- Small arguments of a compact-Fourier-support weight. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red
open scoped BigOperators Real
set_option maxHeartbeats 900000

namespace Gram979

theorem diff_Hc (w : Weight) : Differentiable ℂ (Hc w) := by
  intro z
  let F := fun (u : ℂ) (t : ℝ) => w.k t * cexp (I * u * (t:ℂ))
  let D := fun (u : ℂ) (t : ℝ) => w.k t * (cexp (I * u * (t:ℂ)) * (I * (t:ℂ)))
  have hc : ∀ u, Continuous (F u) := fun u =>
    w.k_contDiff.continuous.mul (by fun_prop)
  have hd : ∀ u, Continuous (D u) := fun u =>
    w.k_contDiff.continuous.mul (by fun_prop)
  have hi : Integrable (F z) := (hc z).integrable_of_hasCompactSupport
    (TMA.Kernel.k_hasCompactSupport w.toHeightWeight).mul_right
  let C := Real.exp ((‖z‖+1)*w.kappa) * w.kappa
  have hder : ∀ t : ℝ, ∀ u : ℂ, HasDerivAt (fun v => F v t) (D u t) u := by
    intro t u
    have h := (((hasDerivAt_id' u).const_mul I).mul_const (t:ℂ)).cexp.const_mul (w.k t)
    simpa only [F,D,mul_one] using h
  have hb : ∀ t : ℝ, ∀ u ∈ Metric.ball z 1, ‖D u t‖ ≤ C * ‖w.k t‖ := by
    intro t u hu
    by_cases h : w.k t = 0
    · simp [D,h]
    have hκ := w.k_supp t h
    have hu' : ‖u‖ ≤ ‖z‖+1 := by
      rw [Metric.mem_ball,dist_eq_norm] at hu
      linarith only [norm_sub_norm_le u z,hu]
    have hr : (I*u*(t:ℂ)).re ≤ (‖z‖+1)*w.kappa := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul hu' hκ (abs_nonneg _) (by positivity)
    unfold D
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_exp,mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr hr) hκ (abs_nonneg _) (by positivity)) (norm_nonneg _)
  have hi' : Integrable (fun t => C * ‖w.k t‖) :=
    (TMA.Kernel.k_integrable w.toHeightWeight).norm.const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := F) (F' := D) (x₀ := z) (s := Metric.ball z 1) (bound := fun t => C * ‖w.k t‖)
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    hi (hd z).aestronglyMeasurable (Eventually.of_forall hb) hi'
    (Eventually.of_forall fun t u _ => hder t u)
  exact h.2.differentiableAt

theorem weight_near (w : Weight) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ x y : ℝ,
      |x| ≤ |y| → |y| < r → w.h x ≤ C * w.h y := by
  have he : ∀ x : ℝ, w.h x = ‖Hc w (x:ℂ)‖ := by
    intro x
    rw [Hc,w.h_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.h_nonneg _)]
  have ha : AnalyticAt ℂ (Hc w) 0 := (diff_Hc w).analyticAt _
  by_cases hz : Hc w =ᶠ[𝓝 (0:ℂ)] 0
  · obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hz
    refine ⟨0,r,le_rfl,hr,fun x y hxy hy => ?_⟩
    have hx' : (x:ℂ) ∈ Metric.ball (0:ℂ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using
        (hxy.trans_lt hy)
    have hx : Hc w x = 0 := h hx'
    rw [he,hx,norm_zero,zero_mul]
  · obtain ⟨n,g,hg,hg0,hfg⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hp : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
    have hc := hg.continuousAt.norm
    have hl := hc.eventually (Ioi_mem_nhds (by linarith : ‖g 0‖/2 < ‖g 0‖))
    have hu := hc.eventually (Iio_mem_nhds (by linarith : ‖g 0‖ < 2*‖g 0‖))
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hfg.and (hl.and hu))
    refine ⟨4,r,by norm_num,hr,fun x y hxy hy => ?_⟩
    have hx' : (x:ℂ) ∈ Metric.ball (0:ℂ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using
        (hxy.trans_lt hy)
    have hy' : (y:ℂ) ∈ Metric.ball (0:ℂ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hy
    obtain ⟨hex,_,hux⟩ := h hx'
    obtain ⟨hey,hly,_⟩ := h hy'
    have hle : ‖g (x:ℂ)‖ ≤ 4*‖g (y:ℂ)‖ := by
      change ‖g (x:ℂ)‖ < 2*‖g 0‖ at hux
      change ‖g 0‖/2 < ‖g (y:ℂ)‖ at hly
      linarith only [hux,hly]
    rw [he,he y,hex,hey]
    simp only [sub_zero, norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ |y|^n * (4*‖g (y:ℂ)‖) := by gcongr
      _ = _ := by ring

end Gram979
end

end

section



/- Plain (no gamma factor) moments at the original and a shorter height. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000

namespace Gram979

def square (a : Row) (w : Weight) (θ T t : ℝ) :=
  w.h (t/T) * ‖a.tr θ T (critical t)‖^2

def err (w : Weight) (T t : ℝ) :=
  w.h (t/T) * Real.log (2+|t|) * Dfn T t

theorem square_nn (a : Row) (w : Weight) (θ T t : ℝ) : 0 ≤ square a w θ T t :=
  mul_nonneg (w.h_nonneg _) (sq_nonneg _)

theorem err_nn (w : Weight) {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ err w T t :=
  mul_nonneg (mul_nonneg (w.h_nonneg _) (log_two_add_nonneg (abs_nonneg _))) (Dfn_nonneg hT _)

theorem err_ge (w : Weight) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    w.h (t/T) * Dfn T t ≤ 2 * err w T t := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2+|t| by simp)
  have ht : 1 ≤ 2*Real.log (2+|t|) := by linarith only [hl,Real.log_two_gt_d9]
  exact (le_mul_of_one_le_left (mul_nonneg (w.h_nonneg _) (Dfn_nonneg hT t)) ht).trans_eq
    (by unfold err; ring)

theorem square_int (a : Row) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (square a w θ T) :=
  integrable_tr (w.h_int.comp_div hT.ne') θ T (a.coef θ T)

theorem square_mean (a : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => (∫ t, square a w θ T t) / T) atTop
      (𝓝 (w.kap1 * a.part a θ 0)) := by
  have hp : (0:ℝ) < 2*π := Real.two_pi_pos
  have h := (plain_limit a a hRH w hθ hθ').const_mul (2*π)
  have he : 2*π * (w.kap1/(2*π) * a.part a θ 0) = w.kap1 * a.part a θ 0 := by field_simp
  rw [he] at h
  refine h.congr fun T => ?_
  simp only [line,square,prod_self,mul_one,critical]
  rw [←mul_div_assoc,←mul_assoc (2*π) (1/(2*π)),mul_one_div_cancel hp.ne',one_mul]

/-- An integrable nonnegative majorant of total mass o(T). -/
structure Small (R : ℝ → ℝ → ℝ) : Prop where
  good : ∀ᶠ T in atTop, Integrable (R T) ∧ ∀ t, 0 ≤ R T t
  lim : Tendsto (fun T => (∫ t, R T t) / T) atTop (𝓝 0)

theorem Small.add {R S : ℝ → ℝ → ℝ} (hr : Small R) (hs : Small S) :
    Small (fun T t => R T t + S T t) := by
  constructor
  · filter_upwards [hr.good,hs.good] with T hR hS
    exact ⟨hR.1.add hS.1,fun t => add_nonneg (hR.2 t) (hS.2 t)⟩
  · have h := hr.lim.add hs.lim
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hr.good,hs.good] with T hR hS
    rw [integral_add hR.1 hS.1,add_div]

theorem Small.smul {R : ℝ → ℝ → ℝ} (hr : Small R) {c : ℝ} (hc : 0 ≤ c) :
    Small (fun T t => c * R T t) := by
  constructor
  · filter_upwards [hr.good] with T hR
    exact ⟨hR.1.const_mul c, fun t => mul_nonneg hc (hR.2 t)⟩
  · have h := hr.lim.const_mul c
    rw [mul_zero] at h
    refine h.congr fun T => ?_
    rw [integral_const_mul,mul_div_assoc]

theorem rpow_div_tendsto {q : ℝ} (hq : q < 1) :
    Tendsto (fun T : ℝ => T^q/T) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop (by linarith : 0 < 1-q)).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  change (T^(1-q))⁻¹ = T^q/T
  rw [Real.rpow_sub hT,Real.rpow_one,inv_div]

theorem shorter_square (a : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ q : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) (hq : 0 < q) (hq' : q < 1) :
    Small (fun T => square a w θ (T^q)) := by
  constructor
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact ⟨square_int a w θ (by positivity),square_nn a w θ _⟩
  · have h := ((square_mean a hRH w hθ hθ').comp (tendsto_rpow_atTop hq)).mul
      (rpow_div_tendsto hq')
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simp only [Function.comp_apply]
    have hqT := Real.rpow_pos_of_pos hT q
    field_simp

theorem small_err (w : Weight) {θ : ℝ} (hθ' : θ < 1) {X : ℝ → ℝ} (hX : Tendsto X atTop atTop) :
    Small (fun T t => T^θ * err w (X T) t) := by
  obtain ⟨C,hC⟩ := integral_Dfn w
  have hgood := hX.eventually (eventually_ge_atTop (2:ℝ))
  constructor
  · filter_upwards [hgood,eventually_gt_atTop (0:ℝ)] with T hT hT0
    exact ⟨(hC _ hT).1.const_mul _,fun t => mul_nonneg (by positivity)
      (err_nn w (by linarith : 0 < X T) t)⟩
  · have h := (rpow_div_tendsto hθ').mul_const C
    rw [zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hgood,eventually_gt_atTop (0:ℝ)] with T hT hT0
    have hnn : 0 ≤ ∫ t, err w (X T) t :=
      integral_nonneg (err_nn w (by linarith : 0 < X T))
    rw [integral_const_mul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hC _ hT).2 (by positivity : 0 ≤ T^θ)) hT0.le).trans_eq (by ring)

theorem shifted_height {q θ T : ℝ} (hT : 0 < T) (hq : 0 < q) :
    (T^q)^(θ/q) = T^θ := by
  rw [← Real.rpow_mul hT.le,mul_div_cancel₀ _ hq.ne']

theorem shift_value (a : Row) {q T : ℝ} (θ : ℝ) (hT : 0 < T) (hq : 0 < q) (s : ℂ) :
    a.value θ T s = (q:ℂ)^a.ord.n * a.value (θ/q) (T^q) s := by
  have he : MK.BHB.Bmol a.tap θ T s = MK.BHB.Bmol a.tap (θ/q) (T^q) s := by
    unfold MK.BHB.Bmol MK.BHB.bcoef Krange ymol
    rw [shifted_height hT hq]
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Row.value_eq,Row.value_eq,Row.moll,Row.moll,he,Real.log_rpow hT,
    Complex.ofReal_mul,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem shift_value_sq (a : Row) {q T : ℝ} (θ : ℝ) (hT : 0 < T)
    (hq : 0 < q) (hq' : q < 1) (s : ℂ) :
    ‖a.value θ T s‖^2 ≤ ‖a.value (θ/q) (T^q) s‖^2 := by
  rw [shift_value a θ hT hq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hq.le hq'.le)) _


theorem small_weight_comparison (w : Weight) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T^(1-2*δ) →
      w.h (t/T) ≤ B * w.h (t/T^(1-δ)) := by
  obtain ⟨B,r,hB,hr,h⟩ := weight_near w
  refine ⟨B,hB,?_⟩
  have ht := (tendsto_rpow_atTop hδ).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (Iio_mem_nhds hr)] with T hT he
  have hT0 : 0 < T := by linarith
  have hx := Real.rpow_pos_of_pos hT0 (1-δ)
  have hXT : T^(1-δ) ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show 1-δ ≤ 1 by linarith)
  intro t ht'
  apply h
  · rw [abs_div,abs_div,abs_of_pos hT0,abs_of_pos hx]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hx hXT
  · rw [abs_div,abs_of_pos hx]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ht' hx.le) ?_
    rw [← Real.rpow_sub hT0,show 1-2*δ-(1-δ) = -δ by ring,Real.rpow_neg hT0.le]
    exact he

theorem square_near (a : Row) (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 3 ≤ T → ∀ t : ℝ,
      |square a w θ T t - w.h (t/T) * ‖a.value θ T (critical t)‖^2| ≤
        D * (T^θ * err w T t) := by
  obtain ⟨C,hC,h⟩ := prod_error_le a a hθ
  refine ⟨2*C,by positivity,fun T hT t => ?_⟩
  have ht : 0 < T := by linarith
  have hp := h T hT t
  rw [prod_self,prod_self] at hp
  rw [square,abs_sub_comm,←mul_sub,abs_mul,abs_of_nonneg (w.h_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hp (w.h_nonneg _)).trans ?_
  rw [mul_left_comm (w.h _) (C * T^θ)]
  exact (mul_le_mul_of_nonneg_left (err_ge w ht t)
    (by positivity : 0 ≤ C*T^θ)).trans_eq (by ring)


theorem low_square (a : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : 2*θ+δ < 1) :
    ∃ R : ℝ → ℝ → ℝ, Small R ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      |t| ≤ T^(1-2*δ) → square a w θ T t ≤ R T t := by
  let q := 1-δ
  have hq : 0 < q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have hθ' : 0 < θ/q := by positivity
  have hθ'' : θ/q < 1/2 := by rw [div_lt_iff₀ hq]; unfold q; linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨B,hB,hcmp⟩ := small_weight_comparison w hδ
  obtain ⟨C,hC,h₁⟩ := square_near a w hθ
  obtain ⟨D,hD,h₂⟩ := square_near a w hθ'
  have hx := tendsto_rpow_atTop hq
  have hs := (shorter_square a hRH w hθ' hθ'' hq hq').add
    ((small_err w hθ1 hx).smul hD)
  refine ⟨_,(hs.smul hB).add ((small_err w hθ1 tendsto_id).smul hC),?_⟩
  filter_upwards [hcmp,eventually_ge_atTop (3:ℝ),hx.eventually (eventually_ge_atTop (3:ℝ))]
    with T hT ht ht'
  intro t htlow
  have ht0 : 0 < T := by linarith
  have ha := (abs_le.mp (h₁ T ht t)).2
  have hb := (abs_le.mp (h₂ (T^q) ht' t)).1
  rw [shifted_height ht0 hq] at hb
  have hv := mul_le_mul (hT t htlow) (shift_value_sq a θ ht0 hq hq' (critical t))
    (sq_nonneg _) (mul_nonneg hB (w.h_nonneg _))
  have hw : w.h (t/T^q) * ‖a.value (θ/q) (T^q) (critical t)‖^2 ≤
      square a w (θ/q) (T^q) t + D * (T^θ * err w (T^q) t) := by linarith only [hb]
  change square a w θ T t ≤ B * (square a w (θ/q) (T^q) t + D*(T^θ*err w (T^q) t)) +
    C * (T^θ*err w T t)
  calc _ ≤ w.h (t/T) * ‖a.value θ T (critical t)‖^2 + C*(T^θ*err w T t) := by linarith only [ha]
    _ ≤ _ := add_le_add (hv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hB)) le_rfl

end Gram979
end

end

section



/- The tails for the normalized gamma factor. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000

namespace Gram979

def gap (T t : ℝ) : ℝ := |Zeta23.EF.gammaBracket t / Real.log T - 1|

theorem gap_nn (T t : ℝ) : 0 ≤ gap T t := abs_nonneg _

def decay (T t : ℝ) : ℝ := (1+(t/T)^2)⁻¹/T

theorem small_decay : Small decay := by
  constructor
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact ⟨(integrable_inv_one_add_sq.comp_div hT.ne').div_const T,
      fun t => by unfold decay; positivity⟩
  · have h : Tendsto (fun T : ℝ => (∫ s : ℝ, (1+s^2)⁻¹) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    unfold decay
    rw [integral_div, Measure.integral_comp_div (fun s : ℝ => (1+s^2)⁻¹),
      abs_of_pos hT, smul_eq_mul]
    field_simp

theorem mass_row (a : Row) {θ T : ℝ} (hθ : θ < 1/2) (hT : 3 ≤ T) :
    mass (a.coef θ T) θ T ≤ 18 * T^2 := by
  have ht : 0 < T := by linarith
  have hx := Xtr_pos ht
  have hcard : ((Mrange (Xtr T)).card:ℝ) ≤ 2*Xtr T := by
    rw [Mrange,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) hθ.le
  unfold mass
  calc _ ≤ ∑ _ ∈ Krange θ T, ∑ _ ∈ Mrange (Xtr T), (9:ℝ) :=
          Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun m hm => rowcoef_le a hT hh hm
    _ ≤ T^(1/2:ℝ) * (2*Xtr T * 9) := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul ((BD.card_Krange_le ht.le).trans hp)
          (mul_le_mul_of_nonneg_right hcard (by norm_num)) (by positivity) (by positivity)
    _ = 18 * (T^(1/2:ℝ) * Xtr T) := by ring
    _ = _ := by rw [Xtr, ← Real.rpow_add ht]; norm_num

theorem gap_global :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 3 ≤ T → ∀ t : ℝ, gap T t ≤ D*T*(1+|t/T|) := by
  obtain ⟨C,hC⟩ := abs_gammaBracket_le
  refine ⟨|C|+1,by positivity,fun T hT t => ?_⟩
  have ht : 0 < T := by linarith
  have hl := one_le_log_of_three_le hT
  have he : |Zeta23.EF.gammaBracket t| ≤ |C| * (1+|t|) := by
    exact (hC t).trans (mul_le_mul (le_abs_self _) (log_two_add_le (abs_nonneg _))
      (log_two_add_nonneg (abs_nonneg _)) (abs_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_one,abs_of_nonneg (by linarith : 0 ≤ Real.log T),
    abs_div,abs_of_pos ht]
  refine (add_le_add (div_le_self (abs_nonneg _) hl) le_rfl).trans ?_
  have hb : 1+|t| ≤ T*(1+|t|/T) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ ht.ne']; linarith
  calc _ ≤ |C| * (1+|t|)+1 := add_le_add he le_rfl
    _ ≤ (|C|+1)*(1+|t|) := by linarith only [abs_nonneg t]
    _ ≤ (|C|+1)*(T*(1+|t|/T)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem pow_tail {δ T t : ℝ} {N : ℕ} (hN : 6 ≤ δ*(N:ℝ)) (hT : 1 ≤ T)
    (ht : T^(1+δ) ≤ |t|) : T^6 ≤ (1+|t/T|)^N := by
  have hT0 : 0 < T := by linarith
  have he : T^δ ≤ |t/T| := by
    rw [abs_div,abs_of_pos hT0,le_div_iff₀ hT0,←Real.rpow_add_one hT0.ne',add_comm]; exact ht
  calc _ = T^(6:ℝ) := by norm_num
    _ ≤ T^(δ*N) := Real.rpow_le_rpow_of_exponent_le hT hN
    _ = (T^δ)^N := Real.rpow_mul_natCast hT0.le _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (he.trans (by linarith)) N

theorem high_square (a : Row) (w : Weight) {θ δ : ℝ} (hθ : θ < 1/2) (hδ : 0 < δ) :
    ∃ R : ℝ → ℝ → ℝ, Small R ∧ ∀ T : ℝ, 3 ≤ T → ∀ t : ℝ,
      T^(1+δ) ≤ |t| → gap T t * square a w θ T t ≤ R T t := by
  obtain ⟨N,hN⟩ := exists_nat_ge (6/δ)
  have hn : 6 ≤ δ*(N:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hN
  obtain ⟨C,hC0,hC⟩ := w.h_decay' (N+3)
  obtain ⟨D,hD0,hD⟩ := gap_global
  refine ⟨_,small_decay.smul (by positivity : 0 ≤ D*C*18^2),fun T hT t ht => ?_⟩
  have hT0 : 0 < T := by linarith
  have hp := pow_tail hn (by linarith : 1 ≤ T) ht
  let x := 1+|t/T|
  have hx : 0 < x := by unfold x; positivity
  have hf : ‖a.tr θ T (critical t)‖ ≤ 18*T^2 :=
    (tr_le _ _ _ (critical_re t)).trans (mass_row a hθ hT)
  have hg : w.h (t/T) ≤ C/x^(N+3) := (le_abs_self _).trans (hC _)
  have hq : C/x^(N+3) ≤ C/(T^6*x^3) := by
    rw [pow_add]
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (mul_le_mul_of_nonneg_right hp (by positivity))
  unfold square
  calc _ ≤ D*T*x * (C/(T^6*x^3) * (18*T^2)^2) :=
          mul_le_mul (hD T hT t)
            (mul_le_mul (hg.trans hq) (pow_le_pow_left₀ (norm_nonneg _) hf 2)
              (sq_nonneg _) (by positivity)) (mul_nonneg (w.h_nonneg _) (sq_nonneg _))
            (by positivity)
    _ = D*C*18^2 * ((x^2)⁻¹/T) := by field_simp
    _ ≤ D*C*18^2 * decay T t :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (one_add_abs_sq_inv_le (t/T)) hT0.le) (by positivity)

end Gram979
end

end

section


/- The gamma bracket can be frozen at log T in these moments. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000

namespace Gram979

theorem gap_range {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T^(1+δ) →
      gap T t ≤ 2 ∧ (T^(1-2*δ) ≤ |t| → gap T t ≤ 3*δ) := by
  obtain ⟨C,hC,h⟩ := TMA.Kernel.rho_bound
  let B := C + |Real.log (2*π)| + Real.log 2
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (B/δ))] with T hT hB
  have ht : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have hl0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hb : B ≤ δ*Real.log T := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hB
  unfold B at hb
  have hx := Real.one_le_rpow ht1 (show 0 ≤ 1+δ by linarith)
  have hx0 : 0 < T^(1+δ) := by positivity
  intro t ht'
  have hr : |TMA.Kernel.rho t| ≤ C := (h t).trans
    (div_le_self hC (by nlinarith))
  unfold TMA.Kernel.rho at hr
  have hs : t^2+1 ≤ 2 * (T^(1+δ))^2 := by
    rw [←sq_abs t]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) ht' 2
    have h₂ : 1 ≤ (T^(1+δ))^2 := one_le_pow₀ hx
    linarith
  have hu := Real.log_le_log (by positivity : 0 < t^2+1) hs
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_rpow ht] at hu
  norm_num at hu
  have hs' : 0 ≤ Real.log (t^2+1) := Real.log_nonneg (by nlinarith)
  have hL2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hπ : -|Real.log (2*π)| ≤ Real.log (2*π) := neg_abs_le _
  have hπ' := le_abs_self (Real.log (2*π))
  have hg : Zeta23.EF.gammaBracket t ≤ (1+2*δ)*Real.log T := by
    linarith only [hu,hb,hπ,(abs_le.mp hr).2,hL2]
  have hg' : -δ*Real.log T ≤ Zeta23.EF.gammaBracket t := by
    linarith only [hb,hs',hπ',(abs_le.mp hr).1,hL2]
  have hδL := mul_lt_mul_of_pos_right hδ' hl0
  have hδ0 := mul_pos hδ hl0
  constructor
  · rw [gap,abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hl0]
      linarith only [hg',hδL,hl0]
    · rw [sub_le_iff_le_add,div_le_iff₀ hl0]
      linarith only [hg,hδL,hl0]
  · intro hlo
    have hslo : (T^(1-2*δ))^2 ≤ t^2+1 := by
      rw [←sq_abs t]
      exact (pow_le_pow_left₀ (by positivity) hlo 2).trans (le_add_of_nonneg_right one_pos.le)
    have hlog := Real.log_le_log (by positivity) hslo
    rw [Real.log_pow,Real.log_rpow ht] at hlog
    norm_num at hlog
    rw [gap,abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hl0]
      linarith only [hlog,hb,hπ',(abs_le.mp hr).1,hL2]
    · rw [sub_le_iff_le_add,div_le_iff₀ hl0]
      linarith only [hg,hδ0]


theorem square_gap (a : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : δ < 1/2) (hδθ : 2*θ+δ < 1) :
    ∃ R : ℝ → ℝ → ℝ, Small R ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      gap T t * square a w θ T t ≤ 3*δ * square a w θ T t + R T t := by
  obtain ⟨R,hR,hlo⟩ := low_square a hRH w hθ hδ hδθ
  obtain ⟨S,hS,hhi⟩ := high_square a w (by linarith : θ < 1/2) hδ
  refine ⟨_,(hR.smul (show (0:ℝ) ≤ 2 by norm_num)).add hS,?_⟩
  filter_upwards [hlo,hR.good,hS.good,gap_range hδ hδ',
    eventually_ge_atTop (3:ℝ)] with T hT hR' hS' hg ht
  intro t
  have hr := hR'.2 t
  have hs := hS'.2 t
  have hnn := square_nn a w θ T t
  have hnn' := mul_nonneg (show 0 ≤ 3*δ by positivity) hnn
  rcases le_total |t| (T^(1+δ)) with hu | hu
  · obtain ⟨h₁,h₂⟩ := hg t hu
    rcases le_total |t| (T^(1-2*δ)) with hl | hl
    · exact (mul_le_mul h₁ (hT t hl) hnn (by norm_num)).trans
        ((le_add_of_nonneg_right hs).trans (le_add_of_nonneg_left hnn'))
    · exact (mul_le_mul_of_nonneg_right (h₂ hl) hnn).trans (le_add_of_nonneg_right (by positivity))
  · exact (hhi T ht t hu).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*R T t)).trans (le_add_of_nonneg_left hnn'))

end Gram979
end

end

section


/- Removing the gamma bracket after normalizing by log T. -/
noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open Mixed979
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000

namespace Gram979

def rest (a b : Row) (w : Weight) (θ T t : ℝ) :=
  w.h (t/T) * (Zeta23.EF.gammaBracket t / Real.log T - 1) *
    prod (a.tr θ T (critical t)) (b.tr θ T (critical t))

theorem rest_eq (a b : Row) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    line w T Zeta23.EF.gammaBracket (a.tr θ T) (b.tr θ T) / Real.log T -
      line w T (fun _ => 1) (a.tr θ T) (b.tr θ T) =
      (1/(2*π)) * ∫ t, rest a b w θ T t := by
  have h₁ := (line_polar w θ T (gamma_int w hT) (a.coef θ T) (b.coef θ T)).1
  have h₂ := (line_polar w θ T (plain_int w hT) (a.coef θ T) (b.coef θ T)).1
  unfold line Row.tr
  rw [mul_div_assoc,←mul_sub,←integral_div,←integral_sub (h₁.div_const _) h₂]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [rest,Row.tr,critical]
  ring

theorem rest_le (a b : Row) (w : Weight) (θ T t : ℝ) :
    ‖rest a b w θ T t‖ ≤ gap T t * square a w θ T t + gap T t * square b w θ T t := by
  unfold rest
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (w.h_nonneg _)]
  have hp : ∀ z u : ℂ, |prod z u| ≤ ‖z‖^2+‖u‖^2 := fun z u =>
    (prod_le z u).trans (by nlinarith only [sq_nonneg (‖z‖-‖u‖),norm_nonneg z,norm_nonneg u])
  exact (mul_le_mul_of_nonneg_left (hp _ _)
    (mul_nonneg (w.h_nonneg _) (abs_nonneg _))).trans_eq (by unfold square gap; ring)

theorem rest_major (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : δ < 1/2) (hδθ : 2*θ+δ < 1) :
    ∃ R : ℝ → ℝ → ℝ, Small R ∧ ∀ᶠ T : ℝ in atTop,
      |(∫ t, rest a b w θ T t) / T| ≤
        3*δ * ((∫ t, square a w θ T t)/T + (∫ t, square b w θ T t)/T) +
        (∫ t, R T t)/T := by
  obtain ⟨R,hR,hr⟩ := square_gap a hRH w hθ hδ hδ' hδθ
  obtain ⟨S,hS,hs⟩ := square_gap b hRH w hθ hδ hδ' hδθ
  refine ⟨_,hR.add hS,?_⟩
  filter_upwards [hr,hs,hR.good,hS.good,eventually_gt_atTop (0:ℝ)] with T h₁ h₂ h₃ h₄ hT
  have ha := square_int a w θ hT
  have hb := square_int b w θ hT
  let M := fun t => 3*δ*(square a w θ T t + square b w θ T t)+(R T t + S T t)
  have hi : Integrable M := ((ha.add hb).const_mul _).add (h₃.1.add h₄.1)
  have hk : ∀ t, ‖rest a b w θ T t‖ ≤ M t := by
    intro t
    exact (rest_le a b w θ T t).trans ((add_le_add (h₁ t) (h₂ t)).trans_eq (by unfold M; ring))
  rw [abs_div,abs_of_pos hT,←Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hi
    (f := rest a b w θ T) (Eventually.of_forall hk)) hT.le).trans_eq ?_
  have hm := integral_add ((ha.add hb).const_mul (3*δ)) (h₃.1.add h₄.1)
  simp only [Pi.add_apply] at hm
  unfold M
  rw [hm,integral_const_mul,integral_add ha hb]
  ring


theorem rest_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => (∫ t, rest a b w θ T t) / T) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := w.kap1 * a.part a θ 0 + w.kap1 * b.part b θ 0
  let δ := min ((1-2*θ)/4) (ε/(6*(|K|+1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hd₁ : δ ≤ (1-2*θ)/4 := min_le_left _ _
  have hd₂ : δ ≤ ε/(6*(|K|+1)) := min_le_right _ _
  have hd₃ : 3*δ*K+0 < ε := by
    rw [le_div_iff₀ (by positivity)] at hd₂
    linarith only [hδ,hε,hd₂,mul_le_mul_of_nonneg_left (le_abs_self K) hδ.le]
  obtain ⟨R,hR,hr⟩ := rest_major a b hRH w hθ hδ (by linarith) (by linarith)
  have ht := (((square_mean a hRH w hθ hθ').add (square_mean b hRH w hθ hθ')).const_mul
    (3*δ)).add hR.lim
  filter_upwards [hr,ht.eventually (Iio_mem_nhds hd₃)] with T h₁ h₂
  rw [dist_zero_right,Real.norm_eq_abs]
  exact h₁.trans_lt h₂

theorem gamma_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => line w T Zeta23.EF.gammaBracket (a.tr θ T) (b.tr θ T) / T / Real.log T)
      atTop (𝓝 (w.kap1/(2*π)*a.part b θ 0)) := by
  have h := (plain_limit a b hRH w hθ hθ').add
    ((rest_limit a b hRH w hθ hθ').const_mul (1/(2*π)))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←mul_div_assoc,←rest_eq a b w θ hT]
  ring

theorem full_limit (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Tendsto (fun T : ℝ => zeros w T (a.value θ T) (b.value θ T) / T / Real.log T)
      atTop (𝓝 (w.kap1/(2*π)*a.gram b θ)) := by
  have h := ((((zero_error_limit a b hRH w hθ hθ').add (gamma_limit a b hRH w hθ hθ')).add
    (pole_limit a b w hθ hθ')).sub (main_limit a b hRH w hθ hθ' (le_refl 1))).sub
    (main_limit b a hRH w hθ hθ' (le_refl 1))
  simp only [pow_one,zero_add,add_zero,neg_one_mul,mul_neg,sub_neg_eq_add] at h
  unfold Row.gram
  rw [mul_add,mul_add]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
  unfold Row.tr
  rw [formula hRH w θ hT]
  ring

end Gram979
end

end

section


/- The exact ordered Gram limit in the public MomentLimit notation. -/
noncomputable section
open Filter Topology Complex BHB
open scoped Real

namespace Gram979

theorem Row.moment (a b : Row) (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (a.value θ T z * star (b.value θ T z)).re) (a.gram b θ) := by
  let v := fun T => zeros w T (a.value θ T) (b.value θ T)
  have hp : 0 < 2*π := Real.two_pi_pos
  have hl : Tendsto (fun T => v T / TMA.Dsc T) atTop (𝓝 (w.kap1 * a.gram b θ)) := by
    have h := (full_limit a b hRH w hθ hθ').const_mul (2*π)
    rw [show 2*π * (w.kap1 / (2*π) * a.gram b θ) = w.kap1 * a.gram b θ by field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have ht : 0 < T := by linarith
    have hlog := Real.log_pos hT
    change 2*π * (v T/T/Real.log T) = v T / TMA.Dsc T
    unfold TMA.Dsc
    field_simp
  obtain ⟨C,hC⟩ := zeros_close a b hRH w hθ
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hl ε hε, eventually_ge_atTop (3:ℝ)] with T h ht
  refine ⟨v T,(hC T ht).1.hasSum,?_⟩
  have hD : 0 < TMA.Dsc T := by
    have ht0 : 0 < T := by linarith
    have hlog := Real.log_pos (by linarith : 1 < T)
    unfold TMA.Dsc
    positivity
  rw [Real.dist_eq] at h
  have he : v T / TMA.Dsc T - w.kap1 * a.gram b θ =
      (v T - w.kap1 * a.gram b θ * TMA.Dsc T) / TMA.Dsc T := by field_simp
  rw [he, abs_div,abs_of_pos hD,div_lt_iff₀ hD] at h
  exact h.le

end Gram979
end

end

#print axioms Gram979.Poisson.avg_limit
#print axioms Gram979.main_limit
#print axioms Gram979.formula
#print axioms Gram979.pole_le
#print axioms Gram979.prod_error_le
#print axioms Gram979.zero_error_limit
#print axioms Gram979.plain_limit
#print axioms Gram979.low_square
#print axioms Gram979.high_square
#print axioms Gram979.square_gap
#print axioms Gram979.rest_major
#print axioms Gram979.rest_limit
#print axioms Gram979.gamma_limit
#print axioms Gram979.full_limit
#print axioms Gram979.Row.moment
