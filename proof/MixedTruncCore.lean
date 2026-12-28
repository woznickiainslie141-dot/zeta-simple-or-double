import MixedPowers
import Low90.First

/-
SPDX-License-Identifier: Apache-2.0
Finite differences for the second derivative of the smoothed approximation.
The elementary zeta estimate follows the argument for norm_deriv_zeta_le in
Kristian Muri Knausgård's STVA217, b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b.
-/

noncomputable section
namespace Mixed979
open Complex
open scoped BigOperators Real
set_option maxHeartbeats 600000

/-- A difference quotient controls the derivative provided a second derivative
    bound is available on the short segment. -/
theorem slope_bound {f : ℂ → ℂ} {z w : ℂ} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hw : ‖w-z‖ = r)
    (hd : ∀ y ∈ Metric.closedBall z r, DifferentiableAt ℂ f y)
    (hd' : ∀ y ∈ Metric.closedBall z r, DifferentiableAt ℂ (deriv f) y)
    (hb : ∀ y ∈ Metric.closedBall z r, ‖deriv (deriv f) y‖ ≤ C) :
    r * ‖deriv f z‖ ≤ ‖f w‖ + ‖f z‖ + C*r^2 := by
  have hz : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr
  have hw' : w ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hw]
  have hmv (y : ℂ) (hy : y ∈ Metric.closedBall z r) :
      ‖deriv f y - deriv f z‖ ≤ C*r := by
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (C := C) hd' hb hz hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact h.trans (mul_le_mul_of_nonneg_left hy hC)
  let g := fun y : ℂ => f y - y * deriv f z
  have hg (y : ℂ) (hy : y ∈ Metric.closedBall z r) :
      HasDerivAt g (deriv f y - deriv f z) y := by
    simpa [g] using! ((hd y hy).hasDerivAt.sub ((hasDerivAt_id' y).mul_const (deriv f z)))
  have hm := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := C*r) (fun y hy => (hg y hy).differentiableAt)
    (fun y hy => by rw [(hg y hy).deriv]; exact hmv y hy) hz hw'
  rw [hw] at hm
  calc
    _ = ‖(w-z) * deriv f z‖ := by rw [norm_mul, hw]
    _ = ‖(f w - f z) - (g w - g z)‖ := by unfold g; congr 1; ring
    _ ≤ ‖f w - f z‖ + ‖g w - g z‖ := norm_sub_le _ _
    _ ≤ ‖f w‖ + ‖f z‖ + C*r*r := add_le_add (norm_sub_le _ _) hm
    _ = _ := by ring

theorem away_one {z w : ℂ} (hz : z.re = 1/2) (hw : ‖w-z‖ ≤ 1/4) :
    1/4 ≤ w.re ∧ 1/4 ≤ ‖1-w‖ ∧ w ≠ 1 := by
  have hx := (Complex.abs_re_le_norm (w-z)).trans hw
  rw [Complex.sub_re,hz, abs_le] at hx
  have hw1 : 1/4 ≤ ‖1-w‖ := by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (1-w))
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  refine ⟨by linarith, hw1, ?_⟩
  intro hf
  rw [hf, sub_self, norm_zero] at hw1
  norm_num at hw1

theorem zeta_near_bound {z w : ℂ} (hz : z.re = 1/2) (hw : ‖w-z‖ ≤ 1/4) :
    ‖riemannZeta w‖ ≤ 8*(1+‖z‖) := by
  obtain ⟨h1,h2,h3⟩ := away_one hz hw
  have hp : 0 < w.re := by linarith
  have ha := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hp h3
  have hb : 1/‖1-w‖ ≤ 4 := by rw [div_le_iff₀ (by linarith only [h2])]; linarith
  have hc : ‖w‖/w.re ≤ 4*(1/4 + ‖z‖) := by
    rw [div_le_iff₀ hp]
    nlinarith only [h1, (norm_sub_norm_le w z).trans hw, norm_nonneg z]
  linarith only [ha,hb,hc,norm_nonneg z]

theorem analytic_zeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)

theorem zeta_deriv_near_bound {z w : ℂ} (hz : z.re = 1/2) (hw : ‖w-z‖ ≤ 1/8) :
    ‖deriv riemannZeta w‖ ≤ 64*(1+‖z‖) := by
  have hnear (y : ℂ) (hy : ‖y-w‖ ≤ 1/8) : ‖y-z‖ ≤ 1/4 :=
    by
      have h := dist_triangle y w z
      simp only [dist_eq_norm] at h
      linarith only [hw,hy,h]
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball w (1/8)) := by
    apply DifferentiableOn.diffContOnCl
    intro y hy
    have hy' : y ∈ Metric.closedBall w (1/8) := Metric.closure_ball_subset_closedBall hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy'
    exact (differentiableAt_riemannZeta (away_one hz (hnear y hy')).2.2).differentiableWithinAt
  have hb : ∀ y ∈ Metric.sphere w (1/8), ‖riemannZeta y‖ ≤ 8*(1+‖z‖) := by
    intro y hy
    rw [mem_sphere_iff_norm] at hy
    exact zeta_near_bound hz (hnear y hy.le)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/8) hd hb
  linarith


/-- Uniform second derivative control for a holomorphic error, using its values
    on a disk that stays inside the critical strip. -/
theorem short_slope {f : ℂ → ℂ} {z w : ℂ} {r C : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/16) (hC : 0 ≤ C) (hw : ‖w-z‖ = r)
    (hd : ∀ y : ℂ, ‖y-z‖ ≤ 1/8 → AnalyticAt ℂ f y)
    (hb : ∀ y : ℂ, ‖y-z‖ ≤ 1/8 → ‖f y‖ ≤ C) :
    r * ‖deriv f z‖ ≤ ‖f w‖ + ‖f z‖ + 512*C*r^2 := by
  have hmem (y : ℂ) (hy : y ∈ Metric.closedBall z r) : ‖y-z‖ ≤ r := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  have hdy (y : ℂ) (hy : y ∈ Metric.closedBall z r) := hd y (by linarith only [hmem y hy,hr'])
  apply slope_bound hr (by positivity) hw (fun y hy => (hdy y hy).differentiableAt)
    (fun y hy => (hdy y hy).deriv.differentiableAt)
  intro y hy
  have hnear (u : ℂ) (hu : ‖u-y‖ ≤ 1/16) : ‖u-z‖ ≤ 1/8 := by
    have h := dist_triangle u y z
    simp only [dist_eq_norm] at h
    linarith only [h,hu,hmem y hy,hr']
  have hdc : DiffContOnCl ℂ f (Metric.ball y (1/16)) := by
    apply DifferentiableOn.diffContOnCl
    intro u hu
    have hu' : u ∈ Metric.closedBall y (1/16) := Metric.closure_ball_subset_closedBall hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu'
    exact (hd u (hnear u hu')).differentiableAt.differentiableWithinAt
  have hbc : ∀ u ∈ Metric.sphere y (1/16), ‖f u‖ ≤ C := by
    intro u hu
    rw [mem_sphere_iff_norm] at hu
    exact hb u (hnear u hu.le)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : (0:ℝ) < 1/16) hdc hbc
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The Dirichlet polynomial with coefficients c, and one additional log weight. -/
def dp (S : Finset ℕ) (c : ℕ → ℝ) (z : ℂ) := ∑ m ∈ S, (c m : ℂ) * (m:ℂ)^(-z)
def dlog (S : Finset ℕ) (c : ℕ → ℝ) (z : ℂ) :=
  ∑ m ∈ S, (c m : ℂ) * (Real.log m : ℂ) * (m:ℂ)^(-z)

theorem dp_deriv (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (z : ℂ) :
    HasDerivAt (dp S c) (-dlog S c z) z := by
  unfold dp dlog
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := S) (A := fun m (s : ℂ) => (c m:ℂ) * (m:ℂ)^(-s))
    (A' := fun m => -((c m:ℂ) * (Real.log m:ℂ) * (m:ℂ)^(-z))) (x := z) ?_
  intro m hm
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
  simp only [Complex.cpow_def_of_ne_zero hm0, ← Complex.natCast_log]
  have H := (((hasDerivAt_id' z).neg.const_mul (Real.log m:ℂ)).cexp).const_mul (c m:ℂ)
  exact H.congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem dp_bound (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖dp S c z‖ ≤ ∑ m ∈ S, |c m| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hS m hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hm0, Complex.neg_re]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hm'
    (neg_nonpos.mpr hz))

/-- A direct bridge from first-derivative approximations on the line to
    second-derivative approximations there, with no bound on a shifted zeta moment. -/
theorem second_truncation (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hDP : ∀ y : ℂ, 3/8 ≤ y.re → ‖dp S c y‖ ≤ A)
    {z w : ℂ} (hz : z.re = 1/2) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/16)
    (hw : ‖w-z‖ = r) :
    r * ‖deriv (deriv riemannZeta) z - dlog S c z‖ ≤
      ‖deriv riemannZeta w + dp S c w‖ + ‖deriv riemannZeta z + dp S c z‖ +
      512*(64*(1+‖z‖) + A)*r^2 := by
  let f := fun y => deriv riemannZeta y + dp S c y
  have hm (y : ℂ) := dp_deriv S hS c y
  have hp (y : ℂ) : AnalyticAt ℂ (dp S c) y :=
    (show Differentiable ℂ (dp S c) from fun u => (hm u).differentiableAt).analyticAt y
  have hd (y : ℂ) (hy : ‖y-z‖ ≤ 1/8) : AnalyticAt ℂ f y :=
    (analytic_zeta (away_one hz (show ‖y-z‖ ≤ 1/4 by linarith only [hy])).2.2).deriv.add (hp y)
  have hb (y : ℂ) (hy : ‖y-z‖ ≤ 1/8) : ‖f y‖ ≤ 64*(1+‖z‖) + A := by
    have hy' := (Complex.abs_re_le_norm (y-z)).trans hy
    rw [Complex.sub_re, hz, abs_le] at hy'
    exact (norm_add_le _ _).trans (add_le_add (zeta_deriv_near_bound hz hy)
      (hDP y (by linarith only [hy'])))
  have hn := (away_one hz (w := z) (by rw [sub_self,norm_zero]; norm_num)).2.2
  have hf : deriv f z = deriv (deriv riemannZeta) z - dlog S c z := by
    simpa [f, sub_eq_add_neg] using!
      ((analytic_zeta hn).deriv.differentiableAt.hasDerivAt.add (hm z)).deriv
  rw [← hf]
  exact short_slope hr hr' (by positivity) hw hd hb

end Mixed979
end

/-
SPDX-License-Identifier: Apache-2.0
A weighted estimate transferring truncation errors from first to second derivatives.
-/

noncomputable section
namespace Mixed979
open Complex
open scoped BigOperators Real
set_option maxHeartbeats 500000

def critical (t : ℝ) : ℂ := (1:ℂ)/2 + (t:ℂ)*I

theorem critical_re (t : ℝ) : (critical t).re = 1/2 := by
  simp [critical,div_eq_mul_inv]

theorem norm_critical_le (t : ℝ) : ‖critical t‖ ≤ 1 + |t| := by
  unfold critical
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · norm_num
  · simp

theorem norm_critical_sub (u t : ℝ) : ‖critical u - critical t‖ = |u-t| := by
  rw [critical, critical, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub]
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_second_le (t : ℝ) :
    ‖deriv (deriv riemannZeta) (critical t)‖ ≤ 512*(1+|t|) := by
  let z := critical t
  have hz : z.re = 1/2 := critical_re t
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball z (1/4)) := by
    apply DifferentiableOn.diffContOnCl
    intro y hy
    have hy' : y ∈ Metric.closedBall z (1/4) := Metric.closure_ball_subset_closedBall hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy'
    exact (differentiableAt_riemannZeta (away_one hz hy').2.2).differentiableWithinAt
  have hb : ∀ y ∈ Metric.sphere z (1/4), ‖riemannZeta y‖ ≤ 8*(1+‖z‖) := by
    intro y hy
    rw [mem_sphere_iff_norm] at hy
    exact zeta_near_bound hz hy.le
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : (0:ℝ) < 1/4) hd hb
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  norm_num [Nat.factorial] at h
  change ‖deriv (deriv riemannZeta) z‖ ≤ _
  have h' : ‖z‖ ≤ 1 + |t| := norm_critical_le t
  linarith only [h,h',abs_nonneg t]

theorem inner_step {t M r : ℝ} (hM : 1 ≤ M) (ht : |t| ≤ M) (hr : 0 ≤ r)
    (hr' : r ≤ 1) :
    ∃ y : ℝ, |y-t| = r ∧ |y| ≤ M ∧ 1+|t| ≤ 2*(1+|y|) := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  by_cases h : 0 ≤ t
  · refine ⟨t-r, ?_, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hr]
    · rw [abs_of_nonneg h]
      linarith [le_abs_self (t-r), abs_nonneg (t-r)]
  · refine ⟨t+r, ?_, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    · rw [add_sub_cancel_left, abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge h)]
      linarith [neg_le_abs (t+r), abs_nonneg (t+r)]

private theorem slope_weight_bound {E P A D Z u v r : ℝ}
    (hu : 1 ≤ u) (hv : 0 < v) (huv : u ≤ 2*v)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hZ : Z ≤ u)
    (he : r = 1 / (16*u^6))
    (hd : r*D ≤ (E+P/v^11) + (E+P/u^11) + 512*(64*(1+Z)+A)*r^2) :
    D ≤ 32*E*u^6 + (65536*P + 4096 + 32*A)/u^5 := by
  have hu' : 0 < u := by linarith only [hu]
  have hr : 0 < r := by rw [he]; positivity
  have hp : P/v^11 ≤ 2048*P/u^11 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.le huv 11) hP
    linarith only [hp']
  have ha : 64*(1+Z)+A ≤ (128+A)*u := by
    nlinarith only [hZ,hu,mul_le_mul_of_nonneg_left hu hA]
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ 2*E + 4096*P/u^11 + 512*((128+A)*u)*r^2 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
        (by norm_num : (0:ℝ) ≤ 512)) (sq_nonneg r)
      have h2 : 0 ≤ P/u^11 := by positivity
      rw [mul_div_assoc 2048] at hp
      rw [mul_div_assoc 4096]
      linarith only [hd,h1,h2,hp]
    _ = r * (32*E*u^6 + (65536*P+4096+32*A)/u^5) := by
      rw [he]
      field_simp
      ring

/-- An on-line first derivative error with polynomially decaying pole contribution
    gives an on-line second derivative error, uniform through both endpoints. -/
theorem taylor_bound (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hDP : ∀ y : ℂ, 3/8 ≤ y.re → ‖dp S c y‖ ≤ A)
    {E P M : ℝ} (hP : 0 ≤ P) (hM : 1 ≤ M)
    (hb : ∀ y : ℝ, |y| ≤ M →
       ‖deriv riemannZeta (critical y) + dp S c (critical y)‖ ≤ E + P/(1+|y|)^11)
    {t : ℝ} (ht : |t| ≤ M) :
    ‖deriv (deriv riemannZeta) (critical t) - dlog S c (critical t)‖ ≤
      32*E*(1+|t|)^6 + (65536*P + 4096 + 32*A)/(1+|t|)^5 := by
  let u := 1 + |t|
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have hu' : 0 < u := by linarith only [hu]
  let r := 1/(16*u^6)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [one_le_pow₀ hu (n:=6)]
  obtain ⟨y,hy,hyM,huv⟩ := inner_step hM ht hr (by linarith only [hr'])
  have hdist : ‖critical y - critical t‖ = r := by rw [norm_critical_sub,hy]
  exact slope_weight_bound hu (by positivity) huv hP hA (norm_critical_le t)
    (r:=r) rfl ((second_truncation S hS c hA hDP (critical_re t) hr hr' hdist).trans
      (add_le_add (add_le_add (hb y hyM) (hb t ht)) le_rfl))

end Mixed979
end

/-
SPDX-License-Identifier: Apache-2.0
A quantitative truncation criterion with elementary coefficient hypotheses.
-/

noncomputable section
namespace Mixed979
open Complex
open scoped BigOperators Real
set_option maxHeartbeats 500000

theorem dp_short_bound (S : Finset ℕ) (c : ℕ → ℝ) {T X : ℝ}
    (hT : 1 ≤ T) (he : X = T^(3/2:ℝ))
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ 2*X) (hc : ∀ m ∈ S, 0 ≤ c m)
    (hb : ∑ m ∈ S, c m / Real.sqrt m ≤ 4*Real.sqrt X*Real.log (2*X))
    (z : ℂ) (hz : 3/8 ≤ z.re) :
    ‖dp S c z‖ ≤ 192*T := by
  have hX : 0 ≤ X := by rw [he]; positivity
  apply le_trans _ (dp_power_bound hT he)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (hS m hm).1
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc m hm),
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0, Complex.neg_re]
  apply le_trans (mul_le_mul_of_nonneg_left
    (rpow_neg_three_eighths hm' (hS m hm).2 hz) (hc m hm))
  exact le_of_eq (by ring)

theorem dlog_bound (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ)
    {A : ℝ} (hDP : ∀ y : ℂ, 3/8 ≤ y.re → ‖dp S c y‖ ≤ A) (t : ℝ) :
    ‖dlog S c (critical t)‖ ≤ 8*A := by
  let z := critical t
  have hd : DiffContOnCl ℂ (dp S c) (Metric.ball z (1/8)) :=
    DifferentiableOn.diffContOnCl (fun y _ => (dp_deriv S hS c y).differentiableAt.differentiableWithinAt)
  have hb : ∀ y ∈ Metric.sphere z (1/8), ‖dp S c y‖ ≤ A := by
    intro y hy
    rw [mem_sphere_iff_norm] at hy
    have hx := (Complex.abs_re_le_norm (y-z)).trans hy.le
    rw [Complex.sub_re, show z.re = 1/2 from critical_re _, abs_le] at hx
    exact hDP y (by linarith only [hx])
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/8) hd hb
  rw [(dp_deriv S hS c z).deriv, norm_neg] at h
  change ‖dlog S c z‖ ≤ _
  linarith only [h]

theorem second_error_low (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ)
    {T E P : ℝ} (hT : 1 ≤ T) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hDP : ∀ y : ℂ, 3/8 ≤ y.re → ‖dp S c y‖ ≤ 192*T)
    (hb : ∀ y : ℝ, |y| ≤ T^(5/4:ℝ) →
       ‖deriv riemannZeta (critical y) + dp S c (critical y)‖ ≤ E/T^24 + P*T/(1+|y|)^11)
    {t : ℝ} (ht : |t| ≤ T^(5/4:ℝ)) :
    ‖deriv (deriv riemannZeta) (critical t) - dlog S c (critical t)‖ ≤
      2048*E/T^8 + ((65536*P + 10240)*T)/(1+|t|)^5 := by
  have hT0 : 0 < T := by linarith only [hT]
  have hM : 1 ≤ T^(5/4:ℝ) := Real.one_le_rpow hT (by norm_num)
  exact (taylor_bound S hS c (by positivity) hDP (mul_nonneg hP hT0.le) hM hb ht).trans
    (convert_weight_bound hT hE ht)

theorem second_error_high (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ)
    {T : ℝ} (hT : 1 ≤ T)
    (hDP : ∀ y : ℂ, 3/8 ≤ y.re → ‖dp S c y‖ ≤ 192*T)
    {t : ℝ} (ht : T^(5/4:ℝ) ≤ |t|) :
    ‖deriv (deriv riemannZeta) (critical t) - dlog S c (critical t)‖ ≤ 2048*(1+|t|) := by
  have h : T ≤ |t| := by
    calc
      _ = T ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1:ℝ) ≤ 5/4)).trans ht
  apply le_trans (norm_sub_le _ _)
  linarith only [dlog_bound S hS c hDP t,norm_second_le t,h]

end Mixed979
end

/-
SPDX-License-Identifier: Apache-2.0
Second derivative smoothed approximation from first derivative estimates in
Kristian Muri Knausgård's STVA217 (Apache-2.0), commit b1a98d6.
-/

noncomputable section
namespace Mixed979
open Complex BHB BHB.Red
open scoped BigOperators Real
set_option maxHeartbeats 500000

def D2tr (X : ℝ) : ℂ → ℂ := dlog (Mrange X) (dco X)

theorem pos_Mrange (X : ℝ) (m : ℕ) (hm : m ∈ Mrange X) : 0 < m :=
  (Finset.mem_Icc.mp hm).1

theorem dp_Xtr {T : ℝ} (hT : 1 ≤ T) (s : ℂ) (hs : 3/8 ≤ s.re) :
    ‖dp (Mrange (Xtr T)) (dco (Xtr T)) s‖ ≤ 192*T :=
  dp_short_bound _ _ hT rfl
    (fun m hm => ⟨pos_Mrange _ m hm, mem_Mrange_le (Xtr_pos (by linarith only [hT])).le hm⟩)
    (fun m _ => dco_nonneg _ m) (sum_dco_div_sqrt_le (one_le_Xtr hT)) s hs

theorem norm_D2tr {T : ℝ} (hT : 1 ≤ T) (t : ℝ) :
    ‖D2tr (Xtr T) (critical t)‖ ≤ 1536*T := by
  apply le_trans (dlog_bound _ (pos_Mrange _) _ (dp_Xtr hT) t)
  exact le_of_eq (by ring)

theorem norm_sub_D2tr_high {T : ℝ} (hT : 1 ≤ T) {t : ℝ} (ht : T^(5/4:ℝ) ≤ |t|) :
    ‖deriv (deriv riemannZeta) (critical t) - D2tr (Xtr T) (critical t)‖ ≤ 2048*(1+|t|) :=
  second_error_high _ (pos_Mrange _) _ hT (dp_Xtr hT) ht

theorem norm_sub_D2tr_low :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ, |t| ≤ T^(5/4:ℝ) →
      ‖deriv (deriv riemannZeta) (critical t) - D2tr (Xtr T) (critical t)‖ ≤
        C/T^8 + C*T/(1+|t|)^5 := by
  obtain ⟨E,hE⟩ := Etr_small 24
  obtain ⟨P,hP⟩ := norm_ptr_le 11
  let C := 2048*|E| + (65536*(6*|P|) + 10240)
  refine ⟨C, by unfold C; positivity, fun T hT t ht => ?_⟩
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 : 0 < T := by linarith only [hT]
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hb (y : ℝ) (hy : |y| ≤ T^(5/4:ℝ)) :
      ‖deriv riemannZeta (critical y) + dp (Mrange (Xtr T)) (dco (Xtr T)) (critical y)‖ ≤
        |E|/T^24 + 6*|P| *T/(1+|y|)^11 := by
    have h : deriv riemannZeta (critical y) + dp (Mrange (Xtr T)) (dco (Xtr T)) (critical y) =
        Etr (Xtr T) (critical y) + ptr (Xtr T) (critical y) := by
      unfold Etr Dtr dp
      ring
    rw [h]
    apply le_trans (norm_add_le _ _)
    refine add_le_add ((hE T hT y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self E) (by positivity))) ?_
    apply le_trans (hP _ hX y)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlog : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (one_le_Xtr hT1)
    calc
      _ ≤ |P| * Real.sqrt (Xtr T) * Real.log (Xtr T) := by gcongr; exact le_abs_self _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (S2DAux.sqrt_Xtr_mul_log_le hT1) (abs_nonneg P)
        linarith only [h]
  have ha : 2048*|E| ≤ C := le_add_of_nonneg_right (by positivity)
  have hc : 65536*(6*|P|) + 10240 ≤ C := le_add_of_nonneg_left (by positivity)
  refine (second_error_low _ (pos_Mrange _) _ hT1 (abs_nonneg E)
    (show 0 ≤ 6*|P| by positivity) (dp_Xtr hT1) hb ht).trans ?_
  exact add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hT0.le) (by positivity))

end Mixed979
end
