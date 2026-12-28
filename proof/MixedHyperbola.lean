/-
SPDX-License-Identifier: Apache-2.0
The cubic principal term. Adapted from the quadratic hyperbola argument of
Kristian Muri Knausgård, STVA217, b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b,
section Src_ReflectedPrincipal. The estimates here are for Λ log² and κ₃.
-/
import MixedArithmetic
import Low90.Second

noncomputable section
open Real MeasureTheory ReflectedPrincipal
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Mixed979.Hyperbola
set_option maxHeartbeats 700000
private theorem mem_below {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ below x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  simp only [below,Finset.mem_Ioc,Nat.le_floor_iff hx]
private theorem count_below {x : ℝ} (hx : 0 ≤ x) : ((below x).card:ℝ) ≤ x := by
  simpa [below] using Nat.floor_le hx
private theorem prefix_Icc (f : ℕ → ℝ) (h₀ : f 0 = 0) (x : ℝ) :
    ∑ i ∈ Finset.Icc 0 ⌊x⌋₊, f i = partialSum f x := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,h₀,zero_add]
  rfl
def q (z : ℝ) := z^2-2*z+2
def main (x : ℝ) := x*q (Real.log x)
def wm (n : ℕ) := Real.log n * weightedMangoldt n
def lg2 (n : ℕ) := Real.log n * Real.log n

theorem square_transfer {f : ℕ → ℝ} (h0 : f 0 = 0) {K : ℝ} (hK : 0 < K)
    (hψ : ∀ t : ℝ, 1 ≤ t → |partialSum f t-(t*Real.log t-t)| ≤ K*t^(127/128:ℝ)) :
    ∀ x : ℝ, 1 ≤ x →
      |partialSum (fun n => Real.log n*f n) x-main x| ≤ (2+512*K)*x^(255/256:ℝ) := by
  intro x hx
  let S := partialSum f
  let D := K*x^(127/128:ℝ)
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hD : ∀ u ∈ Set.Icc 1 x, |S u-(u*Real.log u-u)| ≤ D := by
    intro u hu
    exact (hψ u hu.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by linarith [hu.1]) hu.2 (by norm_num)) hK.le)
  have hi : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
    continuousOn_inv₀.mono fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
  have hs := partial_summation _ h0 hx
    (fun u hu => Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne') hi
  change partialSum (fun n => Real.log n*f n) x = Real.log x*S x - ∫ u in (1:ℝ)..x, u⁻¹*S u at hs
  have hsi : IntervalIntegrable (fun u : ℝ => u⁻¹*S u) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have h := integrableOn_mul_sum_Icc f (m:=0) zero_le_one hi.integrableOn_Icc
    simpa only [prefix_Icc _ h0,S] using h
  have hLi : IntervalIntegrable (fun u : ℝ => Real.log u - 1) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (((Real.continuousOn_log.mono (fun _ hu =>
        (lt_of_lt_of_le zero_lt_one hu.1).ne')).sub continuousOn_const).integrableOn_Icc)
  have hLint : (∫ u in (1:ℝ)..x, Real.log u-1) = x*Real.log x-2*x+2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun u => u*Real.log u - 2*u) (f':=fun u => Real.log u-1) (a:=1) (b:=x)
      (fun u hu => by
        rw [Set.uIcc_of_le hx] at hu
        have hn := (lt_of_lt_of_le zero_lt_one hu.1).ne'
        exact (((hasDerivAt_id' u).mul (Real.hasDerivAt_log hn)).sub
          ((hasDerivAt_id' u).const_mul 2)).congr_deriv (by field_simp; ring)) hLi
    rw [h,Real.log_one]
    ring
  have he : (∫ u in (1:ℝ)..x, u⁻¹*(S u-(u*Real.log u-u))) =
      (∫ u in (1:ℝ)..x, u⁻¹*S u)-(x*Real.log x-2*x+2) := by
    rw [← hLint, ← intervalIntegral.integral_sub hsi hLi]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    dsimp only
    field_simp [(lt_of_lt_of_le zero_lt_one hu.1).ne']
  have hI : |∫ u in (1:ℝ)..x, u⁻¹*(S u-(u*Real.log u-u))| ≤ D*Real.log x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le («μ»:=volume)
      (f:=fun u : ℝ => u⁻¹*(S u-(u*Real.log u-u))) (g:=fun u : ℝ => D*u⁻¹) hx
      (Filter.Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one hu.1)),mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD u ⟨hu.1.le,hu.2⟩) (by positivity [lt_trans zero_lt_one hu.1]))
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx |>.mpr (continuousOn_const.mul hi).integrableOn_Icc)
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one hxpos,
      div_one] using h
  have h₁ : |Real.log x*(S x-(x*Real.log x-x))| ≤ Real.log x*D := by
    rw [abs_mul,abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left (hD x ⟨hx,le_rfl⟩) hlog
  let J := ∫ u in (1:ℝ)..x, u⁻¹*(S u-(u*Real.log u-u))
  have hid : partialSum (fun n => Real.log n*f n) x - main x =
      Real.log x*(S x-(x*Real.log x-x))-J-2 := by
    dsimp [J,main,q]; rw [hs,he]; ring
  rw [hid]
  apply ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add h₁ hI))
    (show |(2:ℝ)| ≤ 2 by norm_num))).trans
  have hε := Real.log_le_rpow_div hxpos.le (show (0:ℝ)<1/256 by norm_num)
  have hp : x^(127/128:ℝ)*x^(1/256:ℝ)=x^(255/256:ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hlarge : 1 ≤ x^(255/256:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hε (show 0 ≤ K*x^(127/128:ℝ) by positivity)
  have ht := congrArg (fun y => K*y) hp
  dsimp [D]
  linarith only [hb,ht,hlarge]
private theorem measurable_partialSum (f : ℕ → ℝ) : Measurable (partialSum f) :=
  (measurable_of_countable (f:=fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N, f n)).comp Nat.measurable_floor
theorem harmonic_square {f : ℕ → ℝ} (hf : f 0 = 0) {K δ : ℝ}
    (hδ : 0 < δ)
    (hS : ∀ u : ℝ, 1 ≤ u → |partialSum f u-main u| ≤ K*u^(1-δ)) :
    ∃ c : ℝ, ∀ x : ℝ, 1 ≤ x → |partialSum (fun n => f n/n) x -
      ((Real.log x)^3/3+c)| ≤ (K+K/δ)*x^(-δ) := by
  let E := fun u : ℝ => partialSum f u-main u
  let R := fun u : ℝ => E u/u^2
  have hR : Measurable R := by
    dsimp [R,E,main,q]
    have hf' := measurable_partialSum f
    fun_prop
  have hbound (u : ℝ) (hu : 1 ≤ u) : |R u| ≤ K*u^(-δ-1) := by
    have hu₀ : 0 < u := by linarith
    have he : u^(1-δ) / u^2 = u^(-δ-1) := by
      rw [← Real.rpow_natCast u 2,← Real.rpow_sub hu₀]; congr 1; push_cast; ring
    dsimp [R]
    rw [abs_div,abs_of_pos (pow_pos hu₀ _),← he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hS u hu) (sq_nonneg u)
  have hneg : -δ-1 < -1 := by linarith
  have hi : IntegrableOn R (Set.Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hneg zero_lt_one).const_mul K)
      hR.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with u hu
    exact (Real.norm_eq_abs _).le.trans (hbound u hu.le)
  refine ⟨2+∫ u in Set.Ioi 1, R u,?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have ht : |∫ u in Set.Ioi x, R u| ≤ K/δ*x^(-δ) := by
    have h := MeasureTheory.norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt hneg hx₀).const_mul K)
      (f:=R) (by
        filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=x))] with u hu
        exact (Real.norm_eq_abs _).le.trans (hbound u (hx.trans hu.le)))
    rw [Real.norm_eq_abs,integral_const_mul,integral_Ioi_rpow_of_lt hneg hx₀,
      show -δ-1+1= -δ by ring] at h
    convert h using 1; ring
  have hE : |E x/x| ≤ K*x^(-δ) := by
    rw [abs_div,abs_of_pos hx₀]
    calc
      |E x|/x ≤ (K*x^(1-δ))/x := div_le_div_of_nonneg_right (hS x hx) hx₀.le
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub_one hx₀.ne']; congr 2; ring
  let P := fun u : ℝ => (Real.log u)^3/3-(Real.log u)^2+2*Real.log u
  let Q := fun u : ℝ => q (Real.log u)/u
  have hcont : ContinuousOn Q (Set.Icc 1 x) := by
    have hn : ∀ u ∈ Set.Icc 1 x, u ≠ 0 := fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
    have hL := Real.continuousOn_log.mono hn
    exact (((hL.pow 2).sub (continuousOn_const.mul hL)).add continuousOn_const).div continuousOn_id hn
  have hQint : IntervalIntegrable Q volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont.integrableOn_Icc
  have hQ : (∫ u in (1:ℝ)..x, Q u) = P x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (f':=Q) (a:=1) (b:=x)
      (fun u hu => by
        rw [Set.uIcc_of_le hx] at hu
        have hL := Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne'
        exact ((((hL.pow 3).div_const 3).sub (hL.pow 2)).add (hL.const_mul 2)).congr_deriv
          (by dsimp [Q,q]; ring)) hQint
    simpa [P] using h
  have hRint : IntervalIntegrable R volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hparts := partial_summation f hf hx (w:=fun u => u⁻¹) (w':=fun u => -(u^2)⁻¹)
    (fun u hu => by
      have hn := (lt_of_lt_of_le zero_lt_one hu.1).ne'
      exact hasDerivAt_inv hn)
    ((continuousOn_inv₀.comp (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hu.1).ne').neg)
  have hparts' : partialSum (fun n => f n/n) x = partialSum f x/x +
      (∫ u in (1:ℝ)..x, Q u)+(∫ u in (1:ℝ)..x, R u) := by
    simp_rw [div_eq_inv_mul] at ⊢
    rw [hparts]
    have he : (∫ u in (1:ℝ)..x, -(u^2)⁻¹*partialSum f u) =
        -(∫ u in (1:ℝ)..x, (Q u+R u)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      dsimp [R,E,Q,main]
      field_simp [(lt_of_lt_of_le zero_lt_one hu.1).ne']; ring
    rw [he,intervalIntegral.integral_add hQint hRint]; ring
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hx
  have hmain : partialSum f x/x = q (Real.log x)+E x/x := by
    dsimp [E,main]; field_simp [hx₀.ne']; ring
  rw [hparts',hmain,hQ,← htail]
  dsimp only [P,q]
  convert (abs_sub (E x/x) (∫ u in Set.Ioi x, R u)).trans (add_le_add hE ht) using 1 <;>
    congr 1 <;> ring
private def ones : ArithmeticFunction ℝ := ArithmeticFunction.zeta
private theorem ones_pos {n : ℕ} (hn : 0 < n) : ones n = 1 := by
  simp [ones,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn.ne']
private theorem ones_sum (x : ℝ) : partialSum ones x = ⌊x⌋₊ := by
  calc
    _ = ∑ _n ∈ below x, (1:ℝ) := Finset.sum_congr rfl fun n hn => ones_pos (Finset.mem_Ioc.mp hn).1
    _ = _ := by simp [below]
private theorem floor_error {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊:ℝ)-x| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]
def harmonicLog2 (x : ℝ) := partialSum (fun n => lg2 n/n) x
def harmonicWM (x : ℝ) := partialSum (fun n => wm n/n) x
theorem wm_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |partialSum wm x-main x| ≤ C*x^(255/256:ℝ) := by
  obtain ⟨K,hK,hA⟩ := weighted_mangoldt_of_RH hRH
  exact ⟨2+512*K,by positivity,
    square_transfer (f:=weightedMangoldt) (by simp [weightedMangoldt]) hK hA⟩
theorem lg2_estimate :
    ∀ x : ℝ, 1 ≤ x → |partialSum lg2 x-main x| ≤ (2+512*3)*x^(255/256:ℝ) := by
  apply square_transfer (f:=fun n => Real.log n) (by simp) (by norm_num)
  intro x hx
  have hx₀ : 0 ≤ x := by linarith
  have hL := Real.log_le_rpow_div hx₀ (show (0:ℝ)<1/2 by norm_num)
  have hp := Real.rpow_le_rpow_of_exponent_le hx (show (1/2:ℝ) ≤ 127/128 by norm_num)
  have hlarge := Real.one_le_rpow hx (show (0:ℝ) ≤ 127/128 by norm_num)
  exact (log_sum hx).trans (by linarith only [hL,hp,hlarge])

theorem harmonic_data (hRH : RiemannHypothesis) :
    ∃ c₀ c₁ c₂ c₃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicSum x-(Real.log x+c₀)| ≤ K*x^(-(1/256):ℝ) ∧
      |harmonicLog x-((Real.log x)^2/2+c₁)| ≤ K*x^(-(1/256):ℝ) ∧
      |harmonicLog2 x-((Real.log x)^3/3+c₂)| ≤ K*x^(-(1/256):ℝ) ∧
      |harmonicWM x-((Real.log x)^3/3+c₃)| ≤ K*x^(-(1/256):ℝ) := by
  obtain ⟨c₀,c₁,_,K₀,hK₀,h₀⟩ := harmonic_estimates hRH
  obtain ⟨C,hC,hA⟩ := wm_of_RH hRH
  obtain ⟨c₂,h₂⟩ := harmonic_square (f:=lg2) (by simp [lg2]) (K:=2+512*3)
    (δ:=1/256) (by norm_num) (by rw [show (1-1/256:ℝ)=255/256 by norm_num]; exact lg2_estimate)
  obtain ⟨c₃,h₃⟩ := harmonic_square (f:=wm) (by simp [wm]) (K:=C)
    (δ:=1/256) (by norm_num) (by rw [show (1-1/256:ℝ)=255/256 by norm_num]; exact hA)
  let K := K₀ + 257*(2+512*3+C)
  refine ⟨c₀,c₁,c₂,c₃,K,by unfold K; positivity,fun x hx => ?_⟩
  have hx₀ := zero_lt_one.trans_le hx
  have hp := Real.rpow_le_rpow_of_exponent_le hx
    (show (-(1/128):ℝ) ≤ -(1/256) by norm_num)
  have hK : K₀ ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' := mul_le_mul hK hp (Real.rpow_nonneg hx₀.le _) (hK₀.le.trans hK)
  refine ⟨((h₀ x hx).1).trans hK', ((h₀ x hx).2.1).trans hK', ?_, ?_⟩
  · exact (h₂ x hx).trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith only [hK₀,hC]) (by positivity))
  · exact (h₃ x hx).trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith only [hK₀,hC]) (by positivity))
private def mangoldtCoeff : ArithmeticFunction ℝ := ⟨wm,by simp [wm]⟩
private theorem mangoldt_nonneg (n : ℕ) : 0 ≤ wm n :=
  mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
theorem kap3_split {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    partialSum (kap 2) x = (∑ j ∈ below s, partialSum wm (x/j)) +
      ∑ d ∈ below (x/s), wm d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) := by
  have h := hyperbola ones mangoldtCoeff hs hsx
  have hconv (n : ℕ) : (ones*mangoldtCoeff) n = kap 2 n := by
    rw [ones,ArithmeticFunction.coe_zeta_mul_apply]
    simp only [kap,sq,mangoldtCoeff,ArithmeticFunction.coe_mk,wm,weightedMangoldt,mul_assoc,mul_comm]
  simp only [hconv,ones_sum] at h
  simp only [mangoldtCoeff,ArithmeticFunction.coe_mk] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ones_pos (Finset.mem_Ioc.mp hj).1,one_mul]
private theorem head_estimate {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum wm t-main t| ≤ K*t^(255/256:ℝ))
    {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ j ∈ below s, partialSum wm (x/j)) -
      x*(q (Real.log x)*harmonicSum s-2*(Real.log x-1)*harmonicLog s+harmonicLog2 s)| ≤ s*(K*x^(255/256:ℝ)) := by
  have hx₀ : 0 < x := by linarith
  have he : x*(q (Real.log x)*harmonicSum s-2*(Real.log x-1)*harmonicLog s+harmonicLog2 s) =
      ∑ j ∈ below s, main (x/j) := by
    unfold harmonicSum harmonicLog harmonicLog2 partialSum lg2 main q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hj).1
    rw [Real.log_div hx₀.ne' hj₀.ne']; ring
  rw [he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ below s, K*x^(255/256:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj₀,hjs⟩ := (mem_below (by linarith only [hs] : 0 ≤ s)).mp hj
      have hjpos : 0 < (j:ℝ) := by exact_mod_cast hj₀
      apply (hA _ ((one_le_div hjpos).mpr (hjs.trans hsx))).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hx₀.le hjpos.le)
        (div_le_self hx₀.le (by exact_mod_cast hj₀)) (by norm_num)) hK
    _ = ((below s).card:ℝ)*(K*x^(255/256:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (by linarith only [hs])) (by positivity)
private theorem floor_estimate {s x : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ d ∈ below (x/s), wm d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)) -
      (x*harmonicWM (x/s)-s*partialSum wm (x/s))| ≤
      2*partialSum wm (x/s) := by
  unfold harmonicWM partialSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro d hd
  have hf := floor_error (x:=x/d) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hs' := floor_error (x:=s) (by linarith only [hs])
  have he := (abs_sub ((⌊x/d⌋₊:ℝ)-x/d) ((⌊s⌋₊:ℝ)-s)).trans (add_le_add hf hs')
  have hi : wm d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) -
      (x*(wm d/d)-s*wm d) =
      wm d*(((⌊x/d⌋₊:ℝ)-x/d)-((⌊s⌋₊:ℝ)-s)) := by ring
  rw [hi,abs_mul,abs_of_nonneg (mangoldt_nonneg _),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (mangoldt_nonneg _)
def hyperbolaMain (x s z : ℝ) := x*(q (Real.log x)*harmonicSum s-2*(Real.log x-1)*harmonicLog s+harmonicLog2 s+
  harmonicWM z-q (Real.log z))
theorem kap3_main_bound {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum wm t-main t| ≤ K*t^(255/256:ℝ))
    {x s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) (hsz : s*z=x) :
    |partialSum (kap 2) x - hyperbolaMain x s z| ≤
      s*(K*x^(255/256:ℝ))+2*partialSum wm z+s*(K*z^(255/256:ℝ)) := by
  have hs₀ : 0 < s := by linarith
  have hsx : s ≤ x := by nlinarith only [hs, hsz, hz]
  have hzs : x/s=z := (div_eq_iff hs₀.ne').mpr (by linarith only [hsz])
  have hH := head_estimate hK hA hs hsx
  have hF := floor_estimate hs hsx
  rw [hzs] at hF
  have hE : |s*(partialSum wm z-main z)| ≤ s*(K*z^(255/256:ℝ)) := by
    rw [abs_mul,abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left (hA z hz) hs₀.le
  rw [kap3_split hs hsx,hzs]
  let H := ∑ j ∈ below s, partialSum wm (x/j)
  let F := ∑ d ∈ below z, wm d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)
  change |H+F-hyperbolaMain x s z| ≤ _
  rw [show H+F-hyperbolaMain x s z =
      (H-x*(q (Real.log x)*harmonicSum s-2*(Real.log x-1)*harmonicLog s+harmonicLog2 s))+
      (F-(x*harmonicWM z-s*partialSum wm z))-
      s*(partialSum wm z-main z) by unfold hyperbolaMain main; rw [← hsz]; ring]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hH hF)) hE)
def poly (c₀ c₁ c₂ c₃ u : ℝ) := u^3/3+(c₀-1)*q u-2*(u-1)*c₁+c₂+c₃

private theorem q_bound {u : ℝ} (hu : 0 ≤ u) : |q u| ≤ 2*(1+u)^2 := by
  rw [q,abs_le]
  constructor <;> nlinarith only [hu,sq_nonneg u]

private theorem main_polynomial {c₀ c₁ c₂ c₃ K x s z : ℝ} (hs : 1 ≤ s) (hz : s ≤ z)
    (hprod : s*z=x) (hK : 0 ≤ K)
    (h₀ : |harmonicSum s-(Real.log s+c₀)| ≤ K*s^(-(1/256):ℝ))
    (h₁ : |harmonicLog s-((Real.log s)^2/2+c₁)| ≤ K*s^(-(1/256):ℝ))
    (h₂ : |harmonicLog2 s-((Real.log s)^3/3+c₂)| ≤ K*s^(-(1/256):ℝ))
    (h₃ : |harmonicWM z-((Real.log z)^3/3+c₃)| ≤ K*z^(-(1/256):ℝ)) :
    |hyperbolaMain x s z-x*poly c₀ c₁ c₂ c₃ (Real.log x)| ≤
      x*(6*(1+Real.log x)^2*(K*s^(-(1/256):ℝ))) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hz₀ := hs₀.trans_le hz
  have hsum : Real.log x=Real.log s+Real.log z := by
    rw [← hprod,Real.log_mul hs₀.ne' hz₀.ne']
  have hx : 1 ≤ x := by rw [← hprod]; exact one_le_mul_of_one_le_of_one_le hs (hs.trans hz)
  have hlog := Real.log_nonneg hx
  let e₀ := harmonicSum s-(Real.log s+c₀)
  let e₁ := harmonicLog s-((Real.log s)^2/2+c₁)
  let e₂ := harmonicLog2 s-((Real.log s)^3/3+c₂)
  let e₃ := harmonicWM z-((Real.log z)^3/3+c₃)
  have he : hyperbolaMain x s z-x*poly c₀ c₁ c₂ c₃ (Real.log x) =
      x*(q (Real.log x)*e₀-2*(Real.log x-1)*e₁+e₂+e₃) := by
    dsimp [hyperbolaMain,e₀,e₁,e₂,e₃,poly,q]; rw [hsum]; ring
  have hL : |2*(Real.log x-1)| ≤ 2*(1+Real.log x)^2 := by
    rw [abs_le]; constructor <;> nlinarith only [hlog,sq_nonneg (Real.log x)]
  have h₃' : |e₃| ≤ K*s^(-(1/256):ℝ) := h₃.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs₀ hz (by norm_num)) hK)
  let B := K*s^(-(1/256):ℝ)
  let H := (1+Real.log x)^2
  have hH : 1 ≤ H := one_le_pow₀ (le_add_of_nonneg_right hlog)
  have hB : 0 ≤ B := by unfold B; positivity
  have hBH : B ≤ H*B := le_mul_of_one_le_left hB hH
  rw [he,abs_mul,abs_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hx)
  have h₀' : |q (Real.log x)*e₀| ≤ 2*H*B := by
    rw [abs_mul]; exact mul_le_mul (q_bound hlog) h₀ (abs_nonneg _) (by unfold H; positivity)
  have h₁' : |2*(Real.log x-1)*e₁| ≤ 2*H*B := by
    rw [abs_mul]; exact mul_le_mul hL h₁ (abs_nonneg _) (by unfold H; positivity)
  refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add h₀' h₁')) h₂)) h₃')).trans ?_
  change 2*H*B + 2*H*B + B + B ≤ 6*H*B
  linarith only [hBH]
private theorem cut_power {x : ℝ} (hx : 1 ≤ x) {a b c : ℝ} (h : a+b ≤ c) :
    x^a*x^b ≤ x^c := by
  rw [← Real.rpow_add (by linarith : 0 < x)]
  exact Real.rpow_le_rpow_of_exponent_le hx h
theorem kap3_summatory_of_RH (hRH : RiemannHypothesis) :
    ∃ a b c D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum (kap 2) x-x*((Real.log x)^3/3+a*(Real.log x)^2+b*Real.log x+c)| ≤
        D*x^(1-1/1048576:ℝ) := by
  obtain ⟨C,hC,hA⟩ := wm_of_RH hRH
  obtain ⟨c₀,c₁,c₂,c₃,K,hK,hH⟩ := harmonic_data hRH
  refine ⟨c₀-1,-2*(c₀-1)-2*c₁,2*(c₀-1)+2*c₁+c₂+c₃,
    4*C+4*1048577^2+6*1048577^2*K,by positivity,?_⟩
  intro x hx
  have hx₀ := zero_lt_one.trans_le hx
  let s := x^(1/512:ℝ)
  let z := x^(511/512:ℝ)
  let U := x^(1-1/1048576:ℝ)
  let V := x^(1/1048576:ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow hx (by norm_num)
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hsz : s*z=x := by dsimp [s,z]; rw [← Real.rpow_add hx₀]; norm_num
  have hle : s ≤ z := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he₁ := kap3_main_bound hC.le hA hs hz hsz
  have he₂ := main_polynomial hs hle hsz hK.le (hH s hs).1 (hH s hs).2.1
    (hH s hs).2.2.1 (hH z hz).2.2.2
  have hL := Real.log_le_rpow_div hx₀.le (show (0:ℝ)<1/1048576 by norm_num)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hlog : 1+Real.log x ≤ 1048577*V := by dsimp [V] at *; linarith only [hL, hV]
  have hlog₂ := pow_le_pow_left₀ (show 0 ≤ 1+Real.log x by
    linarith only [Real.log_nonneg hx]) hlog 2
  have hsz₁ : s*x^(255/256:ℝ) ≤ U := cut_power hx (by norm_num)
  have hzpow : z^(255/256:ℝ) ≤ U := by
    dsimp [z,U]; rw [← Real.rpow_mul hx₀.le]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsz₂ : s*z^(255/256:ℝ) ≤ U := by
    dsimp [s,z,U]; rw [← Real.rpow_mul hx₀.le]; exact cut_power hx (by norm_num)
  have hzV : z*V^2 ≤ U := by
    rw [sq,show V*V=x^(1/1048576+1/1048576:ℝ) by dsimp [V]; rw [← Real.rpow_add hx₀]]
    exact cut_power hx (by norm_num)
  have hzl : Real.log z ≤ Real.log x := Real.log_le_log (by linarith only [hz])
    (by nlinarith only [hs, hsz, hz])
  have hz₀ := zero_lt_one.trans_le hz
  have hA' : partialSum wm z ≤ (2*1048577^2+C)*U := by
    have ha := (le_abs_self _).trans (hA z hz)
    have hl := (le_abs_self _).trans (q_bound (Real.log_nonneg hz))
    have hu := pow_le_pow_left₀ (show 0 ≤ 1+Real.log z by
      linarith only [Real.log_nonneg hz]) (by linarith only [hzl,hlog] :
        1+Real.log z ≤ 1048577*V) 2
    have hj := mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_left hu (by norm_num))) hz₀.le
    unfold main at ha
    linarith only [ha,hj,hzV,mul_le_mul_of_nonneg_left hzpow hC.le]
  have hsvp : x*(s^(-(1/256):ℝ)*V^2) ≤ U := by
    dsimp [s,V,U]
    rw [← Real.rpow_mul hx₀.le, sq, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+((1/512:ℝ)*(-(1/256))+(1/1048576+1/1048576)) ≤ 1-1/1048576)
  have hwt : x*(6*(1+Real.log x)^2*(K*s^(-(1/256):ℝ))) ≤ 6*1048577^2*K*U := by
    have h₁ := mul_le_mul_of_nonneg_right hlog₂
      (show 0 ≤ x*(K*s^(-(1/256):ℝ)) by positivity [lt_of_lt_of_le zero_lt_one hs])
    have h₂ := mul_le_mul_of_nonneg_left hsvp (show 0 ≤ 6*1048577^2*K by positivity)
    linarith only [h₁,h₂]
  rw [show (Real.log x)^3/3+(c₀-1)*(Real.log x)^2+(-2*(c₀-1)-2*c₁)*Real.log x+
    (2*(c₀-1)+2*c₁+c₂+c₃) = poly c₀ c₁ c₂ c₃ (Real.log x) by unfold poly q; ring]
  apply (abs_sub_le (partialSum (kap 2) x) (hyperbolaMain x s z) _).trans
  apply (add_le_add he₁ he₂).trans
  change _ ≤ (4*C+4*1048577^2+6*1048577^2*K)*U
  linarith only [hA',hwt,mul_le_mul_of_nonneg_left hsz₁ hC.le,
    mul_le_mul_of_nonneg_left hsz₂ hC.le]
end Mixed979.Hyperbola
end
