/-
SPDX-License-Identifier: Apache-2.0
Bounds for the additive discrepancy of a cubic logarithm. The integration and
projection steps adapt the first-log proof of Kristian Muri Knausgård,
STVA217, b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b, Src_ReflectedLog.
-/
import MixedLog
import Low90.Second

noncomputable section
open Real MeasureTheory ReflectedPrincipal PrincipalSmoothing BHB
open scoped BigOperators
namespace Mixed979.Period
set_option maxHeartbeats 500000

theorem complete {k : ℕ} (hk : Squarefree k) (hk1 : k ≠ 1) :
    ∑ m ∈ Finset.range k, rmean k m = 0 := by
  have hk0 := Nat.pos_of_ne_zero hk.ne_zero
  have hmu : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℝ) = 0 := by
    rw [Nat.sum_div_divisors k (fun x => (ArithmeticFunction.moebius x : ℝ)),
      BHB.MT.SM1.sum_divisors_moebius, ite_eq_right hk1]
  simp_rw [LowBand.rmean_ramanujan hk]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h : (∑ d ∈ k.divisors, ∑ m ∈ Finset.range k,
      if d ∣ m then (d:ℝ) * (ArithmeticFunction.moebius (k/d) : ℝ) else 0) =
      k * ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k/d) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [range_dvd hk0 hd', ← mul_assoc]
    congr 1
    exact_mod_cast Nat.div_mul_cancel hd'
  rw [h,hmu,mul_zero,zero_div]

theorem rmean_prefix {k n : ℕ} (hk : Squarefree k) (hkn : ¬ k ∣ n) (M : ℕ) :
    |∑ m ∈ Finset.range M, rmean k (m*n)| ≤ k := by
  let K := k / Nat.gcd n k
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n k)
  have hKsq := hk.squarefree_of_dvd hKdvd
  have hK1 : K ≠ 1 := by
    intro h
    apply hkn
    have he : k = Nat.gcd n k := by
      calc
        _ = Nat.gcd n k * K := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
        _ = _ := by rw [h,mul_one]
    exact dvd_trans (dvd_of_eq he) (Nat.gcd_dvd_left n k)
  simp_rw [BHB.MT.rmean_mul_right hk]
  have hper : ∀ m, rmean K (m+K) = rmean K m := by
    intro m
    unfold rmean
    rw [Nat.gcd_add_self_right]
  exact (periodic_short (rmean K) K (Nat.pos_of_ne_zero hKsq.ne_zero) hper
    (complete hKsq hK1) (BHB.Arith.Reduce.abs_rmean_le_one _) M).trans
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk.ne_zero) hKdvd)

theorem phase_prefix {k n : ℕ} (hk : 1 ≤ k) (hkn : ¬ k ∣ n) (M : ℕ) {α : ℝ}
    (ha : α = (n:ℝ)/k ∨ α = -((n:ℝ)/k)) :
    ‖∑ m ∈ Finset.range M, BHB.e (m*α)‖ ≤ k*(1+Real.log k) := by
  have hs : Real.sin (π*((n:ℝ)/k)) ≠ 0 := by
    simpa only [Nat.cast_one,mul_one] using BHB.M2.sin_ne_zero_of_not_dvd hk
      (Nat.coprime_one_left k) hkn
  have hsin : Real.sin (π*α) ≠ 0 := by
    rcases ha with rfl | rfl
    · exact hs
    · rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hs
  have he : |Real.sin (π*α)| = |Real.sin (π*((n:ℝ)/k))| := by
    rcases ha with rfl | rfl
    · rfl
    · rw [mul_neg,Real.sin_neg,abs_neg]
  have hm : n%k ∈ Finset.Icc 1 (k-1) := by
    have h0 := Nat.mod_lt n (show 0 < k from hk)
    have h1 : n%k ≠ 0 := fun h => hkn (Nat.dvd_of_mod_eq_zero h)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h := BHB.M2.norm_sum_e_le hsin 0 M
  simp only [zero_add,he,BHB.M2.EL.abs_sin_mod n k hk] at h
  exact h.trans ((Finset.single_le_sum
    (f:=fun r : ℕ => 1 / |Real.sin (π*((r:ℝ)/k))|) (fun _ _ => by positivity) hm).trans
      (BHB.M2.sum_inv_sin_le hk))


def weight (m : ℕ) := Real.log m ^ 3

theorem weight_nonneg (m : ℕ) : 0 ≤ weight m := pow_nonneg (Real.log_natCast_nonneg _) _

theorem weight_bound (m : ℕ) : weight m ≤ 27*(1+m:ℝ)^2 := by
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have h := Real.log_le_rpow_div hm (show (0:ℝ)<1/3 by norm_num)
  have hh := pow_le_pow_left₀ (Real.log_natCast_nonneg _) h 3
  have he : ((m:ℝ)^(1/3:ℝ))^3=(m:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  rw [div_pow,he] at hh
  unfold weight
  have h27 : Real.log m ^ 3 ≤ 27*(m:ℝ) := hh.trans_eq (by ring)
  nlinarith only [h27,hm,sq_nonneg (m:ℝ)]

theorem sharp {a : ℕ → ℂ} {B : ℝ} (hG : ∀ n : ℕ, ‖∑ m ∈ Finset.range n, a m‖ ≤ B)
    (N : ℕ) : ‖∑ m ∈ Finset.range (N+1), weight m • a m‖ ≤ 2*B*weight N := by
  have hstep (n : ℕ) : 0 ≤ weight (n+1)-weight n := by
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    cases n with
    | zero => norm_num
    | succ n => exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  apply (norm_sub_le ..).trans
  have h₁ : ‖weight N • ∑ m ∈ Finset.range (N+1), a m‖ ≤ weight N*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hG _) (weight_nonneg _)
  have h₂ : ‖∑ i ∈ Finset.range N, (weight (i+1)-weight i) •
      ∑ k ∈ Finset.range (i+1), a k‖ ≤ weight N*B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ Finset.range N, (weight (i+1)-weight i)*B := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hstep _)]
        exact mul_le_mul_of_nonneg_left (hG _) (hstep _)
      _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub weight]; simp [weight]
  linarith only [h₁,h₂]

theorem coord_prefix (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hG : ∀ n : ℕ, ‖∑ m ∈ Finset.range n, a m‖ ≤ B)
    {Y v : ℝ} (hY : 1 ≤ Y) (hv : 0 < v) :
    |partialSum (fun n => weight n * P (a n)) (Y*v)| ≤
      2*B*(1+Real.log Y)^3*(1+v)^3 := by
  let N := ⌊Y*v⌋₊
  have hproj : partialSum (fun n => weight n*P (a n)) (Y*v) =
      P (∑ n ∈ Finset.range (N+1), weight n • a n) := by
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [Nat.range_succ_eq_Icc_zero,Finset.Icc_eq_cons_Ioc (Nat.zero_le N),Finset.sum_cons]
    simp [partialSum,below,N,weight]
  have hln : Real.log N ≤ (1+Real.log Y)*(1+v) := by
    have hlog := Real.log_nonneg hY
    by_cases hn : N=0
    · rw [hn,Nat.cast_zero,Real.log_zero]; positivity
    have hY₀ : 0 < Y := by linarith
    have hu := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn)
      (Nat.floor_le (mul_nonneg hY₀.le hv.le))
    rw [Real.log_mul hY₀.ne' hv.ne'] at hu
    nlinarith only [hu,Real.log_le_self hv.le,mul_nonneg hlog hv.le]
  rw [hproj]
  exact ((hP _).trans (sharp hG N)).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hln 3) (by positivity)).trans_eq (by ring))


private theorem deriv_envelope {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    IntegrableOn (fun t => |deriv H t| * (1+t)^3) (Set.Ioi 0) := by
  obtain ⟨D,hd,hD,hdec⟩ := hH.deriv
  have he : deriv H=D := funext fun x => (hd x).deriv
  rw [he]
  obtain ⟨C,hC⟩ := hdec 5
  have hi := (BHB.MT.SM1.integrableOn_inv_pow 0).const_mul C
  apply Integrable.mono' hi (hD.abs.mul ((continuous_const.add continuous_id).pow 3)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht₀ : 0 < t := ht
  change ‖|D t| * (1+t)^3‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (show (0:ℝ) ≤ 1+t by linarith only [ht₀]) 3))]
  exact (mul_le_mul_of_nonneg_right (hC t ht₀.le) (pow_nonneg (show (0:ℝ) ≤ 1+t by linarith only [ht₀]) 3)).trans_eq (by
    norm_num; field_simp [show (1+t) ≠ 0 by linarith])
private def variation (H : ℝ → ℝ) := ∫ t in Set.Ioi 0, |deriv H t| * (1+t)^3
private theorem discrepancy {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (f : ℕ → ℝ) (h₀ : f 0=0)
    {C Y K : ℝ} (hC : 0 ≤ C) (hf : ∀ n : ℕ, |f n| ≤ C*(1+n)^2) (hY : 0 < Y)
    (hp : ∀ v : ℝ, 0 < v → |partialSum f (Y*v)| ≤ K*(1+v)^3) :
    |∑' n : ℕ, H (n/Y)*f n| ≤ K*variation H := by
  rw [smooth_abel hH f h₀ hC hf hY,abs_neg]
  have hm := (deriv_envelope hH).const_mul K
  have hh : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖deriv H t*partialSum f (Y*t)‖ ≤ K*(|deriv H t| * (1+t)^3) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp t ht) (abs_nonneg _)).trans_eq (by ring)
  simpa only [Real.norm_eq_abs,integral_const_mul,variation] using norm_integral_le_of_norm_le hm hh


def twist (H : ℝ → ℝ) (Y : ℝ) (a : ℕ → ℂ) :=
  ∑' n : ℕ, (H (n/Y)*weight n : ℝ) • a n

theorem twist_summable {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) {Y : ℝ} (hY : 1 ≤ Y)
    {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 2) :
    Summable (fun n : ℕ => (H (n/Y)*weight n : ℝ) • a n) := by
  obtain ⟨A,ha⟩ := hH.decay 4
  have hs := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hg : Summable (fun n : ℕ => (54*|A| * Y^4)*(1/(1+(n:ℝ))^2)) := by
    apply (hs.mul_left (54*|A| * Y^4)).congr
    intro n; push_cast; ring
  apply Summable.of_norm_bounded hg
  intro n
  have hY₀ : 0 < Y := by linarith
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hu : 0 < 1+(n:ℝ)/Y := by positivity
  have hw := ha (n/Y) (div_nonneg hn hY₀.le)
  have ha' : |H (n/Y)| ≤ |A| * Y^4/(1+(n:ℝ))^4 := by
    apply hw.trans
    calc
      _ ≤ |A|/(1+(n:ℝ)/Y)^4 := by gcongr; exact le_abs_self _
      _ = |A| * Y^4/(Y+n)^4 := by field_simp [hY₀.ne']
      _ ≤ _ := by gcongr
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _)]
  exact (mul_le_mul (mul_le_mul ha' (weight_bound n) (weight_nonneg n)
    (by positivity)) (hb n) (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

theorem twisted_cube {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ (a : ℕ → ℂ) (B : ℝ),
      (∀ n, ‖a n‖ ≤ 2) → 0 ≤ B → (∀ n : ℕ, ‖∑ m ∈ Finset.range n, a m‖ ≤ B) →
      ‖twist H Y a‖ ≤ C*B*(1+Real.log Y)^3 := by
  have hV : 0 ≤ variation H := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith only [show 0 < t from ht]) _)
  refine ⟨4*variation H,by positivity,?_⟩
  intro Y hY a B hb hB hG
  let K := 2*B*(1+Real.log Y)^3
  have hcoord (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) :
      |P (twist H Y a)| ≤ K*variation H := by
    unfold twist
    rw [P.map_tsum (twist_summable hH hY hb)]
    simp_rw [map_smul,smul_eq_mul,mul_assoc]
    refine discrepancy hH _ (by simp [weight]) (C:=54) (by norm_num) ?_ (by linarith) ?_
    · intro n; rw [abs_mul,abs_of_nonneg (weight_nonneg _)]
      exact (mul_le_mul (weight_bound n) ((hP _).trans (hb n))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · intro v hv
      exact coord_prefix P hP hB hG hY hv
  have h := (Complex.norm_le_abs_re_add_abs_im (twist H Y a)).trans (add_le_add
    (hcoord Complex.reCLM Complex.abs_re_le_norm) (hcoord Complex.imCLM Complex.abs_im_le_norm))
  exact h.trans_eq (by dsimp only [K]; ring)


def discrepancySeq (k n : ℕ) (α : ℝ) (m : ℕ) : ℂ :=
  BHB.e (m*α) - (rmean k (m*n):ℂ)

theorem disc_norm (k n : ℕ) (α : ℝ) (m : ℕ) : ‖discrepancySeq k n α m‖ ≤ 2 := by
  apply le_trans (norm_sub_le _ _)
  rw [BHB.norm_e,Complex.norm_real,Real.norm_eq_abs]
  linarith only [BHB.Arith.Reduce.abs_rmean_le_one k (m*n)]

theorem disc_prefix {k n : ℕ} (hk : Squarefree k) {α : ℝ}
    (ha : α = (n:ℝ)/k ∨ α = -((n:ℝ)/k)) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, discrepancySeq k n α m‖ ≤ k*(2+Real.log k) := by
  have hk0 := Nat.pos_of_ne_zero hk.ne_zero
  by_cases hkn : k ∣ n
  · have he (m : ℕ) : discrepancySeq k n α m = 0 := by
      have hr : rmean k (m*n) = 1 := by
        unfold rmean
        rw [Nat.gcd_eq_left (Dvd.dvd.mul_left hkn m),Nat.div_self hk0]
        simp
      unfold discrepancySeq
      rw [hr,Complex.ofReal_one,sub_eq_zero]
      obtain ⟨j,rfl⟩ := hkn
      have hx : ((k*j:ℕ):ℝ) / k = j := by push_cast; field_simp
      rw [hx] at ha
      rcases ha with rfl | rfl
      · rw [← Nat.cast_mul,BHB.e_natCast]
      · have h := BHB.e_intCast (-((m*j:ℕ):ℤ))
        push_cast at h
        rw [mul_neg]; exact h
    simp_rw [he,Finset.sum_const_zero,norm_zero]
    positivity [Real.log_natCast_nonneg k]
  unfold discrepancySeq
  rw [Finset.sum_sub_distrib,← Complex.ofReal_sum]
  apply le_trans (norm_sub_le _ _)
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [phase_prefix hk0 hkn M ha,rmean_prefix hk hkn M]

def J3 (w : BHB.Weight) (T : ℝ) (k n : ℕ) :=
  ∑' m : ℕ, (weight m:ℂ) *
    (wtwo w.h T (((m*n:ℕ):ℝ)/k) - wmean w.h T (((m*n:ℕ):ℝ)/k) (rmean k (m*n)))

theorem J3_identity (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hY : 1 ≤ k*T/(2*π*n)) :
    J3 w T k n =
      twist (BHB.Arith.hside w.h (-1)) (k*T/(2*π*n)) (discrepancySeq k n (-((n:ℝ)/k))) +
      twist (BHB.Arith.hside w.h 1) (k*T/(2*π*n)) (discrepancySeq k n ((n:ℝ)/k)) := by
  have hm := BHB.Arith.adm_hside w (s := -1) (Or.inr rfl)
  have hp := BHB.Arith.adm_hside w (s := 1) (Or.inl rfl)
  unfold twist J3
  rw [← (twist_summable hm hY (disc_norm k n (-((n:ℝ)/k)))).tsum_add
    (twist_summable hp hY (disc_norm k n ((n:ℝ)/k)))]
  refine tsum_congr fun m => ?_
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : ((m*n:ℕ):ℝ)/k = m*((n:ℝ)/k) := by push_cast; ring
  have harg : 2*π*((m:ℝ)*((n:ℝ)/k))/T = (m:ℝ)/(k*T/(2*π*n)) := by field_simp
  simp only [wtwo,wmean,BHB.Arith.hside,hx,harg,Complex.real_smul,discrepancySeq,
    Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,mul_neg]
  push_cast
  ring


theorem J3_bound (w : BHB.Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ k n : ℕ, Squarefree k → 1 ≤ n →
      1 ≤ k*T/(2*π*n) →
      ‖J3 w T k n‖ ≤ C*(k*(2+Real.log k))*(1+Real.log (k*T/(2*π*n)))^3 := by
  obtain ⟨C₁,h₁,hC₁⟩ := twisted_cube (BHB.Arith.adm_hside w (s := -1) (Or.inr rfl))
  obtain ⟨C₂,h₂,hC₂⟩ := twisted_cube (BHB.Arith.adm_hside w (s := 1) (Or.inl rfl))
  refine ⟨C₁+C₂,add_nonneg h₁ h₂,fun T hT k n hk hn hY => ?_⟩
  rw [J3_identity w hT (Nat.pos_of_ne_zero hk.ne_zero) hn hY]
  have hB : 0 ≤ (k:ℝ)*(2+Real.log k) := by positivity [Real.log_natCast_nonneg k]
  have h₁' := hC₁ _ hY _ _ (disc_norm k n (-((n:ℝ)/k))) hB (disc_prefix hk (Or.inr rfl))
  have h₂' := hC₂ _ hY _ _ (disc_norm k n ((n:ℝ)/k)) hB (disc_prefix hk (Or.inl rfl))
  exact (norm_add_le _ _).trans ((add_le_add h₁' h₂').trans_eq (by ring))

end Mixed979.Period
end
