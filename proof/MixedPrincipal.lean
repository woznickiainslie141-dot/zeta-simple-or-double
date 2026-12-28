/-
SPDX-License-Identifier: Apache-2.0
Uniform Ramanujan means of the cubic prime-power coefficient.
The divisor decomposition adapts Knausgård STVA217, LowBand.Iper_approx,
commit b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b.
-/
import MixedHyperbola
import MixedSmooth

noncomputable section
open LowBand BHB BHB.MT BHB.Red BHB.Arith
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Principal
set_option maxHeartbeats 1000000

abbrev saving : ℝ := 1 / 1048576

def I3 (w : Weight) (K : ℕ) (Y : ℝ) :=
  ∑' m : ℕ, kap 2 m * rmean K m * Hsym w.h (m / Y)

def A3 (d : ℕ) := ∑ q ∈ d.primeFactors, Real.log q ^ 3 * Valuation.offset q

def G3 (a b c : ℝ) (K : ℕ) (Y : ℝ) :=
  ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) *
    (Smooth.cubic a b c (Real.log Y - Real.log d) + A3 d)

theorem hasSum_d (w : Weight) {d : ℕ} (hd : Squarefree d)
    {Y : ℝ} (hY : 0 < Y) (hH0 : Hsym w.h 0 = 0) {Sk : ℝ} {Sv : ℕ → ℝ}
    (hk : HasSum (fun j : ℕ => kap 2 j * Hsym w.h (j / (Y / d))) Sk)
    (hv : ∀ q ∈ d.primeFactors,
      HasSum (fun j : ℕ => ((padicValNat q j : ℝ)+1)^2 * Hsym w.h (j / (Y / d))) (Sv q)) :
    HasSum (fun m : ℕ => if d ∣ m then kap 2 m * Hsym w.h (m / Y) else 0)
      (Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 3 * Sv q) := by
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have hinj : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro m hm
    exact ite_eq_right (fun ⟨j,hj⟩ => hm ⟨j,hj.symm⟩)
  have hB := hasSum_sum (s:=d.primeFactors) fun q hq =>
    (hv q hq).mul_left (Real.log q ^ 3)
  convert hk.add hB using 1
  funext j
  simp only [Function.comp,ite_eq_left (dvd_mul_right d j)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hH0]
  · have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
    have harg : ((d * j : ℕ) : ℝ) / Y = (j : ℝ) / (Y / d) := by
      push_cast; field_simp
    rw [kap_sqfree_mul 2 hd hj.ne',harg,add_mul,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

theorem sum_log_cube_le {K d : ℕ} (hd : d ≠ 0) (hdK : d ≤ K) :
    ∑ q ∈ d.primeFactors, Real.log q ^ 3 ≤ Real.log K ^ 3 := by
  have hd₀ : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hlogd := Real.log_natCast_nonneg d
  calc
    _ ≤ ∑ q ∈ d.primeFactors, Real.log q ^ 2 * Real.log d := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [show (3:ℕ) = 2+1 by decide,pow_succ]
      have hq₀ : (0:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
      have hqd := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_primeFactors hq)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hq₀ (by exact_mod_cast hqd)) (sq_nonneg _)
    _ ≤ Real.log d ^ 3 := by
      rw [← Finset.sum_mul,show (3:ℕ) = 2+1 by decide,pow_succ]
      exact mul_le_mul_of_nonneg_right (PerKAux.sum_log_sq_le hd) hlogd
    _ ≤ _ := pow_le_pow_left₀ hlogd (Real.log_le_log hd₀ (by exact_mod_cast hdK)) 3

theorem err_d {κ a b c Y Cκ Cv Sk : ℝ} {K d : ℕ} {Sv : ℕ → ℝ}
    (hd0 : 0 < d) (hdK : d ≤ K) (hKY : (K:ℝ) ≤ Y)
    (hCκ : 0 ≤ Cκ) (hCv : 0 ≤ Cv)
    (ek : |Sk - κ * (Y / d) * Smooth.cubic a b c (Real.log (Y / d))| ≤ Cκ * (Y / d) ^ (1 - saving))
    (ev : ∀ q ∈ d.primeFactors, |Sv q - κ * (Y / d) * Valuation.offset q| ≤ Cv * Real.sqrt (Y / d)) :
    (d:ℝ) * |(Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 3 * Sv q)
        - κ * (Y / d) * (Smooth.cubic a b c (Real.log Y - Real.log d) + A3 d)|
      ≤ (Cκ + Cv * Real.log K ^ 3) * ((K:ℝ) ^ saving * Y ^ (1 - saving)) := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  have hdK' : (d:ℝ) ≤ K := by exact_mod_cast hdK
  have hY0 := hdpos.trans_le (hdK'.trans hKY)
  have hYd1 : 1 ≤ Y / d := (one_le_div hdpos).mpr (hdK'.trans hKY)
  have hsqrt : Real.sqrt (Y/d) ≤ (Y/d)^(1-saving) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hYd1 (by norm_num [saving])
  have hl : Real.log (Y / d) = Real.log Y - Real.log d := Real.log_div hY0.ne' hdpos.ne'
  have he : |(∑ q ∈ d.primeFactors, Real.log q ^ 3 * Sv q) - κ * (Y/d) * A3 d| ≤
      Cv * Real.log K ^ 3 * (Y/d)^(1-saving) := by
    rw [A3,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q ∈ d.primeFactors, Real.log q ^ 3 * (Cv * (Y/d)^(1-saving)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [mul_left_comm (κ * (Y/d)),← mul_sub,abs_mul,
          abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) 3)]
        exact mul_le_mul_of_nonneg_left ((ev q hq).trans
          (mul_le_mul_of_nonneg_left hsqrt hCv)) (pow_nonneg (Real.log_natCast_nonneg _) 3)
      _ ≤ Real.log K ^ 3 * (Cv * (Y/d)^(1-saving)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_log_cube_le hd0.ne' hdK) (by positivity)
      _ = _ := by ring
  have hp : (d:ℝ) * (Y/d)^(1-saving) ≤ (K:ℝ)^saving * Y^(1-saving) := by
    have hpow : (d:ℝ)^saving * (d:ℝ)^(1-saving) = d := by
      rw [← Real.rpow_add hdpos]; norm_num
    rw [Real.div_rpow hY0.le hdpos.le]
    have hds : 0 < (d:ℝ)^(1-saving) := by positivity
    calc
      _ = (d:ℝ)^saving * Y^(1-saving) := by
        rw [← mul_div_assoc,div_eq_iff hds.ne',mul_right_comm, hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hdpos.le hdK' (by norm_num [saving])) (by positivity)
  rw [← hl,mul_add (κ * (Y/d)),add_sub_add_comm]
  have hlogK := Real.log_natCast_nonneg K
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ek he)) hdpos.le).trans
  rw [← add_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (by positivity)


theorem I3_approx (hRH : RiemannHypothesis) (w : Weight) :
    ∃ a b c Cκ Cv : ℝ, 0 ≤ Cκ ∧ 0 ≤ Cv ∧ ∀ K : ℕ, Squarefree K →
      ∀ Y : ℝ, (K:ℝ) ≤ Y →
      |I3 w K Y - w.kap1 * Y / Nat.totient K * G3 a b c K Y| ≤
        (dtau 2 K / Nat.totient K) *
          ((Cκ + Cv * Real.log K ^ 3) * ((K:ℝ) ^ saving * Y ^ (1 - saving))) := by
  obtain ⟨a',b',c',D,hD,hprefix⟩ := Hyperbola.kap3_summatory_of_RH hRH
  obtain ⟨a,b,c,Cκ,hCκ,hκ⟩ := Smooth.smooth_kap3_of_prefix (δ:=saving)
    (by norm_num [saving]) (by norm_num [saving]) hD hprefix w
  obtain ⟨Cv,hCv,hv⟩ := Valuation.smooth_val2 w
  obtain ⟨_,hCH⟩ := BHB.MT.tameBy_Hsym w
  have hH0 : Hsym w.h 0 = 0 := hCH.zero
  refine ⟨a,b,c,Cκ,Cv,hCκ,hCv,fun K hK Y hKY => ?_⟩
  have hK0 : K ≠ 0 := hK.ne_zero
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK0
  have hY0 : 0 < Y := by linarith
  have hφ0 : (0:ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hK0)
  have hdiv : ∀ d ∈ K.divisors, 0 < d ∧ d ≤ K ∧ Squarefree d ∧ 1 ≤ Y / d := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdK := Nat.divisor_le hd
    refine ⟨hd0, hdK, hK.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd), ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast hd0)]
    have : (d:ℝ) ≤ K := by exact_mod_cast hdK
    linarith only [hKY, this]

  let V : ℕ → ℝ := fun d =>
    (∑' j : ℕ, kap 2 j * Hsym w.h (j/(Y/d))) +
    ∑ q ∈ d.primeFactors, Real.log q ^ 3 * (∑' j : ℕ,
      ((padicValNat q j : ℝ)+1)^2 * Hsym w.h (j/(Y/d)))
  let coef : ℕ → ℝ := fun d => (d:ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K
  let Gd : ℕ → ℝ := fun d => Smooth.cubic a b c (Real.log Y - Real.log d) + A3 d
  have hsum_d : ∀ d ∈ K.divisors, HasSum (fun M : ℕ =>
      if d ∣ M then kap 2 M * Hsym w.h (M / Y) else 0) (V d) := by
    intro d hd
    obtain ⟨_, _, hdsq, hYd⟩ := hdiv d hd
    have hy := zero_lt_one.trans_le hYd
    exact hasSum_d w hdsq hY0 hH0 (hκ _ hy).1.hasSum
      (fun q hq => (hv _ hy q (Nat.prime_of_mem_primeFactors hq)).1.hasSum)
  have hI : I3 w K Y = ∑ d ∈ K.divisors, coef d * V d := by
    have hall := hasSum_sum (fun d hd => (hsum_d d hd).mul_left (coef d))
    rw [← hall.tsum_eq, I3]
    refine tsum_congr fun M => ?_
    rw [rmean_ramanujan hK M, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp only [coef] <;> ring
  have hG : w.kap1 * Y / Nat.totient K * G3 a b c K Y =
      ∑ d ∈ K.divisors, coef d * (w.kap1 * (Y / d) * Gd d) := by
    unfold G3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    simp only [coef, Gd]
    field_simp

  set B := (Cκ + Cv * Real.log K ^ 3) * ((K:ℝ) ^ saving * Y ^ (1 - saving))
  have hE : ∀ d ∈ K.divisors, (d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d| ≤ B := by
    intro d hd
    obtain ⟨hd0, hdK, _, hYd⟩ := hdiv d hd
    have hy := zero_lt_one.trans_le hYd
    exact err_d hd0 hdK hKY hCκ hCv (hκ _ hy).2
      (fun q hq => (hv _ hy q (Nat.prime_of_mem_primeFactors hq)).2)
  rw [hI, hG, ← Finset.sum_sub_distrib, PerKAux.dtau_two_eq]
  calc |∑ d ∈ K.divisors, (coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d))|
      ≤ ∑ d ∈ K.divisors, |coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ K.divisors, B / Nat.totient K := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← mul_sub, abs_mul]
        have hμ : |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hcoef : |coef d| ≤ (d:ℝ) / Nat.totient K := by
          simp only [coef]
          rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hφ0]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hμ) hφ0.le
        calc |coef d| * |V d - w.kap1 * (Y / d) * Gd d|
            ≤ (d:ℝ) / Nat.totient K * |V d - w.kap1 * (Y / d) * Gd d| :=
              mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ = ((d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d|) / Nat.totient K := by ring
          _ ≤ B / Nat.totient K := div_le_div_of_nonneg_right (hE d hd) hφ0.le
    _ = ((K.divisors.card : ℝ) / Nat.totient K) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Mixed979.Principal
end
