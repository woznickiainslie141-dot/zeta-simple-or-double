/-
SPDX-License-Identifier: Apache-2.0
A second derivative via a single application of the first-log Poisson theorem.
The divisor summation adapts Knausgård STVA217, ReflectedArithmetic.divisor_row.
-/
import MixedPacket
import Low90.Third

noncomputable section
open BHB BHB.Red BHB.Arith Distinct67 Distinct67.WPD Filter Complex
open scoped ArithmeticFunction BigOperators Real
namespace Mixed979.Poisson
set_option maxHeartbeats 950000

def d2 (T : ℝ) (m : ℕ) := dco (Xtr T) m * Real.log m

def rawRow (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑ m ∈ Mrange (Xtr T), (d2 T m:ℂ) *
    ∑' q : ℕ, (Λ q:ℂ) * L1.kernel w T m k n q

def centre (k n q : ℕ) := Real.log (((q*n:ℕ):ℝ)/k)

def linRow (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑' q : ℕ, (Λ q:ℂ) * (centre k n q:ℂ) *
    ∑' j : ℤ, (if j=0 then 0 else Lterm1 w T k (q*n) j)

def midRow (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑' q : ℕ, (Λ q:ℂ) * (centre k n q:ℂ) *
    ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ) * L1.kernel w T m k n q

def zeroRow (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑' q : ℕ, (Λ q:ℂ) * (centre k n q:ℂ) * Iterm1 w T k (q*n) 0

def nePart (w : Weight) (T : ℝ) (k n q : ℕ) :=
  ∑' j : ℤ, (if j=0 then 0 else Iterm1 w T k (q*n) j - Lterm1 w T k (q*n) j)

def neRow (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑' q : ℕ, (Λ q:ℂ) * (centre k n q:ℂ) * nePart w T k n q

private def W (w : Weight) (T : ℝ) (k p m : ℕ) := wtwo w.h T ((m:ℝ)*p/k)
private def coeff (k p n : ℕ) : ℂ := ((Λ n*Real.log ((n:ℝ)*p/k)^2:ℝ):ℂ)
private lemma scale_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ}
    (hk : 0 < k) (hp : 0 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ‖W w T k p m‖ ≤ C/(m:ℝ)^5 := by
  obtain ⟨A,hA,h⟩ := w.h_decay' 5
  let a := 2*Real.pi*p/(k*T)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨2*A/a^5,by positivity,?_⟩
  intro m hm
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hz : 2*Real.pi*((m:ℝ)*p/k)/T=a*m := by dsimp [a]; ring
  have hs (s : ℝ) (he : |s|=a*m) : |w.h s| ≤ A/(a*m)^5 := by
    have he' := h s
    rw [he] at he'
    apply he'.trans
    apply div_le_div_of_nonneg_left hA (by positivity)
    gcongr
    linarith
  apply (Lin1Aux.norm_wtwo_le ..).trans
  rw [hz]
  have ham := mul_pos ha hm₀
  exact (add_le_add (hs _ (by rw [abs_neg,abs_of_pos ham])) (hs _ (abs_of_pos ham))).trans_eq (by ring)
private lemma summable_coeff (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    Summable (fun b : ℕ × ℕ => ‖coeff k p b.1‖*‖W w T k p ((b.2+1)*b.1)‖) := by
  obtain ⟨A,hA,hW⟩ := scale_decay w hT hk hp
  let C := 1+Real.log p+Real.log k
  have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_natCast_nonneg k,Real.log_natCast_nonneg p]
  have hf : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hg : Summable (fun i : ℕ => (((i+1:ℕ):ℝ)^2)⁻¹) := (summable_nat_add_iff 1).mpr hf
  have hmaj := (hf.mul_of_nonneg hg (fun n => by positivity) (fun i => by positivity)).mul_left (C^2*A)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hmaj
  intro b
  obtain ⟨n,i⟩ := b
  dsimp
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [coeff]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hi : 1 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i
  have hcoef : ‖coeff k p n‖ ≤ (n:ℝ)^3*C^2 := by
    rw [coeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hz : |Real.log ((n:ℝ)*p/k)| ≤ (n:ℝ)*C := by
      have hs := Lin1Aux.abs_log_div_le (Nat.mul_pos hn hp) hk
      rw [Nat.cast_mul,Real.log_mul hn₀.ne' (by exact_mod_cast hp.ne')] at hs
      apply hs.trans
      dsimp only [C]
      nlinarith only [Real.log_le_self hn₀.le,mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg p),
        mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg k)]
    exact (mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn₀.le)) (pow_le_pow_left₀ (abs_nonneg _) hz 2)
      (by positivity) hn₀.le).trans_eq (by ring)
  have hw := hW _ (Nat.mul_pos (Nat.succ_pos i) hn)
  rw [Nat.cast_mul] at hw
  have hpow := pow_le_pow_right₀ hi (by norm_num : 2 ≤ 5)
  have hw' : ‖W w T k p ((i+1)*n)‖ ≤ A/(((i+1:ℕ):ℝ)^2*(n:ℝ)^5) := by
    rw [mul_pow] at hw
    apply hw.trans
    apply div_le_div_of_nonneg_left hA (by positivity)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  exact (mul_le_mul hcoef hw' (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem divisor_row (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    linRow w T k n = ((1/(k:ℝ):ℝ):ℂ) * ∑' m : ℕ,
      ((∑ q ∈ m.divisors, Λ q * (Real.log q + Real.log n - Real.log k)^2:ℝ):ℂ) *
        wtwo w.h T (((m*n:ℕ):ℝ)/k) := by
  have hc : coeff k n 0=0 := by simp [coeff]
  have he := tsum_divisors_mul (c:=coeff k n) (W:=W w T k n) hc (summable_coeff w hT hk hn)
  have hr (m : ℕ) : (∑ q ∈ m.divisors, coeff k n q) =
      ((∑ q ∈ m.divisors, Λ q * (Real.log q + Real.log n - Real.log k)^2:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq₀ : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_mem_divisors hq
    have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
    have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
    rw [coeff, Real.log_div (by positivity) hk₀.ne',Real.log_mul hq₀.ne' hn₀.ne']
  simp_rw [hr] at he
  simp only [Nat.cast_mul]
  change linRow w T k n = _ * ∑' m : ℕ, _*W w T k n m
  rw [he,← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [coeff]
  rw [(tsum_Lterm1 w hT hk (Nat.mul_pos hq hn)).2]
  have hx (i : ℕ) : (((i+1)*(q*n):ℕ):ℝ)/k = (((i+1)*q:ℕ):ℝ)*n/k := by push_cast; ring
  simp_rw [hx]
  unfold coeff centre W
  push_cast
  ring

def cap (T : ℝ) (k n : ℕ) := 4*(k:ℝ)*Xtr T/n
def Q (T : ℝ) (k n : ℕ) := Finset.Icc 1 ⌊cap T k n⌋₊

theorem mem_Q {T : ℝ} (hT : 0 < T) {k n q : ℕ} (hq : q ∈ Q T k n) :
    0 < q ∧ (q:ℝ) ≤ cap T k n := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
  have hX := Xtr_pos hT
  exact ⟨h1,(Nat.cast_le.mpr h2).trans (Nat.floor_le (by unfold cap; positivity))⟩

theorem outside {T : ℝ} {k n q : ℕ} (hn : 1 ≤ n) (h1 : 0 < q)
    (hq : q ∉ Q T k n) : 4*(k:ℝ)*Xtr T < (q*n:ℕ) := by
  have h : cap T k n < q := lt_of_not_ge fun he => hq (Finset.mem_Icc.mpr ⟨h1,Nat.le_floor he⟩)
  rw [Nat.cast_mul]
  exact (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp h

theorem zero_kernel (w : Weight) {T : ℝ} (hT : 0 < T) (hTK : 2*w.kappa ≤ T)
    {k n q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hq : q ∉ Q T k n)
    {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    (Λ q:ℂ) * L1.kernel w T m k n q = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  have hk0 : (0:ℝ)<k := by exact_mod_cast hk
  have hn0 : (0:ℝ)<(q*n:ℕ) := by exact_mod_cast Nat.mul_pos hq0 hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hz : w.k (T*Real.log ((m:ℝ)*k/(q*n:ℕ))) = 0 := by
    by_contra hne
    have ht := (near_packet hT w.kappa_pos.le hTK hk0 hn0 hm0 (w.k_supp _ hne)).1
    have ht' := mul_le_mul_of_nonneg_right (mem_Mrange_le (Xtr_pos hT).le hm) hk0.le
    linarith only [ht,ht',outside hn hq0 hq]
  simp only [L1.kernel,hz,mul_zero]

theorem raw_finite (w : Weight) {T : ℝ} (hT : 0 < T) (hTK : 2*w.kappa ≤ T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    rawRow w T k n = ∑ q ∈ Q T k n, ∑ m ∈ Mrange (Xtr T),
      (d2 T m:ℂ)*((Λ q:ℂ)*L1.kernel w T m k n q) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum]
  exact congrArg _ (tsum_eq_sum fun q hq => zero_kernel w hT hTK hk hn hq hm)

theorem mid_outside (w : Weight) {T : ℝ} (hT : 0 < T) (hTK : 2*w.kappa ≤ T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (q : ℕ) (hq : q ∉ Q T k n) :
    (Λ q:ℂ) * (centre k n q:ℂ) *
      ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*L1.kernel w T m k n q = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := zero_kernel w hT hTK hk hn hq hm
  linear_combination (centre k n q:ℂ) * (dco (Xtr T) m:ℂ) * h

theorem k_bound (w : Weight) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, ‖w.k t‖ ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=-w.kappa) (b:=w.kappa)).exists_bound_of_continuousOn
    (w.k_smooth 0).continuous.continuousOn
  refine ⟨|A|,abs_nonneg _,fun t => ?_⟩
  by_cases hz : w.k t=0
  · rw [hz,norm_zero]; exact abs_nonneg _
  exact (hA t (abs_le.mp (w.k_supp _ hz))).trans (le_abs_self A)

theorem Xtr_div {T : ℝ} (hT : 0 < T) : Xtr T/T = T^(1/2:ℝ) := by
  rw [Xtr,div_eq_iff hT.ne']
  calc
    _ = T^((1/2:ℝ)+1) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hT, Real.rpow_one]

theorem cap_bound {T : ℝ} (hT : 2 ≤ T) {k n : ℕ} (hn : 1 ≤ n) (hkT : (k:ℝ) ≤ T) :
    cap T k n ≤ T^5 := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 := zero_lt_one.trans_le hT1
  have hx : Xtr T ≤ T^2 := by
    rw [Xtr,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 4 ≤ T^2 := by nlinarith only [hT]
  have hX := Xtr_pos hT0
  apply (div_le_self (by positivity : 0 ≤ 4*(k:ℝ)*Xtr T) hn1).trans
  exact (mul_le_mul (mul_le_mul h4 hkT (by positivity) (by positivity))
    hx hX.le (by positivity)).trans_eq (by ring)


theorem q_log {T : ℝ} (hT : 2 ≤ T) {k n q : ℕ} (hn : 1 ≤ n) (hkT : (k:ℝ) ≤ T)
    (hq : q ∈ Q T k n) : Real.log q ≤ 5*Real.log T := by
  obtain ⟨hq0,hqc⟩ := mem_Q (by linarith only [hT]) hq
  have h := Real.log_le_log (by exact_mod_cast hq0 : (0:ℝ)<q) (hqc.trans (cap_bound hT hn hkT))
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

theorem centre_bound {T : ℝ} {k n q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hkT : (k:ℝ) ≤ T) (hnT : (n:ℝ) ≤ T) :
    |centre k n q| ≤ 2*Real.log T + Real.log q := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  unfold centre
  rw [Nat.cast_mul,Real.log_div (by positivity) hk0.ne',
    Real.log_mul hq0.ne' hn0.ne',abs_le]
  constructor <;> linarith only [Real.log_natCast_nonneg k,Real.log_natCast_nonneg n,
    Real.log_natCast_nonneg q,Real.log_le_log hk0 hkT,Real.log_le_log hn0 hnT]

theorem harm_Q {T : ℝ} (hT : 2 ≤ T) {k n : ℕ} (hn : 1 ≤ n) (hkT : (k:ℝ) ≤ T)
    (hL : 1 ≤ Real.log T) : ∑ q ∈ Q T k n, 1/(q:ℝ) ≤ 6*Real.log T := by
  apply (sum_Icc_one_div_le_one_add_log _).trans
  rcases Nat.eq_zero_or_pos ⌊cap T k n⌋₊ with h | h
  · rw [h,Nat.cast_zero,Real.log_zero]
    linarith only [hL]
  · have hz := q_log hT hn hkT (show ⌊cap T k n⌋₊ ∈ Q T k n from Finset.mem_Icc.mpr ⟨h,le_rfl⟩)
    linarith only [hz,hL]


def localErr (w : Weight) (T : ℝ) (k n q m : ℕ) :=
  ((Λ q * dco (Xtr T) m * (Real.log m - centre k n q):ℝ):ℂ) *
    L1.kernel w T m k n q

theorem raw_sub_mid (w : Weight) {T : ℝ} (hT : 0 < T) (hTK : 2*w.kappa ≤ T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    rawRow w T k n - midRow w T k n =
      ∑ q ∈ Q T k n, ∑ m ∈ Mrange (Xtr T), localErr w T k n q m := by
  rw [raw_finite w hT hTK hk hn,midRow,tsum_eq_sum (mid_outside w hT hTK hk hn),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold localErr d2
  push_cast
  ring

theorem local_support (w : Weight) (T : ℝ) (k n q m : ℕ)
    (hne : ‖localErr w T k n q m‖ ≠ 0) :
    |T * Real.log ((m:ℝ)*k/(n*q))| ≤ w.kappa := by
  have he : (n:ℝ)*q = (q*n:ℕ) := by push_cast; ring
  rw [he]
  apply w.k_supp
  intro h
  exact hne (by simp only [localErr,L1.kernel,h,mul_zero,norm_zero])

theorem local_bound (w : Weight) {T A : ℝ} (hT : 2 ≤ T)
    (hA : ∀ t, ‖w.k t‖ ≤ A) {k n : ℕ} (hn : 1 ≤ n) (hkT : (k:ℝ) ≤ T)
    (q : ℕ) (hq : q ∈ Q T k n) (m : ℕ) (hm : m ∈ Mrange (Xtr T)) :
    ‖localErr w T k n q m‖ ≤ (15*A*Real.log T^2) * packetLoss T k (n*q:ℝ) m := by
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hL := Real.log_nonneg hT1
  have hd := dco_nonneg (Xtr T) m
  have hd' := (dco_le_log_two_mul (Xtr_pos hT0).le hm).trans (S1Aux.log_two_Xtr_le hT)
  have hΛ : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ' := ArithmeticFunction.vonMangoldt_le_log.trans (q_log hT hn hkT hq)
  have hdΛ : Λ q * dco (Xtr T) m ≤ 5*Real.log T * (3*Real.log T) :=
    mul_le_mul hΛ' hd' hd (by positivity)
  have hs : ((q*n:ℕ):ℝ) = (n:ℝ)*q := by push_cast; ring
  unfold localErr L1.kernel centre packetLoss
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hΛ hd),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : (0:ℝ) ≤ 1/Real.sqrt ((m:ℝ)*k*(q*n:ℕ))),norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0,hs]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hdΛ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA _) hT0.le) (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem move_log (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → (k:ℝ) ≤ T →
      ‖rawRow w T k n - midRow w T k n‖ ≤ C * Real.log T^3 * T^(1/2:ℝ)/n := by
  obtain ⟨A,hA,hb⟩ := k_bound w
  have hw := w.kappa_pos
  refine ⟨30*A*w.kappa*(6+16*w.kappa),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*w.kappa),
    eventually_ge_atTop (Real.exp 1)] with T hT hTK he
  intro k n hk hn hkT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hl := zero_le_one.trans hL
  have hX := Xtr_pos hT0
  have hM (m : ℕ) (hm : m ∈ Mrange (Xtr T)) : 0 < m ∧ (m:ℝ) ≤ 2*Xtr T :=
    ⟨(Finset.mem_Icc.mp hm).1,mem_Mrange_le hX.le hm⟩
  have hq (q : ℕ) (hq : q ∈ Q T k n) := (mem_Q hT0 hq).1
  have hp := packet_label hT0 hw.le hTK hk0 hn0 (by positivity : 0 ≤ 15*A*Real.log T^2)
    (by positivity : 0 ≤ 2*Xtr T) (Q T k n) (Mrange (Xtr T)) (fun q m => ‖localErr w T k n q m‖)
    hq hM (fun q _ m _ => local_support w T k n q m)
    (fun q hc m hm _ => local_bound w hT hb hn hkT q hc m hm)
  rw [raw_sub_mid w hT0 hTK hk hn]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun q _ => norm_sum_le _ _).trans
  apply hp.trans
  have hpow : 1 ≤ T^(1/2:ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have h1 := (harm_Q hT hn hkT hL).trans (le_mul_of_one_le_right
    (by positivity : 0 ≤ 6*Real.log T) hpow)
  have h2 : 8*w.kappa*(2*Xtr T)/T ≤ 16*w.kappa*Real.log T*T^(1/2:ℝ) := by
    rw [← Xtr_div hT0]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans
  exact le_of_eq (by ring)


theorem zero_bound (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → (k:ℝ) ≤ T →
      (n:ℝ) ≤ T → ‖zeroRow w T k n‖ ≤ C * Real.log T^3 * T^(1/2:ℝ)/n := by
  obtain ⟨A,T₁,hI⟩ := norm_Iterm1_zero_le w
  obtain ⟨T₂,hz⟩ := Iterm1_eq_zero w
  refine ⟨1120*|A|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop T₁,eventually_ge_atTop T₂,
    eventually_ge_atTop (Real.exp 1)] with T hT h₁ h₂ he
  intro k n hk hn hkT hnT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hl := zero_le_one.trans hL
  have hX := Xtr_pos hT0
  have hq (q : ℕ) (hq : q ∉ Q T k n) :
      (Λ q:ℂ)*(centre k n q:ℂ)*Iterm1 w T k (q*n) 0=0 := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp
    rw [hz T h₂ k (q*n) hk (outside hn h hq) 0,mul_zero]
  rw [zeroRow,tsum_eq_sum hq]
  have hqbound (q : ℕ) (hq' : q ∈ Q T k n) :
      ‖(Λ q:ℂ)*(centre k n q:ℂ)*Iterm1 w T k (q*n) 0‖ ≤
        280*|A| *Real.log T^3/(k*T) := by
    have hq0 := (mem_Q hT0 hq').1
    have hΛ : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
    have hlog := q_log hT hn hkT hq'
    have hΛ' := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    have hc : |centre k n q| ≤ 7*Real.log T := by
      linarith only [centre_bound hk hn hq0 hkT hnT,hlog]
    have hc' : |centre k n q|+1 ≤ 8*Real.log T := by linarith only [hL,hc]
    have hi := hI T h₁ k (q*n) hk (Nat.mul_pos hq0 hn)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hΛ]
    apply (mul_le_mul (mul_le_mul hΛ' hc (abs_nonneg _) (by positivity))
      (hi.trans (mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
        hc' (by positivity) (by positivity))) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have hcap : 0 ≤ cap T k n := by unfold cap; positivity
  have hc := card_cap (Q T k n) _ hcap (fun q h => mem_Q hT0 h)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hqbound).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← Xtr_div hT0,cap]
  exact le_of_eq (by field_simp; ring)

theorem mid_identity (w : Weight) {T : ℝ} (hT : 1 ≤ T) (hTK : 2*w.kappa ≤ T)
    (hz : ∀ k n : ℕ, 1 ≤ k → 4*(k:ℝ)*Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j=0)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hs : Summable (fun q : ℕ => (Λ q:ℂ)*(centre k n q:ℂ)*nePart w T k n q)) :
    midRow w T k n - zeroRow w T k n - neRow w T k n = linRow w T k n := by
  have hT0 := zero_lt_one.trans_le hT
  have hmid : Summable (fun q => (Λ q:ℂ)*(centre k n q:ℂ)*
      ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*L1.kernel w T m k n q) :=
    summable_of_ne_finset_zero (mid_outside w hT0 hTK hk hn)
  have hzero : Summable (fun q => (Λ q:ℂ)*(centre k n q:ℂ)*Iterm1 w T k (q*n) 0) := by
    apply summable_of_ne_finset_zero (s:=Q T k n)
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp
    rw [hz k (q*n) hk (outside hn h hq) 0,mul_zero]
  unfold midRow zeroRow neRow linRow
  rw [← hmid.tsum_sub hzero,← (hmid.sub hzero).tsum_sub hs]
  refine tsum_congr fun q => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  obtain ⟨hI,hEq⟩ := S1main_inner w hT hk (Nat.mul_pos hq hn)
  have hI' : Summable (fun j : ℤ => if j=0 then 0 else Iterm1 w T k (q*n) j) := by
    exact Lin1Aux.summable_ite_ne_zero hI
  have hL := (tsum_Lterm1 w hT0 hk (Nat.mul_pos hq hn)).1
  have hne : nePart w T k n q =
      (∑' j : ℤ, (if j=0 then 0 else Iterm1 w T k (q*n) j)) -
      (∑' j : ℤ, (if j=0 then 0 else Lterm1 w T k (q*n) j)) := by
    rw [← hI'.tsum_sub hL]
    exact tsum_congr fun j => by split_ifs <;> simp
  simp only [Pi.sub_apply,hne,L1.kernel]
  rw [hEq,hI.tsum_eq_add_tsum_ite 0]
  ring


end Mixed979.Poisson
end
