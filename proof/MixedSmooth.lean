/-
SPDX-License-Identifier: Apache-2.0
Uniform cubic smoothing by Abel transfer. Uses PrincipalSmoothing.smooth_abel
and the derivative-envelope argument from Kristian Muri Knausgård, STVA217,
b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b, Src_ReflectedLog.
-/
import MixedArithmetic
import Low90.Second

noncomputable section
namespace Mixed979.Smooth
open BHB BHB.MT BHB.Arith MeasureTheory PrincipalSmoothing ReflectedPrincipal
open scoped BigOperators Real
set_option maxHeartbeats 700000

private theorem add_decay {f g : ℝ → ℝ}
    (hf : ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C/(1+x)^K)
    (hg : ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |g x| ≤ C/(1+x)^K) :
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x+g x| ≤ C/(1+x)^K := by
  intro K
  obtain ⟨A,hA⟩ := hf K
  obtain ⟨B,hB⟩ := hg K
  refine ⟨A+B,fun x hx => ?_⟩
  rw [add_div]
  exact (abs_add_le ..).trans (add_le_add (hA x hx) (hB x hx))

private theorem mellin_add {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G) (x : ℝ) :
    (∫ t : ℝ, F t * Complex.exp (Complex.I*t*Real.log x)) +
    (∫ t : ℝ, G t * Complex.exp (Complex.I*t*Real.log x)) =
    ∫ t : ℝ, (F t + G t) * Complex.exp (Complex.I*t*Real.log x) := by
  have hi (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable fun t : ℝ => f t * Complex.exp (Complex.I*t*Real.log x) := by
    refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul
      (show Continuous fun t : ℝ => Complex.exp (Complex.I*t*Real.log x)
        by fun_prop).aestronglyMeasurable) ?_
    filter_upwards with t
    simp [norm_mul,Complex.norm_exp]
  simp_rw [add_mul]
  exact (integral_add (hi F hF) (hi G hG)).symm

private theorem adm_add {F G : ℝ → ℝ} (hF : Adm F) (hG : Adm G) :
    Adm (fun u => F u + G u) := by
  refine ⟨by simp [hF.zero,hG.zero],add_decay hF.decay hG.decay,?_,?_,?_⟩
  · obtain ⟨f,hf,hfc,hfd⟩ := hF.deriv
    obtain ⟨g,hg,hgc,hgd⟩ := hG.deriv
    exact ⟨fun u => f u+g u,fun u => (hf u).add (hg u),hfc.add hgc,add_decay hfd hgd⟩
  · obtain ⟨f,hf,hf'⟩ := hF.mellin0
    obtain ⟨g,hg,hg'⟩ := hG.mellin0
    refine ⟨fun u => f u+g u,hf.add hg,fun x hx => ?_⟩
    rw [Complex.ofReal_add,hf' x hx,hg' x hx,mellin_add hf hg]
  · obtain ⟨f,hf,hf'⟩ := hF.mellin2
    obtain ⟨g,hg,hg'⟩ := hG.mellin2
    refine ⟨fun u => f u+g u,hf.add hg,fun x hx => ?_⟩
    rw [mul_add,Complex.ofReal_add,hf' x hx,hg' x hx,mellin_add hf hg]

theorem adm_sym (w : Weight) : Adm (Hsym w.h) := by
  simpa only [Hsym,hside,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul] using!
    adm_add (adm_hside w (s:=1) (Or.inl rfl)) (adm_hside w (s:= -1) (Or.inr rfl))

def envelope (H : ℝ → ℝ) (t : ℝ) := |deriv H t| * (1+t)^2
def variation (H : ℝ → ℝ) := ∫ t in Set.Ioi 0, envelope H t
def basis (H : ℝ → ℝ) (k : ℕ) (t : ℝ) := -deriv H t * t * Real.log t ^ k
def moment (H : ℝ → ℝ) (k : ℕ) := ∫ t in Set.Ioi 0, basis H k t

theorem envelope_integrable {H : ℝ → ℝ} (hH : Adm H) :
    IntegrableOn (envelope H) (Set.Ioi 0) := by
  obtain ⟨D,hd,hD,hdec⟩ := hH.deriv
  have he : deriv H=D := funext fun x => (hd x).deriv
  unfold envelope
  rw [he]
  obtain ⟨C,hC⟩ := hdec 4
  have hi := (BHB.MT.SM1.integrableOn_inv_pow 0).const_mul C
  apply Integrable.mono' hi (hD.abs.mul ((continuous_const.add continuous_id).pow 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht₀ : 0 < t := ht
  change ‖|D t| * (1+t)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hC t ht₀.le) (sq_nonneg _)).trans_eq (by
    norm_num; field_simp [show (1+t) ≠ 0 by linarith])


theorem log_power {k : ℕ} (hk : k ≤ 3) {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    |Real.log x|^k ≤ (1+(3/δ)^3)*x^δ := by
  have hx0 := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  rw [abs_of_nonneg hlog]
  have h : Real.log x^k ≤ 1+Real.log x^3 := by
    rcases le_total (Real.log x) 1 with h | h
    · exact (pow_le_one₀ hlog h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)
  have h₁ := Real.log_le_rpow_div hx0.le (show 0 < δ/3 by positivity)
  have h₂ : x^(δ/3:ℝ)/(δ/3) = 3/δ*x^(δ/3:ℝ) := by field_simp
  rw [h₂] at h₁
  have h₃ := pow_le_pow_left₀ hlog h₁ 3
  have he : (x^(δ/3:ℝ))^3=x^δ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  rw [mul_pow,he] at h₃
  linarith only [h,h₃,Real.one_le_rpow hx hδ.le]

theorem small_log_power {k : ℕ} (hk : k ≤ 3) {δ x : ℝ} (hδ : 0 < δ)
    (hx0 : 0 < x) (hx : x ≤ 1) :
    x*|Real.log x|^k ≤ (1+(3/δ)^3)*x^(1-δ:ℝ) := by
  have h := log_power hk hδ ((one_le_inv₀ hx0).mpr hx)
  rw [Real.log_inv,abs_neg,Real.inv_rpow hx0.le,← Real.rpow_neg hx0.le] at h
  apply (mul_le_mul_of_nonneg_left h hx0.le).trans_eq
  rw [sub_eq_add_neg,Real.rpow_add hx0,Real.rpow_one]
  ring

theorem basis_integrable {H : ℝ → ℝ} (hH : Adm H) {k : ℕ} (hk : k ≤ 3) :
    IntegrableOn (basis H k) (Set.Ioi 0) := by
  obtain ⟨D,hd,hD,_⟩ := hH.deriv
  have he : deriv H=D := funext fun x => (hd x).deriv
  have hm : Measurable (basis H k) := by
    unfold basis
    rw [he]
    exact ((hD.measurable.neg.mul measurable_id).mul (Real.measurable_log.pow_const k))
  refine Integrable.mono' ((envelope_integrable hH).const_mul 28)
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht0 : 0 < t := ht
  have h : t*|Real.log t|^k ≤ 28*(1+t)^2 := by
    rcases le_total t 1 with hu | hu
    · have h := small_log_power hk (δ:=1) (by norm_num) ht0 hu
      norm_num at h
      nlinarith only [h,ht0,sq_nonneg t]
    · have h := log_power hk (δ:=1) zero_lt_one hu
      norm_num at h
      nlinarith only [ht0,mul_le_mul_of_nonneg_left h ht0.le]
  unfold basis envelope
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos ht0,abs_pow]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (deriv H t))]


theorem abel_error {H : ℝ → ℝ} (hH : Adm H) {f : ℕ → ℝ} (hf0 : f 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n : ℕ, |f n| ≤ C*(1+n)^2)
    {Y : ℝ} (hY : 0 < Y) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0))
    {E : ℝ} (hE : ∀ t : ℝ, 0 < t →
      |(-deriv H t)*partialSum f (Y*t) - g t| ≤ E * envelope H t) :
    |(∑' n : ℕ, H (n/Y)*f n) - (∫ t in Set.Ioi 0, g t)| ≤ E * variation H := by
  let A := fun t : ℝ => -deriv H t * partialSum f (Y*t)
  obtain ⟨D,hd,hD,_⟩ := hH.deriv
  have he : deriv H=D := funext fun x => (hd x).deriv
  have hpart : Measurable (partialSum f) :=
    (measurable_of_countable (f:=fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N, f n)).comp Nat.measurable_floor
  have hm : Measurable A := by
    unfold A
    rw [he]
    exact hD.measurable.neg.mul (hpart.comp (measurable_const.mul measurable_id))
  have hb : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖A t - g t‖ ≤ E * envelope H t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [Real.norm_eq_abs]
    exact hE t ht
  have hi := (envelope_integrable hH).const_mul E
  have hsub : IntegrableOn (fun t => A t - g t) (Set.Ioi 0) :=
    Integrable.mono' hi (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have hA : IntegrableOn A (Set.Ioi 0) := by
    refine Integrable.congr (hsub.add hg) (Filter.Eventually.of_forall fun t => ?_)
    exact sub_add_cancel (A t) (g t)
  have hsum : (∑' n : ℕ, H (n/Y)*f n) = ∫ t in Set.Ioi 0, A t := by
    rw [smooth_abel hH f hf0 hC hf hY]
    unfold A
    simp_rw [neg_mul,integral_neg]
  rw [hsum,← integral_sub hA hg]
  simpa only [Real.norm_eq_abs,integral_const_mul,variation]
    using norm_integral_le_of_norm_le hi hb

def unitSeq (n : ℕ) : ℝ := if n = 0 then 0 else 1

theorem moment_zero (w : Weight) : moment (Hsym w.h) 0 = w.kap1 := by
  let H := Hsym w.h
  have hH : Adm H := adm_sym w
  have hpart (u : ℝ) : partialSum unitSeq u = ⌊u⌋₊ := by
    calc
      _ = ∑ _n ∈ below u, (1:ℝ) := by
        refine Finset.sum_congr rfl fun n hn => if_neg (Finset.mem_Ioc.mp hn).1.ne'
      _ = _ := by simp [below]
  have hf (n : ℕ) : |unitSeq n| ≤ 1*(1+n)^2 := by
    unfold unitSeq
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_one,one_mul]
      exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))
  obtain ⟨C,hC⟩ := LowBand.smooth_one w
  have hbound (Y : ℝ) (hY : 1 ≤ Y) :
      |moment H 0-w.kap1| *Y ≤ variation H + C := by
    have hY0 := zero_lt_one.trans_le hY
    have he (t : ℝ) (ht : 0 < t) :
        |(-deriv H t)*partialSum unitSeq (Y*t) - Y*basis H 0 t| ≤ 1 * envelope H t := by
      rw [hpart,basis,envelope,pow_zero,mul_one,one_mul,
        show -deriv H t*(⌊Y*t⌋₊:ℝ) - Y*(-deriv H t*t) =
          -deriv H t*((⌊Y*t⌋₊:ℝ)-Y*t) by ring,abs_mul,abs_neg]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
      nlinarith only [Nat.lt_floor_add_one (Y*t),ht,sq_nonneg t]
    have ha := abel_error hH (f:=unitSeq) (by simp [unitSeq]) zero_le_one hf hY0
      ((basis_integrable hH (k:=0) (by norm_num)).const_mul Y) he
    have h1 (n : ℕ) : H (n/Y)*unitSeq n = H (n/Y) := by
      by_cases hn : n=0
      · simp [hn,hH.zero]
      · simp [unitSeq,hn]
    rw [tsum_congr h1,integral_const_mul,one_mul] at ha
    have hb : |(∑' n : ℕ, H (n/Y)) - w.kap1*Y| ≤ C := (hC Y hY).2
    rw [← abs_of_pos hY0,← abs_mul,sub_mul,mul_comm (moment H 0)]
    apply (abs_sub_le _ (∑' n : ℕ, H (n/Y)) _).trans
    rw [abs_sub_comm]
    exact add_le_add ha hb
  by_contra hne
  have hpos : 0 < |moment H 0-w.kap1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let Y := max 1 ((variation H+C)/|moment H 0-w.kap1|+1)
  have hY : (variation H+C)/|moment H 0-w.kap1| < Y :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact (not_lt_of_ge (hbound Y (le_max_left _ _))) ((div_lt_iff₀' hpos).mp hY)



def cubic (a b c u : ℝ) := u^3/3+a*u^2+b*u+c

theorem extend_prefix {a b c D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (h : ∀ x : ℝ, 1 ≤ x →
      |partialSum (kap 2) x-x*cubic a b c (Real.log x)| ≤ D*x^(1-δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x →
      |partialSum (kap 2) x-x*cubic a b c (Real.log x)| ≤ K*x^(1-δ) := by
  let B := 1+(3/δ)^3
  let K := D+(1+|a|+|b|+|c|)*B
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨K,by unfold K; positivity,fun x hx => ?_⟩
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (h x hx1).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have h0 : partialSum (kap 2) x = 0 := by
    simp [partialSum,below,Nat.floor_eq_zero.mpr hx1]
  have he : x*cubic a b c (Real.log x) =
      x*(Real.log x)^3/3+a*(x*(Real.log x)^2)+b*(x*(Real.log x)^1)+c*(x*(Real.log x)^0) := by
    unfold cubic; ring
  rw [h0,zero_sub,abs_neg,he]
  have ha (k : ℕ) (hk : k ≤ 3) :
      |x*Real.log x^k| ≤ B*x^(1-δ) := by
    rw [abs_mul,abs_of_pos hx,abs_pow]
    exact small_log_power hk hδ hx hx1.le
  have hb : |x*Real.log x^3/3| ≤ B*x^(1-δ) := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [ha 3 le_rfl,abs_nonneg (x*Real.log x^3)]
  have hc (z : ℝ) (k : ℕ) (hk : k ≤ 3) :
      |z*(x*Real.log x^k)| ≤ |z| *(B*x^(1-δ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha k hk) (abs_nonneg _)
  apply (abs_add_le ..).trans
  refine (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add hb (hc a 2 (by decide)))) (hc b 1 (by decide)))) (hc c 0 (by decide))).trans ?_
  unfold K
  linarith only [mul_nonneg hD.le (Real.rpow_nonneg hx.le (1-δ))]

def mainTerm (H : ℝ → ℝ) (a b c Y t : ℝ) :=
    (Y*cubic a b c (Real.log Y))*basis H 0 t +
    (Y*((Real.log Y)^2+2*a*Real.log Y+b))*basis H 1 t +
    (Y*(Real.log Y+a))*basis H 2 t + (Y/3)*basis H 3 t

theorem mainTerm_eq {H : ℝ → ℝ} (a b c : ℝ) {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    mainTerm H a b c Y t = -deriv H t * (Y*t*cubic a b c (Real.log (Y*t))) := by
  unfold mainTerm basis cubic
  rw [Real.log_mul hY.ne' ht.ne']
  ring

theorem mainTerm_integrable {H : ℝ → ℝ} (hH : Adm H) (a b c Y : ℝ) :
    IntegrableOn (mainTerm H a b c Y) (Set.Ioi 0) := by
  have i {k : ℕ} (hk : k ≤ 3) := basis_integrable hH hk
  exact ((((i (k:=0) (by decide)).const_mul _).add ((i (k:=1) (by decide)).const_mul _)).add
    ((i (k:=2) (by decide)).const_mul _)).add ((i (k:=3) (by decide)).const_mul _)

theorem mainTerm_integral {H : ℝ → ℝ} (hH : Adm H) (a b c Y : ℝ) :
    (∫ t in Set.Ioi 0, mainTerm H a b c Y t) =
      Y*cubic a b c (Real.log Y)*moment H 0 +
      Y*((Real.log Y)^2+2*a*Real.log Y+b)*moment H 1 +
      Y*(Real.log Y+a)*moment H 2 + (Y/3)*moment H 3 := by
  have h₀ := (basis_integrable hH (k:=0) (by decide)).const_mul (Y*cubic a b c (Real.log Y))
  have h₁ := (basis_integrable hH (k:=1) (by decide)).const_mul (Y*((Real.log Y)^2+2*a*Real.log Y+b))
  have h₂ := (basis_integrable hH (k:=2) (by decide)).const_mul (Y*(Real.log Y+a))
  have h₃ := (basis_integrable hH (k:=3) (by decide)).const_mul (Y/3)
  unfold mainTerm moment
  have h01 : Integrable (fun x => Y * cubic a b c (Real.log Y) * basis H 0 x +
      Y * (Real.log Y ^ 2 + 2 * a * Real.log Y + b) * basis H 1 x)
      (volume.restrict (Set.Ioi 0)) := h₀.add h₁
  have h012 : Integrable (fun x => Y * cubic a b c (Real.log Y) * basis H 0 x +
      Y * (Real.log Y ^ 2 + 2 * a * Real.log Y + b) * basis H 1 x +
      Y * (Real.log Y + a) * basis H 2 x)
      (volume.restrict (Set.Ioi 0)) := h01.add h₂
  rw [integral_add h012 h₃,integral_add h01 h₂,integral_add h₀ h₁]
  simp_rw [integral_const_mul]


theorem kap3_growth (m : ℕ) : |kap 2 m| ≤ 28*(1+m)^2 := by
  rw [abs_of_nonneg (kap_nonneg 2 m)]
  apply (kap_le 2 m).trans
  by_cases hm : m = 0
  · norm_num [hm]
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := log_power (k:=3) (by decide) (δ:=1) zero_lt_one h1
  rw [abs_of_nonneg (Real.log_nonneg h1)] at h
  norm_num at h
  change Real.log m ^ 3 ≤ _
  nlinarith only [h,h1,sq_nonneg (m:ℝ)]

theorem summable_kap3 {H : ℝ → ℝ} (hH : Adm H) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun n : ℕ => kap 2 n * H (n/Y)) := by
  obtain ⟨A,hA,hA'⟩ := scaled_decay hY (hH.decay 4)
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hg : Summable (fun n : ℕ => A*28/(1+(n:ℝ))^2) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ),mul_one_div] using hs.mul_left (A*28)
  apply Summable.of_norm_bounded hg
  intro n
  rw [Real.norm_eq_abs,mul_comm]
  exact decay_product (j:=2) (by positivity) hA (hA' n (by positivity)) (kap3_growth n)

theorem transfer {a b c K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ x : ℝ, 0 < x →
      |partialSum (kap 2) x-x*cubic a b c (Real.log x)| ≤ K*x^(1-δ))
    {H : ℝ → ℝ} (hH : Adm H) {Y : ℝ} (hY : 0 < Y) :
    |(∑' m : ℕ, kap 2 m * H (m/Y)) - (∫ t in Set.Ioi 0, mainTerm H a b c Y t)| ≤
      K * variation H * Y^(1-δ) := by
  have he (t : ℝ) (ht : 0 < t) :
      |(-deriv H t)*partialSum (kap 2) (Y*t) - mainTerm H a b c Y t| ≤
        (K * Y^(1-δ))*envelope H t := by
    rw [mainTerm_eq a b c hY ht,← mul_sub,abs_mul,abs_neg]
    have ht' : t^(1-δ) ≤ (1+t)^2 := by
      rcases le_total t 1 with h | h
      · exact (Real.rpow_le_one ht.le h (sub_nonneg.mpr hδ')).trans
          (one_le_pow₀ (le_add_of_nonneg_right ht.le))
      · apply (Real.rpow_le_rpow_of_exponent_le h
          (show 1-δ ≤ (1:ℝ) by linarith only [hδ])).trans
        rw [Real.rpow_one]
        nlinarith only [ht,sq_nonneg t]
    have h' := h (Y*t) (by positivity)
    rw [Real.mul_rpow hY.le ht.le,← mul_assoc] at h'
    exact (mul_le_mul_of_nonneg_left (h'.trans
      (mul_le_mul_of_nonneg_left ht' (by positivity))) (abs_nonneg _)).trans_eq
        (by unfold envelope; ring)
  have hsum := abel_error hH (f:=kap 2) (by simp [kap]) (by norm_num : (0:ℝ) ≤ 28)
    kap3_growth hY (mainTerm_integrable hH a b c Y) he
  rw [tsum_congr (fun m : ℕ => mul_comm (kap 2 m) (H (m/Y)))]
  exact hsum.trans_eq (by ring)

theorem smooth_kap3_of_prefix {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {a b c D : ℝ} (hD : 0 < D) (h : ∀ x : ℝ, 1 ≤ x →
      |partialSum (kap 2) x-x*((Real.log x)^3/3+a*(Real.log x)^2+b*Real.log x+c)| ≤ D*x^(1-δ))
    (w : BHB.Weight) :
    ∃ A B C E : ℝ, 0 ≤ E ∧ ∀ Y : ℝ, 0 < Y →
      Summable (fun m : ℕ => kap 2 m * Hsym w.h (m/Y)) ∧
      |(∑' m : ℕ, kap 2 m * Hsym w.h (m/Y)) - w.kap1*Y*cubic A B C (Real.log Y)| ≤
        E*Y^(1-δ) := by
  obtain ⟨K,hK,hK'⟩ := extend_prefix (a:=a) (b:=b) (c:=c) hD hδ h
  let H := Hsym w.h
  have hH : Adm H := adm_sym w
  let i := moment H
  have hi : i 0=w.kap1 := moment_zero w
  have hkap := BHB.Final.one_le_kap1 w.toHeightWeight
  have hn : w.kap1 ≠ 0 := by linarith only [hkap]
  have hv : 0 ≤ variation H := setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine ⟨a+i 1/w.kap1,b+(2*a*i 1+i 2)/w.kap1,c+(b*i 1+a*i 2+i 3/3)/w.kap1,
    K*variation H,by positivity,fun Y hY => ⟨summable_kap3 hH hY,?_⟩⟩
  have he := transfer hK hδ hδ' hK' hH hY
  rw [mainTerm_integral hH] at he
  have h₀ : moment H 0=w.kap1 := hi
  rw [h₀] at he
  apply le_trans _ he
  exact le_of_eq (by congr 2; unfold i cubic; field_simp; ring)

end Mixed979.Smooth
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform valuation correction including repeated prime powers. The interchange
argument adapts the first valuation moment by Kristian Muri Knausgård,
STVA217, b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b, LowBand.smooth_val.
-/

noncomputable section
namespace Mixed979.Valuation
open BHB BHB.MT
open scoped BigOperators Real
set_option maxHeartbeats 700000

def coeff (a : ℕ) : ℝ := 2*a+1
def geo (r : ℝ) := 2*(r/(1-r)^2)+(1-r)⁻¹
def offset (q : ℕ) : ℝ := q*(q+1:ℝ)/((q:ℝ)-1)^2

theorem coeff_nonneg (a : ℕ) : 0 ≤ coeff a := by unfold coeff; positivity

theorem coeff_sum (k : ℕ) :
    ∑ a ∈ Finset.range (k+1), coeff a = ((k:ℝ)+1)^2 := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,coeff]
    push_cast
    ring

theorem geo_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun a : ℕ => coeff a * r^a) (geo r) := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (r:=r)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  have h₂ := hasSum_geometric_of_lt_one hr hr'
  have hEq : (fun a : ℕ => coeff a * r^a) = fun a : ℕ => 2*(a*r^a)+r^a := by
    funext a
    unfold coeff
    ring
  rw [hEq]
  exact (h₁.mul_left 2).add h₂

theorem offset_sum {q : ℕ} (hq : q.Prime) :
    HasSum (fun a : ℕ => coeff a * (1/(q:ℝ))^a) (offset q) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ) < q := by linarith only [hq2]
  have hr : (1:ℝ)/q < 1 := by rw [div_lt_one hq0]; linarith only [hq2]
  have he : offset q = geo (1/q) := by
    unfold offset geo
    rw [show (1:ℝ)-1/q=(q-1)/q by field_simp]
    field_simp [show (q:ℝ)-1 ≠ 0 by linarith]
    ring
  rw [he]
  exact geo_sum (by positivity) hr

theorem offset_error {q : ℕ} (hq : q.Prime) :
    |offset q - 1| ≤ 12/(q:ℝ) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ) < q := by linarith only [hq2]
  have hq1 : 0 < (q:ℝ)-1 := by linarith only [hq2]
  unfold offset
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith only [hq2,sq_nonneg ((q:ℝ)-2)]

private theorem err_ratio {q : ℕ} (hq : q.Prime) {Y : ℝ} (hY : 0 < Y) (a : ℕ) :
    min ((q:ℝ)^a * (1/Y)) (1/((q:ℝ)^a * (1/Y))) ≤
      Real.sqrt Y * (3/4:ℝ)^a := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ) < q := by linarith only [hq2]
  let u := (q:ℝ)^a * (1/Y)
  have hu : 0 < u := by unfold u; positivity
  have h : min u (1/u) ≤ Real.sqrt (1/u) := by
    rcases le_total u 1 with h | h
    · exact (min_le_left _ _).trans (h.trans (Real.one_le_sqrt.mpr
        ((one_le_div hu).mpr h)))
    · have hi := (div_le_one hu).mpr h
      have h0 : 0 ≤ 1/u := by positivity
      apply le_trans (min_le_right _ _)
      rw [Real.le_sqrt h0 h0]
      exact pow_le_of_le_one h0 hi (by decide)
  have h' : 1/u = Y/(q:ℝ)^a := by unfold u; field_simp
  have hs : Real.sqrt ((q:ℝ)^a) = (Real.sqrt q)^a := by
    calc
      _ = Real.sqrt (((Real.sqrt q)^a)^2) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq0.le]
      _ = _ := Real.sqrt_sq (by positivity)
  change min u (1/u) ≤ _
  rw [h']
  rw [h',Real.sqrt_div hY.le,hs] at h
  have hq' : (1:ℝ)/Real.sqrt q ≤ 3/4 := by
    have hs : (4/3:ℝ) ≤ Real.sqrt q := by
      rw [Real.le_sqrt (by norm_num) hq0.le]; linarith only [hq2]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  exact h.trans (by
    have hi : (1 / Real.sqrt q)^a = 1 / ((Real.sqrt q)^a) := by rw [div_pow,one_pow]
    rw [div_eq_mul_one_div,← hi]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' a) (by positivity))


theorem smooth_val2 (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y → ∀ q : ℕ, q.Prime →
    Summable (fun j : ℕ => ((padicValNat q j:ℝ)+1)^2 * Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, ((padicValNat q j:ℝ)+1)^2 * Hsym w.h (j / Y) -
      w.kap1 * Y * offset q| ≤ C * Real.sqrt Y := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  have hC := hC₀.nonneg
  have hg3 := geo_sum (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have hG : 0 ≤ geo (3/4) := by unfold geo; norm_num
  refine ⟨3*C₀*geo (3/4),by positivity,fun Y hY q hq => ?_⟩
  have hu : (0:ℝ) < 1/Y := by positivity
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have : Fact q.Prime := ⟨hq⟩
  let H := Hsym w.h
  let g (a j : ℕ) := if q^a ∣ j then coeff a * H (j*(1/Y)) else 0
  let F (a : ℕ) := coeff a * ∑' i : ℕ, H (i*((q:ℝ)^a*(1/Y)))
  let M (a : ℕ) := w.kap1 * Y * (coeff a * (1/(q:ℝ))^a)
  have hg0 : ∀ a j, 0 ≤ g a j := by
    intro a j
    unfold g
    split_ifs
    · exact mul_nonneg (coeff_nonneg _) (add_nonneg (w.h_nonneg _) (w.h_nonneg _))
    · exact le_rfl
  have hrow (a : ℕ) : Summable (g a) ∧ ∑' j, g a j = F a := by
    have h := BHB.MT.SM1.tsum_dvd hC₀ hu (e := q^a) (Nat.one_le_pow _ _ hq.pos) (coeff a)
    refine ⟨h.1,?_⟩
    ·
      unfold F g H
      rw [h.2]
      push_cast
      rfl
  have hcol (j : ℕ) : HasSum (fun a => g a j) (((padicValNat q j:ℝ)+1)^2 * H (j/Y)) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp [g,H,Hsym_zero]
    · have hj0 := hpos.ne'
      have hsupp : ∀ a ∉ Finset.range (padicValNat q j+1), g a j = 0 := by
        intro a ha
        simp only [Finset.mem_range,not_lt] at ha
        unfold g
        rw [if_neg]
        rw [padicValNat_dvd_iff_le hj0]
        omega
      have hin : ∀ a ∈ Finset.range (padicValNat q j+1), g a j = coeff a * H (j/Y) := by
        intro a ha
        simp only [Finset.mem_range] at ha
        unfold g
        rw [if_pos ((padicValNat_dvd_iff_le hj0).2 (by omega)),mul_one_div]
      have h : HasSum (fun a => g a j) (∑ a ∈ Finset.range (padicValNat q j+1), g a j) :=
        hasSum_sum_of_ne_finset_zero hsupp
      rw [Finset.sum_congr rfl hin,← Finset.sum_mul,coeff_sum] at h
      exact h
  have hRa (a : ℕ) :
      |F a-M a| ≤ 3*C₀*Real.sqrt Y*(coeff a*(3/4:ℝ)^a) := by
    have hu' : 0 < (q:ℝ)^a*(1/Y) := by positivity
    have h := BHB.MT.SM1.smooth_sum_three hC₀ hu'
    rw [BHB.MT.kapF_Hsym] at h
    have he : F a-M a =
        coeff a * ((∑' i : ℕ, H (i*((q:ℝ)^a*(1/Y))))-w.kap1/((q:ℝ)^a*(1/Y))) := by
      unfold F M
      rw [one_div_pow,mul_sub,sub_right_inj]
      field_simp
    rw [he,abs_mul,abs_of_nonneg (coeff_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left (err_ratio hq hY a) (by positivity)))
      (coeff_nonneg _)).trans_eq (by ring)


  have hM : HasSum M (w.kap1 * Y * offset q) := (offset_sum hq).mul_left _
  have hG' := hg3.mul_left (3*C₀*Real.sqrt Y)
  have hD : Summable (fun a => F a - M a) :=
    Summable.of_norm_bounded hG'.summable (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
  have hR : Summable F := (hD.add hM.summable).congr (fun a => by ring)
  have hU : Summable (Function.uncurry g) := by
    show Summable (fun p : ℕ × ℕ => g p.1 p.2)
    rw [summable_prod_of_nonneg (fun p => hg0 p.1 p.2)]
    exact ⟨fun a => (hrow a).1,hR.congr (fun a => ((hrow a).2).symm)⟩
  have hswap := hU.tsum_comm' (fun a => (hrow a).1) (fun j => (hcol j).summable)
  have hval : (∑' j : ℕ, ((padicValNat q j : ℝ)+1)^2 * H (j/Y)) = ∑' a : ℕ, F a := by
    calc
      _ = ∑' j : ℕ, ∑' a : ℕ, g a j := tsum_congr (fun j => (hcol j).tsum_eq.symm)
      _ = ∑' a : ℕ, ∑' j : ℕ, g a j := hswap
      _ = ∑' a : ℕ, F a := tsum_congr (fun a => (hrow a).2)
  constructor
  · have hU' : Summable (Function.uncurry g ∘ Prod.swap) := hU.comp_injective Prod.swap_injective
    have hU'' : Summable (fun p : ℕ × ℕ => g p.2 p.1) := hU'
    exact hU''.prod.congr (fun j => (hcol j).tsum_eq)
  · change |(∑' j : ℕ, ((padicValNat q j : ℝ)+1)^2 * H (j/Y)) - _| ≤ _
    rw [hval,← hM.tsum_eq,← hR.tsum_sub hM.summable]
    have hb : ‖∑' a, (F a - M a)‖ ≤ 3*C₀*Real.sqrt Y*geo (3/4) := tsum_of_norm_bounded hG' (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans_eq (by ring)

end Mixed979.Valuation
end
