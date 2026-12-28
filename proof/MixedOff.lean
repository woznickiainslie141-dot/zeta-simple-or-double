import Low90.Third

/- SPDX-License-Identifier: Apache-2.0
   Estimates for the second-derivative trace with arbitrary bounded real rows.
   The argument adapts Kristian Muri Knausgård's STVA217 proof, 25 December 2026,
   https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
   part 21, pole_boundG and gamma_off_boundG. No coprimality, support shape
   or squarefreeness of the coefficients inside these ranges is required. -/

noncomputable section
open BHB BHB.Red ReflectedGamma Complex Filter
open scoped BigOperators Real
namespace Mixed979.Off
set_option maxHeartbeats 1100000

def d2 (T : ℝ) (m : ℕ) := dco (Xtr T) m * Real.log m

def rows (θ h T : ℝ) (b a : ℕ → ℝ) (F : ℕ → ℕ → ℂ) :=
  ∑ k ∈ Krange θ T, ∑ n ∈ Krange h T, ((b k*a n:ℝ):ℂ) * F k n

def poleRow (w : Weight) (T : ℝ) (k n : ℕ) := ∑ m ∈ Mrange (Xtr T), (d2 T m:ℂ)*
  (Hc w (Complex.I/(2*T))/(n:ℂ)+Hc w (-Complex.I/(2*T))/((m:ℂ)*k))

def offRow (w : Weight) (T : ℝ) (k n : ℕ) := ∑ m ∈ Mrange (Xtr T),
  if m*k = n then 0 else
    ((d2 T m/Real.sqrt ((m:ℝ)*k*n):ℝ):ℂ)*Gam w T ((m:ℝ)*k/n)

theorem d2_le {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    |d2 T m| ≤ 9 * Real.log T^2 := by
  have hx := (Xtr_pos (show 0 < T by linarith)).le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hl := (Real.log_le_log hm0 (mem_Mrange_le hx hm)).trans (S1Aux.log_two_Xtr_le hT)
  rw [d2,abs_mul,abs_of_nonneg (dco_nonneg _ _),abs_of_nonneg (Real.log_natCast_nonneg m)]
  exact (mul_le_mul ((dco_le_log (Xtr T) m).trans hl) hl (Real.log_natCast_nonneg _)
    ((Real.log_natCast_nonneg _).trans hl)).trans_eq (by ring)

theorem rows_off_eq (w : Weight) (θ h T : ℝ) (b a : ℕ → ℝ) :
    rows θ h T b a (offRow w T) =
      offSum w T ⌊ymol θ T⌋₊ ⌊2*Xtr T⌋₊ (Krange h T) (fun k m n => b k*d2 T m*a n) := by
  change _ = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ Krange h T,
    if m*k=n then (0:ℂ) else
      (b k*d2 T m*a n / Real.sqrt (((m*k:ℕ):ℝ)*n)) • Gam w T (((m*k:ℕ):ℝ)/n)
  unfold rows offRow
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  split_ifs
  · exact mul_zero _
  · rw [Complex.real_smul,Nat.cast_mul]
    push_cast
    ring

theorem off_bound (w : Weight) {θ h U V : ℝ} (hθ : θ < 1/2) (hh0 : 0 < h) (hh1 : h < 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ b a : ℕ → ℝ,
      (∀ k ∈ Krange θ T, |b k| ≤ U) → (∀ n ∈ Krange h T, |a n| ≤ V) →
      ‖rows θ h T b a (offRow w T)‖ ≤ C*T*Real.log T^2 := by
  obtain ⟨D,hD,hE⟩ := off_sum w
  refine ⟨9*U*V*D*(16+144), by positivity, ?_⟩
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hh1)).eventually_gt_atTop (2*w.kappa)
  have hslow := (isLittleO_log_rpow_atTop (sub_pos.mpr hh1)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales hh1, hpow, hslow, eventually_ge_atTop (2:ℝ)]
    with T hsc hgap hslow hT
  obtain ⟨hL,hMX,hXT,hT₀⟩ := hsc
  let L := Real.log T
  let K := ⌊ymol θ T⌋₊
  let N := ⌊2*Xtr T⌋₊
  let M := ⌊T^h⌋₊
  let q := Krange h T
  have hT₁ : 1 ≤ T := by linarith only [hT]
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have ht : 1 ≤ T^h := Real.one_le_rpow hT₁ hh0.le
  have hMt : (M:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hMT := hMt.trans (hMX.trans hXT)
  have hKT : (K:ℝ) ≤ T := (Nat.floor_le (by unfold ymol; positivity)).trans (by
    unfold ymol
    exact (Real.rpow_le_rpow_of_exponent_le hT₁ (by linarith)).trans_eq (Real.rpow_one T))
  have hmul : T^h*T^(1-h)=T := by rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]
  have hg : w.kappa*(M+1)<T := by
    apply lt_of_le_of_lt (show w.kappa*(M+1) ≤ (T^h)*(2*w.kappa) by
      nlinarith only [mul_le_mul_of_nonneg_left hMt w.kappa_pos.le,mul_le_mul_of_nonneg_left ht w.kappa_pos.le])
    exact (mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hT₀ _)).trans_eq hmul
  have hpq : q ⊆ Finset.Icc 1 M := fun _ hx => hx
  intro b a hb ha
  have hcoef : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ q,
      |b k * d2 T m * a n| ≤ U*(9*L^2)*V := by
    intro k hk m hm n hn
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hb k hk) (d2_le hT hm) (abs_nonneg _) hU)
      (ha n hn) (abs_nonneg _) (by positivity)
  have hsum := hE T (U*(9*L^2)*V) K N M q _ hT (by positivity) hg hpq hcoef
  have hN : (N:ℝ) ≤ 4*T^2 := by
    apply (Nat.floor_le (mul_nonneg (by norm_num) (Xtr_pos hT₀).le)).trans
    have hX : Xtr T ≤ T^2 := by
      rw [Xtr,← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
    nlinarith only [hX,sq_nonneg T]
  have hNs : Real.sqrt N ≤ 2*T := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hN]⟩
  have hroot : Real.sqrt K*Real.sqrt M ≤ T := (mul_le_mul (Real.sqrt_le_sqrt hKT) (Real.sqrt_le_sqrt hMT)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hT₀.le)
  have hf : 8*Real.sqrt K*Real.sqrt N*Real.sqrt M/T ≤ 16*T := by
    rw [div_le_iff₀ hT₀]
    have hz := mul_le_mul hroot hNs (Real.sqrt_nonneg _) hT₀.le
    nlinarith only [hz]
  have hKlog : Real.log K ≤ L := by
    by_cases hk : K=0
    · rw [hk,Nat.cast_zero,Real.log_zero]; exact hL₀.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk) hKT
  have hLt : L ≤ T^(1-h) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hL₀.le,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,L]
      using hslow
  have hn : 18*(2*(M:ℝ))^2/T*(1+Real.log K) ≤ 144*T := by
    have hM2 : (M:ℝ)^2/T ≤ M := (div_le_iff₀ hT₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hMT (Nat.cast_nonneg (α:=ℝ) M)])
    have hML : (M:ℝ)*L ≤ T := (mul_le_mul hMt hLt hL₀.le (Real.rpow_pos_of_pos hT₀ _).le).trans_eq hmul
    calc
      _ = 72*((M:ℝ)^2/T)*(1+Real.log K) := by ring
      _ ≤ 72*M*(2*L) := mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by norm_num))
        (by dsimp [L] at hKlog ⊢; linarith only [hL,hKlog]) (by positivity [Real.log_natCast_nonneg K]) (by positivity)
      _ ≤ _ := by nlinarith only [hML]
  rw [rows_off_eq]
  exact hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add hf hn)
    (by positivity : 0 ≤ U*(9*L^2)*V*D)).trans_eq (by unfold L; ring))

theorem pole_single (w : Weight) {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A)
    (hD : ‖Hc w (Complex.I/(2*T))‖ ≤ A / T ∧ ‖Hc w (-Complex.I/(2*T))‖ ≤ A / T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hnT : (n:ℝ) ≤ T) :
    ‖poleRow w T k n‖ ≤
      (9*Real.log T^2*(A/T)*(⌊2*Xtr T⌋₊ + T*(1+Real.log ⌊2*Xtr T⌋₊)))/n := by
  have hT₀ : 0 < T := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let L := Real.log T
  let N := ⌊2*Xtr T⌋₊
  have hterm : ∀ m ∈ Mrange (Xtr T), ‖(d2 T m : ℂ) * (Hc w (Complex.I/(2*T))/(n:ℂ) +
      Hc w (-Complex.I/(2*T))/((m:ℂ)*k))‖ ≤ 9 * L^2 * ((A/T) * ((1 + T * (1/(m:ℝ))) / n)) := by
    intro m hm
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul (d2_le hT hm) _ (norm_nonneg _) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_div, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have e1 : ‖Hc w (Complex.I/(2*T))‖ / n ≤ A/T * (1/n) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hD.1 hn0.le
    have e2 : ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ A/T * (T * (1/m) / n) := by
      have hmk : (m:ℝ) ≤ m * k := le_mul_of_one_le_right (by linarith only [hm1]) hk1
      calc ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ (A/T) / m :=
            div_le_div₀ (by positivity) hD.2 (by linarith only [hm1]) hmk
        _ ≤ A/T * (T * (1/m) / n) := by
            rw [div_eq_mul_one_div (A/T)]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ hn0]
            calc 1 / (m:ℝ) * n ≤ 1 / m * T := mul_le_mul_of_nonneg_left hnT (by positivity)
              _ = T * (1 / m) := by ring
    exact (add_le_add e1 e2).trans_eq (by ring)
  unfold poleRow
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hterm).trans
  have hsum1 : (∑ _ ∈ Mrange (Xtr T), (1:ℝ)) = N := by simp [Mrange, N]
  have hsum2 : (∑ m ∈ Mrange (Xtr T), 1/(m:ℝ)) ≤ 1 + Real.log N :=
    BHB.Arith.sum_Icc_one_div_le_one_add_log N
  have hre : ∀ m : ℕ, 9 * L^2 * ((A/T) * ((1 + T * (1/(m:ℝ))) / n)) =
      (9 * L^2 * (A/T) / n) * (1 + T * (1/(m:ℝ))) := fun m => by ring
  simp_rw [hre]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
  calc 9 * L^2 * (A/T) / n * (N + T * ∑ m ∈ Mrange (Xtr T), 1/(m:ℝ))
      ≤ 9 * L^2 * (A/T) / n * (N + T * (1 + Real.log N)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum2 hT₀.le))
          (by positivity)
    _ = _ := by unfold N L; ring

theorem rows_le {θ h T U V B : ℝ} (hT : 0 < T) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B)
    {b a : ℕ → ℝ} (hb : ∀ k ∈ Krange θ T, |b k| ≤ U)
    (ha : ∀ n ∈ Krange h T, |a n| ≤ V) (F : ℕ → ℕ → ℂ)
    (hF : ∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, ‖F k n‖ ≤ B/n) :
    ‖rows θ h T b a F‖ ≤ T^θ * U * V * B * (1 + Real.log ⌊T^h⌋₊) := by
  have hl : 0 ≤ 1 + Real.log ⌊T^h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T^h⌋₊]
  have hinner : ∀ k ∈ Krange θ T, ‖∑ n ∈ Krange h T, ((b k*a n:ℝ):ℂ) * F k n‖ ≤
      U*V*B * (1 + Real.log ⌊T^h⌋₊) := by
    intro k hk
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ Krange h T, U*V*B * (1/(n:ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
            exact (mul_le_mul (mul_le_mul (hb k hk) (ha n hn) (abs_nonneg _) hU)
              (hF k hk n hn) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (BHB.Arith.sum_Icc_one_div_le_one_add_log ⌊T^h⌋₊) (by positivity)
  unfold rows
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hinner).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (BD.card_Krange_le hT.le)
    (by positivity : 0 ≤ U*V*B*(1+Real.log ⌊T^h⌋₊))).trans_eq (by ring)

theorem pole_bound (w : Weight) {θ h U V : ℝ} (hθ : θ < 1/2) (hh1 : h < 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ b a : ℕ → ℝ,
      (∀ k ∈ Krange θ T, |b k| ≤ U) → (∀ n ∈ Krange h T, |a n| ≤ V) →
      ‖rows θ h T b a (poleRow w T)‖ ≤ C*T*Real.log T^2 := by
  obtain ⟨Dc, T₀, hD⟩ := norm_Hc_le w
  refine ⟨108 * U * V * |Dc|, by positivity, ?_⟩
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr hθ)).bound zero_lt_one
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales hh1, h₁, h₂, eventually_ge_atTop T₀,
    eventually_ge_atTop (2:ℝ)] with T hsc h₁ h₂ ht hT2
  obtain ⟨hL, _, _, hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith only [hL]
  have hT1 : 1 ≤ T := by linarith only [hT2]
  have hp (a : ℝ) := Real.rpow_pos_of_pos hT₀ a
  have hL₁ : L ≤ T ^ (1/2 - θ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₁
  have hL₂ : L ≤ T ^ (1/2:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₂
  let N := ⌊2 * Xtr T⌋₊
  have hN : (N:ℝ) ≤ 2 * T ^ (3/2:ℝ) := Nat.floor_le (by unfold Xtr; positivity)
  have hNlog : 1 + Real.log N ≤ 4 * L := by
    by_cases hn : N = 0
    · rw [hn, Nat.cast_zero, Real.log_zero]; dsimp [L]; linarith only [hL]
    · have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hN
      rw [Real.log_mul (by norm_num) (hp _).ne', Real.log_rpow hT₀] at hlog
      dsimp [L]; linarith only [hL,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hDc : ‖Hc w (Complex.I / (2 * T))‖ ≤ |Dc| / T ∧ ‖Hc w (-Complex.I / (2 * T))‖ ≤ |Dc| / T := by
    have hd := div_le_div_of_nonneg_right (le_abs_self Dc) hT₀.le
    exact ⟨(hD T ht).1.trans hd, (hD T ht).2.trans hd⟩
  let B := 9 * L^2 * (|Dc| / T) * (N + T * (1 + Real.log N))
  have hB : 0 ≤ B := by
    have : 0 ≤ 1 + Real.log N := by positivity [Real.log_natCast_nonneg N]
    dsimp [B]; positivity
  have ht1 : T^h ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1 hh1.le).trans_eq (Real.rpow_one T)
  have hrow : ∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, ‖poleRow w T k n‖ ≤ B/n :=
    fun k hk n hn => pole_single w hT2 (abs_nonneg _) hDc
      (one_le_of_mem_Krange hk) (one_le_of_mem_Krange hn) ((le_of_mem_Krange hT₀.le hn).trans ht1)
  intro b a hb ha
  apply (rows_le hT₀ hU hV hB hb ha _ hrow).trans
  have hMlog : 1 + Real.log ⌊T^h⌋₊ ≤ 2*L := by
    dsimp [L]
    by_cases hm : ⌊T^h⌋₊ = 0
    · rw [hm,Nat.cast_zero,Real.log_zero]; linarith only [hL]
    have hmT := (Nat.floor_le (hp h).le).trans ht1
    have hm' := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hmT
    linarith only [hm',hL]
  have hB' : B ≤ 54 * |Dc| * L^2 * T ^ (1/2:ℝ) := by
    have h32 : T ^ (3/2:ℝ) = T * T ^ (1/2:ℝ) := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hT₀, Real.rpow_one]
    have hin : (N:ℝ) + T * (1 + Real.log N) ≤ T * (6 * T ^ (1/2:ℝ)) := by
      have := mul_le_mul_of_nonneg_left hNlog hT₀.le
      nlinarith only [hN,h32,this,hL₂,hT₀,mul_le_mul_of_nonneg_left hL₂ hT₀.le]
    dsimp only [B]
    exact (mul_le_mul_of_nonneg_left hin
      (by positivity : 0 ≤ 9 * L^2 * (|Dc| / T))).trans_eq (by field_simp; ring)
  have hpow : T ^ θ * T ^ (1/2:ℝ) * T ^ (1/2 - θ) = T := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, show θ+1/2+(1/2-θ) = 1 by ring, Real.rpow_one]
  calc T^θ * U * V * B * (1 + Real.log ⌊T^h⌋₊)
      ≤ T^θ * U * V * (54 * |Dc| * L^2 * T ^ (1/2:ℝ)) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB' (by positivity)) hMlog
          (by positivity [Real.log_natCast_nonneg ⌊T^h⌋₊]) (by positivity)
    _ = (108 * U * V * |Dc| * L^2 * (T^θ * T ^ (1/2:ℝ))) * L := by ring
    _ ≤ (108 * U * V * |Dc| * L^2 * (T^θ * T ^ (1/2:ℝ))) * T ^ (1/2 - θ) :=
        mul_le_mul_of_nonneg_left hL₁ (by positivity)
    _ = _ := by rw [mul_assoc (108 * U * V * |Dc| * L^2), hpow]; unfold L; ring

theorem bound (w : BHB.Weight) {θ h M N : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1/2)
    (hh0 : 0 < h) (hh1 : h < 1) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ b a : ℕ → ℝ,
      (∀ k ∈ Krange θ T, |b k| ≤ N) → (∀ n ∈ Krange h T, |a n| ≤ M) →
      ‖rows θ h T b a (fun k n => poleRow w T k n + offRow w T k n)‖ ≤ C*T*Real.log T^2 := by
  clear hθ0
  obtain ⟨C,hC,hp⟩ := pole_bound w hθ1 hh1 hN hM
  obtain ⟨D,hD,hg⟩ := off_bound w hθ1 hh0 hh1 hN hM
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hp,hg] with T h₁ h₂
  intro b a hb ha
  simp only [rows,mul_add,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ b a hb ha) (h₂ b a hb ha)).trans_eq (by ring))

#print axioms bound
end Mixed979.Off
end
