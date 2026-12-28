import MixedPoisson
import MixedBands
import MixedTruncCore

/-
SPDX-License-Identifier: Apache-2.0
Critical-line truncation in the discrete average. The second derivative
fits the same integrable envelope as in Knausgård STVA217,
ReflectedDerivative.perturbation.
-/

noncomputable section
open BHB BHB.Red Distinct67 Filter Complex
open scoped BigOperators Real
namespace Mixed979.Zero
set_option maxHeartbeats 800000

theorem envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
      ‖deriv (deriv riemannZeta) (critical t) - D2tr (Xtr T) (critical t)‖ ≤
        C * S2DAux.Dfn T t := by
  obtain ⟨C,hC,h⟩ := norm_sub_D2tr_low
  refine ⟨C+2048,by positivity,fun T hT t => ?_⟩
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hu : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg _)
  have hU := S2DAux.ind_nonneg T t
  have hD : 0 ≤ S2DAux.Dfn T t := by unfold S2DAux.Dfn; positivity
  rcases le_or_gt |t| (T^(5/4:ℝ)) with ht | ht
  · apply (h T hT t ht).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2048)) hD)
    rw [S2DAux.Dfn,ite_eq_right ht.not_gt,mul_zero,add_zero,mul_add,
      ← mul_div_assoc,← mul_div_assoc,add_comm (C / T^8)]
    exact add_le_add
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((pow_one T).symm.le.trans
        (pow_le_pow_right₀ hT1 (by decide : 1 ≤ 2))) hC) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hu (by decide : 4 ≤ 5))))
      ((div_le_div_of_nonneg_right (le_mul_of_one_le_right hC hu) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hT1 (by decide : 3 ≤ 8))))
  · apply (norm_sub_D2tr_high hT1 ht.le).trans
    have h1 : 1+|t| ≤ (1+|t|)^4 := by
      simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 4)
    apply mul_le_mul (le_add_of_nonneg_left hC) _ (by positivity) (by positivity)
    rw [S2DAux.Dfn,ite_eq_left ht,mul_one]
    exact h1.trans (le_add_of_nonneg_left (by positivity))

theorem perturbation (hRH : RiemannHypothesis) (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M : ℝ}, 2 ≤ T → 0 ≤ M → ∀ V : ℂ → ℂ,
      (∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ M) →
      ‖zsum w.h T (fun s => (deriv (deriv riemannZeta) s - D2tr (Xtr T) s)*V s)‖ ≤ C*M := by
  obtain ⟨A,hA,ha⟩ := envelope
  obtain ⟨Z,hz⟩ := S2DAux.zero_sum_Dfn w
  refine ⟨A*|Z|,by positivity,fun {T M} hT hM V hV => ?_⟩
  let K := A*M
  have hK : 0 ≤ K := by unfold K; positivity
  have hpoint (ρ : Zeta23.zetaZeroConfig.carrier) :
      ‖(deriv (deriv riemannZeta) ρ - D2tr (Xtr T) ρ)*V ρ‖ ≤ K*S2DAux.Dfn T (ρ:ℂ).im := by
    have h := ha T hT (ρ:ℂ).im
    rw [show critical (ρ:ℂ).im = ρ from (zero_eq hRH ρ).symm] at h
    rw [norm_mul]
    exact (mul_le_mul h (hV ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq
      (by unfold K; ring)
  have hs := (hz T hT).1
  have hscale (ρ : Zeta23.zetaZeroConfig.carrier) : (Zeta23.zeroMult ρ:ℝ)*
      (K*S2DAux.Dfn T (ρ:ℂ).im)*w.h ((ρ:ℂ).im/T)=
      K*((Zeta23.zeroMult ρ:ℝ)*S2DAux.Dfn T (ρ:ℂ).im*w.h ((ρ:ℂ).im/T)) := by ring
  have hsum := (norm_zsum_le w (F:=fun s =>
      (deriv (deriv riemannZeta) s - D2tr (Xtr T) s)*V s)
    (g:=fun s => K*S2DAux.Dfn T s.im) hpoint ((hs.mul_left K).congr (fun ρ => (hscale ρ).symm))).2
  rw [tsum_congr hscale,tsum_mul_left] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left ((hz T hT).2.trans (le_abs_self _)) hK).trans_eq
    (by unfold K; ring))

def poly (x T : ℝ) (a : ℕ → ℝ) (s : ℂ) :=
  ∑ m ∈ Krange x T, (a m:ℂ)*(m:ℂ)^(-s)

def tested (θ h T : ℝ) (b a : ℕ → ℝ) (F : ℂ → ℂ) (s : ℂ) :=
  F s * poly θ T b s * (starRingEnd ℂ) (poly h T a s)

def zeroTerm (w : Weight) (T : ℝ) (F : ℂ → ℂ) (ρ : Zeta23.zetaZeroConfig.carrier) :=
  (Zeta23.zeroMult ρ:ℂ)*F ρ*(w.h ((ρ:ℂ).im/T):ℂ)

theorem test_bound (hRH : RiemannHypothesis) {T θ h M N : ℝ}
    (hT : 2 ≤ T) (hθ : θ < 1/2) (hh : h < 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {b a : ℕ → ℝ} (hb : ∀ k ∈ Krange θ T, |b k| ≤ N) (ha : ∀ n ∈ Krange h T, |a n| ≤ M)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    ‖poly θ T b ρ * (starRingEnd ℂ) (poly h T a ρ)‖ ≤ 4*N*M*T := by
  have hT₁ : 1 < T := by linarith only [hT]
  have hT₀ := zero_lt_one.trans hT₁
  have hb' := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hN
    (subset_refl (Krange θ T)) b hb (ρ:ℂ).im
  have ha' := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hM
    (subset_refl (Krange h T)) a ha (ρ:ℂ).im
  rw [← zero_eq hRH ρ] at hb' ha'
  rw [norm_mul, Complex.norm_conj]
  apply (mul_le_mul hb' ha' (norm_nonneg _) (by positivity)).trans
  have hex : T ^ (θ/2) * T ^ (h/2) ≤ T := by
    rw [← Real.rpow_add hT₀]
    exact (Real.rpow_le_rpow_of_exponent_le hT₁.le (show θ/2+h/2 ≤ 1 by linarith only [hh,hθ])).trans_eq
      (Real.rpow_one T)
  calc
    _ = 4*N*M*(T^(θ/2)*T^(h/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)

theorem replace (hRH : RiemannHypothesis) (w : Weight) {θ h N M : ℝ}
    (hθ : θ < 1/2) (hh : h < 1) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ b a : ℕ → ℝ,
      (∀ k ∈ Krange θ T, |b k| ≤ N) → (∀ n ∈ Krange h T, |a n| ≤ M) →
      Summable (zeroTerm w T (tested θ h T b a (deriv (deriv riemannZeta)))) ∧
      ‖zsum w.h T (tested θ h T b a (deriv (deriv riemannZeta))) -
        zsum w.h T (tested θ h T b a (D2tr (Xtr T)))‖ ≤ C*T := by
  obtain ⟨C,hC,hp⟩ := perturbation hRH w
  refine ⟨C*(4*N*M),by positivity,fun T hT b a hb ha => ?_⟩
  have hT₁ : 1 < T := by linarith only [hT]
  have hT₀ := zero_lt_one.trans hT₁
  let V := fun s => poly θ T b s * (starRingEnd ℂ) (poly h T a s)
  have hv := test_bound hRH hT hθ hh hM hN hb ha
  have hs : Summable (zeroTerm w T (tested θ h T b a (deriv (deriv riemannZeta)))) := by
    apply summable_zsum_of_poly w hT
      (F:=tested θ h T b a (deriv (deriv riemannZeta))) (M:=512*(4*N*M*T)) 1
    intro ρ
    have h := norm_second_le (ρ:ℂ).im
    rw [show critical (ρ:ℂ).im = ρ from (zero_eq hRH ρ).symm] at h
    rw [tested,mul_assoc,norm_mul,pow_one]
    exact (mul_le_mul h (hv ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hd : Summable (zeroTerm w T (tested θ h T b a (D2tr (Xtr T)))) := by
    apply summable_zsum_of_poly w hT
      (F:=tested θ h T b a (D2tr (Xtr T))) (M:=1536*T*(4*N*M*T)) 0
    intro ρ
    have h := norm_D2tr hT₁.le (ρ:ℂ).im
    rw [show critical (ρ:ℂ).im = ρ from (zero_eq hRH ρ).symm] at h
    rw [tested,mul_assoc,norm_mul,pow_zero,mul_one]
    exact mul_le_mul h (hv ρ) (norm_nonneg _) (by positivity)
  refine ⟨hs,?_⟩
  have he : zsum w.h T (tested θ h T b a (deriv (deriv riemannZeta))) -
        zsum w.h T (tested θ h T b a (D2tr (Xtr T))) =
      zsum w.h T (fun s => (deriv (deriv riemannZeta) s - D2tr (Xtr T) s)*V s) := by
    unfold zsum
    unfold zeroTerm at hs hd
    rw [← hs.tsum_sub hd]
    exact tsum_congr fun ρ => by simp only [tested,V]; ring
  rw [he]
  exact (hp hT (by positivity) V hv).trans_eq (by ring)

end Mixed979.Zero
end

/-
SPDX-License-Identifier: Apache-2.0
Absolute bounds for the nonzero frequencies with two powers of the
logarithm. The constants are uniform for all 1 ≤ k,n ≤ T.
-/

noncomputable section
open BHB BHB.Red BHB.Arith Distinct67 Distinct67.WPD Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Poisson
set_option maxHeartbeats 950000

def major (ε : ℝ) (q : ℕ) :=
  Λ q * (1+Real.log q)^2 * (q:ℝ)^(-(1+ε))

theorem major_nonneg (ε : ℝ) (q : ℕ) : 0 ≤ major ε q := by
  unfold major
  positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=q)]

theorem summable_major {ε : ℝ} (hε : 0 < ε) : Summable (major ε) := by
  have h := summable_vonMangoldt_log (by positivity : 0 < ε/2)
  apply Summable.of_nonneg_of_le (major_nonneg ε) _
    (h.mul_left (1+1/(ε/2)))
  intro q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [major]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hΛ : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
  have hl := Real.log_natCast_nonneg q
  have h1 : 1+Real.log q ≤ (1+1/(ε/2)) * (q:ℝ)^(ε/2) := by
    have hp := Real.one_le_rpow hq1 (by positivity : 0 ≤ ε/2)
    have hl' := Real.log_le_rpow_div hq0.le (by positivity : 0 < ε/2)
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add hp hl'
  have h2 : (q:ℝ)^(ε/2) * (q:ℝ)^(-(1+ε)) = (q:ℝ)^(-(1+ε/2)) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  unfold major
  rw [sq,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
    (by positivity)).trans
  rw [← h2]
  exact le_of_eq (by ring)

theorem scale_power {k n q T ε : ℝ} (hk : 0 < k) (hn : 1 ≤ n) (hq : 0 < q) (hT : 0 < T)
    (hkT : k ≤ T) (hε : 0 < ε) :
    (1/k) * T^(-(1/2):ℝ) * (q*n/(k*T))^(-(1+ε)) ≤
      T^((1/2:ℝ)+2*ε)/n * q^(-(1+ε)) := by
  have hn0 := zero_lt_one.trans_le hn
  have h1 : k*T/n ≤ T^2 := (div_le_self (by positivity) hn).trans
    ((mul_le_mul_of_nonneg_right hkT hT.le).trans_eq (sq T).symm)
  have he : q*n/(k*T) = q/(k*T/n) := by field_simp
  have h2 : (k*T/n)^ε ≤ T^(2*ε) := by
    apply (Real.rpow_le_rpow (by positivity) h1 hε.le).trans_eq
    rw [← Real.rpow_natCast_mul hT.le]; norm_num
  have hh : T^(-(1/2):ℝ) * T = T^(1/2:ℝ) := by
    calc
      _ = T^(-(1/2:ℝ)) * T^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  calc
    _ = T^(1/2:ℝ)/n * q^(-(1+ε)) * (k*T/n)^ε := by
      rw [he,Real.div_rpow hq.le (by positivity),Real.rpow_neg (by positivity : 0 ≤ k*T/n),
        div_inv_eq_mul,Real.rpow_add (by positivity : 0 < k*T/n),Real.rpow_one,← hh]
      field_simp
    _ ≤ T^(1/2:ℝ)/n * q^(-(1+ε)) * T^(2*ε) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [Real.rpow_add hT]; ring


theorem nePart_bound (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ k n q : ℕ,
      1 ≤ k → 1 ≤ n → 1 ≤ q → (k:ℝ) ≤ T →
      ‖nePart w T k n q‖ ≤ A * (|centre k n q|+1) *
        (T^((1/2:ℝ)+2*ε)/n * (q:ℝ)^(-(1+ε))) := by
  obtain ⟨C,T₀,hC⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨B,hB⟩ := tsum_major_j hε hε'
  refine ⟨|C| * |B|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_gt_atTop 0] with T ht hT
  intro k n q hk hn hq hkT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  let x := ((q*n:ℕ):ℝ)/(k*T)
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨hs,hsb⟩ := hB x hx
  let D := |C|/k * (|centre k n q|+1) * T^(-(1/2):ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hdiff (j : ℤ) :
      ‖(if j=0 then 0 else Iterm1 w T k (q*n) j - Lterm1 w T k (q*n) j)‖ ≤
      D * (if j=0 then (0:ℝ) else (1 + |(j:ℝ)| * x)^(-(3/2):ℝ)) := by
    by_cases hj : j = 0
    · simp [hj]
    rw [ite_eq_right hj,ite_eq_right hj]
    apply (hC T ht k (q*n) hk (Nat.mul_pos hq hn) j hj).trans
    have he : |(j:ℝ)| * x = |(j:ℝ)| * ((q*n:ℕ):ℝ) / (k*T) := by unfold x; ring
    dsimp only [D,centre]
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hk0.le)
        (by positivity)) (by positivity)) (by positivity)
  apply (tsum_of_norm_bounded (hs.mul_left D).hasSum hdiff).trans
  rw [tsum_mul_left]
  have hxB := hsb.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  apply (mul_le_mul_of_nonneg_left hxB hD).trans
  calc
    _ = |C| * |B| * (|centre k n q|+1) *
        ((1/(k:ℝ))*T^(-(1/2):ℝ) * ((q:ℝ)*n/(k*T))^(-(1+ε))) := by
      unfold x D
      push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_power hk0 hn1 hq0 hT hkT hε) (by positivity)

theorem ne_bound (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ k n : ℕ,
      1 ≤ k → 1 ≤ n → (k:ℝ) ≤ T → (n:ℝ) ≤ T →
      Summable (fun q : ℕ => (Λ q:ℂ) * (centre k n q:ℂ) * nePart w T k n q) ∧
      ‖neRow w T k n‖ ≤ A * Real.log T^2 * T^((1/2:ℝ)+2*ε)/n := by
  obtain ⟨A,hA,hnp⟩ := nePart_bound w hε hε'
  have hs := summable_major hε
  refine ⟨9*A*(∑' q : ℕ,major ε q),mul_nonneg (by positivity)
    (tsum_nonneg (major_nonneg ε)),?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),hnp] with T he hpt
  intro k n hk hn hkT hnT
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL0 := zero_le_one.trans hL
  let B := 9*A*Real.log T^2*T^((1/2:ℝ)+2*ε)/n
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (q : ℕ) : ‖(Λ q:ℂ) * (centre k n q:ℂ) * nePart w T k n q‖ ≤ B * major ε q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [major]
    have hΛ : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
    have hl := Real.log_natCast_nonneg q
    have hc := centre_bound hk hn hq hkT hnT
    have hlog : |centre k n q| + 1 ≤ 3 * Real.log T * (1 + Real.log q) := by
      nlinarith only [hc,hL,mul_le_mul_of_nonneg_right hL hl,hl]
    have hlog' : |centre k n q| ≤ 3 * Real.log T * (1 + Real.log q) :=
      (le_add_of_nonneg_right zero_le_one).trans hlog
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hΛ]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hlog' hΛ)
      ((hpt k n q hk hn hq hkT).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hA) (by positivity))) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by unfold B major; ring)
  refine ⟨Summable.of_norm_bounded (hs.mul_left B) hb,?_⟩
  apply (tsum_of_norm_bounded (hs.mul_left B).hasSum hb).trans
  rw [tsum_mul_left]
  exact le_of_eq (by unfold B; ring)


theorem raw_lin_bound (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k n : ℕ,
      1 ≤ k → 1 ≤ n → (k:ℝ) ≤ T → (n:ℝ) ≤ T →
      ‖rawRow w T k n - linRow w T k n‖ ≤ C * Real.log T^3 * T^((1/2:ℝ)+2*ε)/n := by
  obtain ⟨A,hA,hm⟩ := move_log w
  obtain ⟨B,hB,hz⟩ := zero_bound w
  obtain ⟨C,hC,hne⟩ := ne_bound w hε hε'
  obtain ⟨T₀,hi⟩ := Iterm1_eq_zero w
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (2*w.kappa),
    eventually_ge_atTop (Real.exp 1),hm,hz,hne] with T ht hTK he hmt hzt hnt
  intro k n hk hn hkT hnT
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL0 := zero_le_one.trans hL
  have hT := (Real.log_nonneg_iff hT0).mp hL0
  have hx : T^(1/2:ℝ) ≤ T^((1/2:ℝ)+2*ε) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hε])
  have h1 := hmt k n hk hn hkT
  have h2 := hzt k n hk hn hkT hnT
  obtain ⟨hs,h3⟩ := hnt k n hk hn hkT hnT
  have hid : rawRow w T k n - linRow w T k n =
      (rawRow w T k n - midRow w T k n) + zeroRow w T k n + neRow w T k n := by
    rw [← mid_identity w hT hTK (hi T ht) hk hn hs]
    ring
  have hp := pow_le_pow_right₀ hL (by decide : 2 ≤ 3)
  rw [hid]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans
  rw [add_mul,add_mul,add_div]
  apply add_le_add
  · rw [← add_div,← add_mul,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp hC) (by positivity)) (by positivity)

def sumRows (θ h T : ℝ) (b a : ℕ → ℝ) (F : ℕ → ℕ → ℂ) :=
  ∑ k ∈ Krange θ T, ∑ n ∈ Krange h T, ((b k*a n:ℝ):ℂ) * F k n

theorem rows_add (θ h T : ℝ) (b a : ℕ → ℝ) (F G : ℕ → ℕ → ℂ) :
    sumRows θ h T b a (fun k n => F k n + G k n) =
      sumRows θ h T b a F + sumRows θ h T b a G := by
  simp only [sumRows,mul_add,Finset.sum_add_distrib]

theorem rows_sub (θ h T : ℝ) (b a : ℕ → ℝ) (F G : ℕ → ℕ → ℂ) :
    sumRows θ h T b a (fun k n => F k n - G k n) =
      sumRows θ h T b a F - sumRows θ h T b a G := by
  simp only [sumRows,mul_sub,Finset.sum_sub_distrib]

theorem rows_congr {θ h T : ℝ} (b a : ℕ → ℝ) {F G : ℕ → ℕ → ℂ}
    (he : ∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, F k n=G k n) :
    sumRows θ h T b a F = sumRows θ h T b a G := by
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
  rw [he k hk n hn]

theorem rows_bound {θ h T N M : ℝ} {b a : ℕ → ℝ} {F : ℕ → ℕ → ℂ}
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hb : ∀ k ∈ Krange θ T, |b k| ≤ N)
    (ha : ∀ n ∈ Krange h T, |a n| ≤ M) (G : ℕ → ℕ → ℝ)
    (he : ∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, ‖F k n‖ ≤ G k n) :
    ‖sumRows θ h T b a F‖ ≤ N*M * ∑ k ∈ Krange θ T, ∑ n ∈ Krange h T, G k n := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (mul_le_mul (hb k hk) (ha n hn) (abs_nonneg _) hN)
    (he k hk n hn) (norm_nonneg _) (mul_nonneg hN hM)

theorem rows_ne (w : Weight) {θ h : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 1/2)
    (hh₀ : 0 < h) (hh : h < 1) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (b a : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ N)
    (ha : ∀ᶠ T : ℝ in atTop, ∀ n ∈ Krange h T, |a T n| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ‖sumRows θ h T (b T) (a T) (rawRow w T) -
        sumRows θ h T (b T) (a T) (linRow w T)‖ ≤ C*T := by
  let ε := (1/2-θ)/4
  have hε : 0 < ε := by unfold ε; linarith only [hθ]
  have hε' : ε ≤ 1/2 := by unfold ε; linarith only [hθ₀]
  obtain ⟨C,hC,hrow⟩ := raw_lin_bound w hε hε'
  obtain ⟨T₀,_,hp⟩ := eventually_rpow_neg_mul_log_pow_le (show 0 < 2*ε by positivity) 4
  refine ⟨N*M*(2*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (Real.exp 1),hb,ha,hrow] with
    T ht he hbT haT hrows
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL0 := zero_le_one.trans hL
  have hT := (Real.log_nonneg_iff hT0).mp hL0
  have hkr {u : ℝ} (hu : u < 1) {n : ℕ} (hn : n ∈ Krange u T) : (n:ℝ) ≤ T :=
    (le_of_mem_Krange hT0.le hn).trans
      ((Real.rpow_le_rpow_of_exponent_le hT hu.le).trans_eq (Real.rpow_one T))
  let V := C * Real.log T^3 * T^((1/2:ℝ)+2*ε)
  have hV : 0 ≤ V := by unfold V; positivity
  rw [← rows_sub]
  apply (rows_bound hN hM hbT haT (fun _ n => V/n) (fun k hk n hn =>
    hrows k n (one_le_of_mem_Krange hk) (one_le_of_mem_Krange hn)
      (hkr (by linarith only [hθ]) hk) (hkr hh hn))).trans
  rw [mul_assoc (N*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum : ∑ n ∈ Krange h T, V/n ≤ V*(2*Real.log T) := by
    have hfloor := LowBand.SumKAux.log_natFloor_le hh₀.le hh.le hT
    simp only [div_eq_mul_one_div V,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hV
    exact (sum_Icc_one_div_le_one_add_log ⌊T^h⌋₊).trans (by linarith only [hfloor,hL])
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul (Residual.card_Krange_le hT0.le) hsum
    (Finset.sum_nonneg fun n _ => by positivity) (by positivity)).trans
  have hx : T^θ*T^((1/2:ℝ)+2*ε) = T*T^(-(2*ε)) := by
    rw [← Real.rpow_add hT0]
    calc
      _ = T^((1:ℝ)+(-(2*ε))) := by congr 1; unfold ε; ring
      _ = _ := by rw [Real.rpow_add hT0,Real.rpow_one]
  calc
    _ = 2*C*(T^θ*T^((1/2:ℝ)+2*ε))*Real.log T^4 := by unfold V; ring
    _ = 2*C*T*(T^(-(2*ε))*Real.log T^4) := by rw [hx]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (hp T ht)

end Mixed979.Poisson
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit trace for the second derivative and arbitrary real coefficients.
Adapted from Knausgård STVA217, ReflectedExplicit and Distinct67.WPD.LongRed.Explicit.
-/

noncomputable section
open BHB BHB.Red Distinct67 Distinct67.WPD ReflectedGamma Complex
open scoped ArithmeticFunction BigOperators Real
namespace Mixed979.Trace
open Mixed979.Poisson
set_option maxHeartbeats 800000

def rows (θ h T : ℝ) (b a : ℕ → ℝ) (F : ℕ → ℕ → ℂ) :=
  ∑ k ∈ Krange θ T, ∑ n ∈ Krange h T, ((b k*a n:ℝ):ℂ) * F k n

def zeroTrace (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T),
  ((d2 T m/Real.sqrt ((m:ℝ)*k*p):ℝ):ℂ)*Kx w.h T ((m:ℝ)*k/p)
def poleRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T), (d2 T m:ℂ)*
  (Hc w (Complex.I/(2*T))/(p:ℂ)+Hc w (-Complex.I/(2*T))/((m:ℂ)*k))
def gammaRow (w : Weight) (T : ℝ) (k p : ℕ) := ∑ m ∈ Mrange (Xtr T),
  ((d2 T m/Real.sqrt ((m:ℝ)*k*p):ℝ):ℂ)*Gam w T ((m:ℝ)*k/p)
def forward (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then d2 T m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)
theorem forward_m (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)))
      (((T : ℂ) * w.k 0) *
        (((if m * k ∣ n then d2 T m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)) := by
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : ∀ ℓ : ℕ, m * k * ℓ ≠ n → ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) = 0 := by
    intro ℓ hne
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · rw [L1.recip_vanish w hT hk hm hn hgap hℓ hne]; simp
  by_cases hd : m * k ∣ n
  · obtain ⟨ℓ, hℓ⟩ := hd
    have hℓ₀ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · omega
      · exact h
    have hl' : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ₀
    have hnr : (n:ℝ) = (m:ℝ) * k * ℓ := by exact_mod_cast hℓ
    have hdiv : n / (m * k) = ℓ := by rw [hℓ, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hk)]
    rw [ite_eq_left ⟨ℓ, hℓ⟩, hdiv]
    have hF : Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) = (T:ℂ) * w.k 0 := by
      have h0 : Real.log ℓ + Real.log ((m:ℝ) * k / n) = 0 := by
        rw [hnr, Real.log_div hmk.ne' (by positivity), Real.log_mul hmk.ne' hl'.ne']; ring
      rw [Fpk, h0, mul_zero]
    have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt ℓ = n := by
      rw [← Real.sqrt_mul (by positivity), show (m:ℝ) * k * n * ℓ = n * n by rw [hnr]; ring,
        Real.sqrt_mul_self hn'.le]
    have hval : ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) * ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) =
        ((d2 T m * Λ ℓ / n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, hsq]
    have hs := hasSum_single (f := fun ℓ : ℕ => ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) ℓ
      (fun ℓ' hne => hz ℓ' (fun he => hne (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hk)
        (he.trans hℓ))))
    convert hs using 1
    rw [hF]
    linear_combination (-((T:ℂ) * w.k 0)) * hval
  · rw [ite_eq_right hd, zero_div, Complex.ofReal_zero, mul_zero]
    have hall : (fun ℓ : ℕ => ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) = fun _ => 0 :=
      funext fun ℓ => hz ℓ (fun he => hd ⟨ℓ, he.symm⟩)
    rw [hall]
    exact hasSum_zero
theorem side_rowG (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    ∑ m ∈ Mrange (Xtr T), ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      Pside w T ((m:ℝ) * k / n) = rawRow w T k n + forward w T k n := by
  have hT₀ := zero_lt_one.trans_le hT
  unfold rawRow
  unfold forward
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Icc.mp hm).1
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm' hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := forward_m w hT₀ hk hm' hn hgap
  have hd := (L1.summable_kernel w hT₀ hm' hk hn).mul_left (d2 T m : ℂ)
  have hterm : ∀ ℓ : ℕ, ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * (Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) +
        Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ))) =
      (d2 T m : ℂ) * ((Λ ℓ : ℂ) * L1.kernel w T m k n ℓ) +
      ((d2 T m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    have hl₀ : (0:ℝ) < ℓ := by exact_mod_cast hℓ
    have harg : -Real.log ℓ + Real.log ((m:ℝ)*k/n) = Real.log ((m:ℝ)*k/(ℓ*n:ℕ)) := by
      push_cast
      rw [Real.log_div hmk.ne' hn'.ne', Real.log_div hmk.ne' (mul_pos hl₀ hn').ne',
        Real.log_mul hl₀.ne' hn'.ne']
      ring
    have hk2 : Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ) =
        (T:ℂ) * w.k (T * Real.log ((m:ℝ)*k/(ℓ*n:ℕ))) := by
      rw [Fpk, harg]
    rw [hk2]
    simp only [L1.kernel, Nat.cast_mul]
    rw [show (m:ℝ)*k*(ℓ*n) = ((m:ℝ)*k*n)*ℓ by ring, Real.sqrt_mul (mul_pos hmk hn').le]
    push_cast; ring
  unfold Pside
  conv_lhs => rw [← tsum_mul_left]
  rw [tsum_congr hterm, (hd.hasSum.add hr).tsum_eq, tsum_mul_left]
theorem zero_rowG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hgap : w.kappa * ((n : ℝ) + 1) < T) :
    -zeroTrace w T k n = rawRow w T k n + forward w T k n
      - poleRow w T k n - gammaRow w T k n := by
  rw [← side_rowG w hT hk hn hgap]
  unfold zeroTrace poleRow gammaRow
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : 0 < (m:ℝ)*k := by exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hm).1 hk
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Kx_eq hRH w (zero_lt_one.trans_le hT) (div_pos hmk hp'), Real.sqrt_div hmk.le,
    Real.sqrt_mul hmk.le]
  have hs : (Real.sqrt ((m:ℝ)*k):ℂ)^2 = (m:ℂ)*k := by exact_mod_cast Real.sq_sqrt hmk.le
  have ht : (Real.sqrt (n:ℝ):ℂ)^2 = (n:ℂ) := by exact_mod_cast Real.sq_sqrt hp'.le
  have h₁ : (Real.sqrt ((m:ℝ)*k):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hmk).ne'
  have h₂ : (Real.sqrt (n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp').ne'
  push_cast
  rw [← hs, ← ht]
  field_simp
  ring
theorem trace_identityG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) (θ h : ℝ) (A B : ℕ → ℝ) :
    zsum w.h T (fun s => D2tr (Xtr T) s * Zero.poly θ T A s * (starRingEnd ℂ) (Zero.poly h T B s)) =
      rows θ h T A B (zeroTrace w T) := by
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  let K := Krange θ T
  let P := Krange h T
  let Dm := Mrange (Xtr T)
  let S := K ×ˢ (P ×ˢ Dm)
  let a := A
  let b := B
  let c := d2 T
  let coef (i : ℕ × ℕ × ℕ) := ((a i.1*b i.2.1*c i.2.2 : ℝ):ℂ)
  let atom (i : ℕ × ℕ × ℕ) (s : ℂ) := ((i.2.2*i.1:ℕ):ℂ)^(-s)*(starRingEnd ℂ) ((i.2.1:ℂ)^(-s))
  have hfun : (fun s => D2tr (Xtr T) s * Zero.poly θ T A s * (starRingEnd ℂ) (Zero.poly h T B s)) =
      fun s => ∑ i ∈ S, coef i*atom i s := by
    funext s
    have he : D2tr (Xtr T) s = ∑ m ∈ Dm, (c m:ℂ)*(m:ℂ)^(-s) := by
      simp only [D2tr,dlog,Dm,c,d2,Complex.ofReal_mul]
    rw [he]
    unfold Zero.poly
    simp only [map_sum,map_mul,Complex.conj_ofReal]
    change (∑ m ∈ Dm, (c m:ℂ)*(m:ℂ)^(-s))*(∑ k ∈ K,(a k:ℂ)*(k:ℂ)^(-s))*
      (∑ p ∈ P,(b p:ℂ)*(starRingEnd ℂ) ((p:ℂ)^(-s)))=_
    rw [mul_assoc,mul_comm,Finset.sum_mul_sum,Finset.sum_mul]
    dsimp only [S]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [coef,atom]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    push_cast; ring
  have hpos (i : ℕ × ℕ × ℕ) (hi : i ∈ S) : 1 ≤ i.2.2*i.1 ∧ 1 ≤ i.2.1 := by
    obtain ⟨hk,hp,hm⟩ := Finset.mem_product.mp hi |>.imp_right Finset.mem_product.mp
    exact ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hp).1⟩
  rw [hfun,S1Aux.zsum_finset_sum w.h T S coef atom (fun i hi =>
    (zsum_cpow_mul_conj hRH w hT₀ (hpos i hi).1 (hpos i hi).2).1)]
  dsimp only [S]
  rw [Finset.sum_product]
  unfold rows
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  unfold zeroTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi : (k,p,m) ∈ S := Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hp,hm⟩⟩
  dsimp only [atom]
  rw [(zsum_cpow_mul_conj hRH w hT₀ (hpos _ hi).1 (hpos _ hi).2).2]
  dsimp only [coef,a,b,c]
  push_cast; ring

end Mixed979.Trace
end
