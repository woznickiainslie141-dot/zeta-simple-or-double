import MixedRows
/-
SPDX-License-Identifier: Apache-2.0
Summation of the complete Ramanujan mean. The κ₂ and log terms are
combined before invoking LowBand.Iper_approx. This covers K = 1 and
D = 0 with the same identities as every other row.
-/
import MixedBands
import MixedPrincipal

noncomputable section
open LowBand BHB BHB.Red BHB.Arith Distinct67 Distinct67.WPD Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Principal
open Residual
set_option maxHeartbeats 1100000

def Y (T : ℝ) (k n : ℕ) := k*T/(2*π*n)
def Imean (w : Weight) (T : ℝ) (k n : ℕ) :=
  I3 w (kred k n) (Y T k n) - 2*D k n * Iper w (kred k n) (Y T k n) (-D k n/2)

structure Coeffs where
  β : Betas
  a : ℝ
  b : ℝ
  c : ℝ

def Gmean (B : Coeffs) (T : ℝ) (k n : ℕ) :=
  G3 B.a B.b B.c (kred k n) (Y T k n) -
    2*D k n * Gdiv B.β (kred k n) (Y T k n) (-D k n/2)

def main (w : Weight) (B : Coeffs) (T : ℝ) (k n : ℕ) :=
  w.kap1 * Y T k n / (Nat.totient (kred k n):ℝ) * Gmean B T k n

def packet (w : Weight) (T : ℝ) (k n : ℕ) :=
  ∑' m : ℕ, (dualWeight k n m:ℂ) * wtwo w.h T (((m*n:ℕ):ℝ)/k)

theorem db_dual (k n : ℕ) : ∃ C : ℝ, DB 3 C (dualWeight k n) := by
  have h1 := (D9.LongDevAux.DB_lgf.smul (D k n ^ 2)).add
    (D9.LongDevAux.DB_kap2.smul (-(2*D k n)))
  have h2 := (h1.mono (by decide : 2 ≤ 3) le_rfl (by positivity)).add db_kap3
  refine ⟨_,LowBand.ArithAux.DB_congr h2 fun m => ?_⟩
  rw [dualWeight_eq]
  ring

def H (w : Weight) (T : ℝ) (k n m : ℕ) : ℂ :=
  wmean w.h T (((m*n:ℕ):ℝ)/k) (rmean k (m*n))

def aux (k n m : ℕ) : ℝ := BHB.MT.kap2 m + (-D k n/2)*Real.log m

theorem map_H (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hsq : Squarefree k) (G : ℕ → ℝ) :
    ((∑' m : ℕ, G m * rmean (kred k n) m * BHB.MT.Hsym w.h (m / Y T k n) : ℝ):ℂ) =
    ∑' m : ℕ, (G m:ℂ) * H w T k n m := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  have harg : 2 * π * (((m*n:ℕ):ℝ) / k) / T = (m:ℝ)/Y T k n := by
    have hk₀ : (k:ℝ) ≠ 0 := by positivity
    have hn₀ : (n:ℝ) ≠ 0 := by positivity
    unfold Y
    push_cast; field_simp
  unfold H kred
  rw [BHB.MT.rmean_mul_right hsq,Nat.gcd_comm n k,wmean,harg,BHB.MT.Hsym]
  push_cast
  ring

theorem dual_weight_H (k n m : ℕ) (z : ℂ) :
    (kap 2 m:ℂ) * z - ((2 * D k n:ℝ):ℂ) * ((aux k n m:ℂ) * z) =
      (dualWeight k n m:ℂ) * z := by
  rw [dualWeight_eq,aux,D9.LongDevAux.lgf]
  push_cast
  ring

theorem dual_sum (k n : ℕ) (W : ℕ → ℂ)
    (h3 : Summable (fun m => (kap 2 m:ℂ)*W m))
    (h2 : Summable (fun m => (aux k n m:ℂ)*W m)) :
    (∑' m : ℕ,(kap 2 m:ℂ)*W m) -
      ((2 * D k n:ℝ):ℂ) * (∑' m : ℕ,(aux k n m:ℂ)*W m) =
        (∑' m : ℕ,(dualWeight k n m:ℂ)*W m) := by
  rw [← tsum_mul_left,← h3.tsum_sub (h2.mul_left _)]
  exact tsum_congr fun m => dual_weight_H k n m (W m)

theorem map_H3 (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hsq : Squarefree k) :
    (I3 w (kred k n) (Y T k n):ℂ) =
      ∑' m : ℕ, (kap 2 m:ℂ)*H w T k n m := by
  unfold I3
  exact map_H w hT hk hn hsq (kap 2)

theorem map_H2 (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hsq : Squarefree k) :
    (Iper w (kred k n) (Y T k n) (-D k n/2):ℂ) =
      ∑' m : ℕ, (aux k n m:ℂ)*H w T k n m := by
  unfold Iper
  exact map_H w hT hk hn hsq (aux k n)

theorem aux_db (k n : ℕ) : DB 2 (1+|(-D k n/2)| * 1) (aux k n) := by
  exact D9.LongDevAux.DB_kap2.add (D9.LongDevAux.DB_lgf.smul (-D k n/2))

theorem H_summable (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : ℕ} {B : ℝ} {G : ℕ → ℝ} (hG : DB s B G) :
    Summable (fun m => (G m:ℂ)*H w T k n m) := by
  obtain ⟨C,hw⟩ := LowBand.ArithAux.wmean_decay w hT hk
  unfold H
  exact scaled_summable hk hn hT hG
    (F := fun u => wmean w.h T ((u:ℝ)/k) (rmean k u)) (C := C) hw

theorem mean_H (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hsq : Squarefree k) :
    (Imean w T k n:ℂ) = ∑' m : ℕ, (dualWeight k n m:ℂ)*H w T k n m := by
  rw [Imean,Complex.ofReal_sub,Complex.ofReal_mul]
  exact (congrArg₂ (fun x y : ℂ => x - ((2 * D k n:ℝ):ℂ)*y)
    (map_H3 w hT hk hn hsq) (map_H2 w hT hk hn hsq)).trans
    (dual_sum k n (H w T k n) (H_summable w hT hk hn db_kap3)
      (H_summable w hT hk hn (aux_db k n)))

theorem mean_identity (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hsq : Squarefree k) :
    packet w T k n - (Imean w T k n:ℂ) = pair w T k n (dualWeight k n) := by
  obtain ⟨C,hdb⟩ := db_dual k n
  rw [pair_split w hk hn hT hdb,mean_H w hT hk hn hsq]
  rfl

def R (K : ℕ) := dtau 2 K / (Nat.totient K : ℝ)
theorem R_nonneg (K : ℕ) : 0 ≤ R K := div_nonneg (dtau_nonneg 2 K) (by positivity)

/-- A power of the small quotient K/Y, before summing over either band. -/
theorem quotient_pow {K Y U a b : ℝ} (hK : 0 ≤ K) (hY : 0 < Y)
    (hU : K/Y ≤ U) (hU1 : U ≤ 1) (hU0 : 0 < U) (hb : a ≤ b) (hb' : 0 < b) :
    K^b * Y^(1-b) ≤ Y*U^a := by
  calc
    _ = Y * (K/Y)^b := by
      rw [Real.div_rpow hK hY.le, Real.rpow_sub hY,Real.rpow_one]; ring
    _ ≤ Y * U^b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hU hb'.le) hY.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU0 hU1 hb) hY.le

theorem quotient_K {K Y U a : ℝ} (hK : 0 ≤ K) (hY : 0 < Y)
    (hU : K/Y ≤ U) (hU1 : U ≤ 1) (hU0 : 0 < U) (ha1 : a ≤ 1) :
    K ≤ Y*U^a := by
  simpa using quotient_pow hK hY hU hU1 hU0 ha1 zero_lt_one


theorem geometry {T θ h : ℝ} {k n : ℕ} (hθ : θ < 1) (hh : h < 1) (hT : 1 ≤ T)
    (hπ : 2*π ≤ T^((1-h)/2)) (hk : k ∈ Krange θ T) (hn : n ∈ Krange h T) :
    0 < Y T k n ∧ (kred k n:ℝ)/Y T k n ≤ T^(-((1-h)/2)) ∧
    Real.log (kred k n) ≤ Real.log T ∧ Real.log (Y T k n) ≤ 2*Real.log T ∧
      |D k n| ≤ Real.log T := by
  have hT0 := zero_lt_one.trans_le hT
  have hk0 : (0:ℝ) < k := by exact_mod_cast one_le_of_mem_Krange hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast one_le_of_mem_Krange hn
  have hkn : (k:ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hθ.le).trans_eq (Real.rpow_one T))
  have hnn : (n:ℝ) ≤ T := (le_of_mem_Krange hT0.le hn).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hh.le).trans_eq (Real.rpow_one T))
  have hk1 := one_le_of_mem_Krange hk
  have hK1 := SumKAux.kred_bounds (p:=n) hk1
  have hK0 : (0:ℝ) < kred k n := by exact_mod_cast hK1.1
  have hKk : (kred k n:ℝ) ≤ k := by exact_mod_cast hK1.2
  have hY : 0 < Y T k n := by unfold Y; positivity
  refine ⟨hY,?_,Real.log_le_log hK0 (hKk.trans hkn),?_,?_⟩
  · calc
      _ ≤ (k:ℝ)/Y T k n := div_le_div_of_nonneg_right hKk hY.le
      _ = 2*π*n/T := by unfold Y; field_simp
      _ ≤ (T^((1-h)/2) * T^h)/T :=
        div_le_div_of_nonneg_right (mul_le_mul hπ (le_of_mem_Krange hT0.le hn)
          hn0.le (by positivity)) hT0.le
      _ = _ := by
        rw [← Real.rpow_add hT0, div_eq_iff hT0.ne']
        calc
          _ = T^(-((1-h)/2)+1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hT0,Real.rpow_one]
  · have h1 : 1 ≤ 2*π*n := (show (1:ℝ) ≤ 2*π by linarith only [Real.pi_gt_three]).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast one_le_of_mem_Krange hn))
    have hYY : Y T k n ≤ T*T := (div_le_self (by positivity) h1).trans
      (mul_le_mul_of_nonneg_right hkn hT0.le)
    exact (Real.log_le_log hY hYY).trans_eq (by rw [Real.log_mul hT0.ne' hT0.ne']; ring)
  · rw [D, abs_le]
    constructor <;> linarith only [Real.log_natCast_nonneg k,Real.log_natCast_nonneg n,
      Real.log_le_log hk0 hkn,Real.log_le_log hn0 hnn]

private theorem combined_bound {Y U L D Cκ Cv C : ℝ} {K : ℕ}
    (hL : 1 ≤ L) (hU0 : 0 < U) (hU1 : U ≤ 1) (hY : 0 < Y) (hK : 1 ≤ (K:ℝ))
    (hKY : (K:ℝ) / Y ≤ U) (hlK : Real.log K ≤ L) (hlY : Real.log Y ≤ 2*L) (hd : |D| ≤ L)
    (hCκ : 0 ≤ Cκ) (hCv : 0 ≤ Cv) :
    R K * ((Cκ + Cv * Real.log K ^ 3) * ((K:ℝ) ^ saving * Y ^ (1 - saving))) +
      |2*D| * (C * R K * ((K:ℝ) ^ LowBand.δ * Y ^ (1 - LowBand.δ) +
        K * (1 + |(-D/2)|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2)) ≤
      (Cκ+Cv+146*|C|) * R K * (Y * U^saving) * L^6 := by
  have hK0 := zero_le_one.trans hK
  have hY1 := hK.trans ((div_le_one hY).mp (hKY.trans hU1))
  have hlK0 := Real.log_nonneg hK
  have hlY0 := Real.log_nonneg hY1
  have hr := R_nonneg K
  have hl := zero_le_one.trans hL
  let Z := Y * U^saving
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h1 : (K:ℝ)^saving * Y^(1-saving) ≤ Z :=
    quotient_pow hK0 hY hKY hU1 hU0 le_rfl (by norm_num [saving])
  have h2 : (K:ℝ)^LowBand.δ * Y^(1-LowBand.δ) ≤ Z :=
    quotient_pow hK0 hY hKY hU1 hU0 (by norm_num [saving,LowBand.δ]) (by norm_num [LowBand.δ])
  have h3 : (K:ℝ) ≤ Z :=
    quotient_K hK0 hY hKY hU1 hU0 (by norm_num [saving])
  have h4 : Cκ + Cv * Real.log K ^ 3 ≤ (Cκ+Cv)*L^6 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hCκ (one_le_pow₀ hL))
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlK0 hlK 3).trans
        (pow_le_pow_right₀ hL (by decide))) hCv)
  have h5 : 1 + |(-D/2)| ≤ 2 * L := by
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hL,hd]
  have h6 : (1 + Real.log Y) ^ 2 ≤ (3*L)^2 := pow_le_pow_left₀ (by positivity)
    (by linarith only [hlY,hL]) _
  have h7 : (1 + Real.log K) ^ 2 ≤ (2*L)^2 := pow_le_pow_left₀ (by positivity)
    (by linarith only [hlK,hL]) _
  have h8 : (K:ℝ) ^ LowBand.δ * Y ^ (1 - LowBand.δ) +
      K * (1 + |(-D/2)|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2 ≤ 73*Z*L^5 := by
    apply (add_le_add (h2.trans (le_mul_of_one_le_right hz (one_le_pow₀ (n:=5) hL)))
      (mul_le_mul (mul_le_mul (mul_le_mul h3 h5 (by positivity) hz)
        h6 (by positivity) (by positivity)) h7 (by positivity) (by positivity))).trans
    exact le_of_eq (by ring)
  have h9 : |2*D| ≤ 2 * L := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul h4 h1 (by positivity) (by positivity)) hr)
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hr)
      h8 (by positivity) (by positivity)) (abs_nonneg _))).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h9 (by positivity))).trans
  exact le_of_eq (by dsimp [Z]; ring)


theorem means_close (hRH : RiemannHypothesis) (w : Weight) {θ h : ℝ} (hθ : θ < 1) (hh : h < 1) :
    ∃ (B : Coeffs) (C γ : ℝ), 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k ∈ Krange θ T, Squarefree k → ∀ n ∈ Krange h T,
      |Imean w T k n - main w B T k n| ≤
        C * R (kred k n) * (Y T k n * T^(-γ)) * Real.log T^6 := by
  obtain ⟨a,b,c,Cκ,Cv,hCκ,hCv,hE3⟩ := I3_approx hRH w
  obtain ⟨β,hβ⟩ := LowBand.smooth_sums hRH w
  obtain ⟨C,hE2⟩ := LowBand.Iper_approx w β hβ
  let η := (1-h)/2
  have hη : 0 < η := by unfold η; linarith only [hh]
  have hs : 0 < saving := by norm_num [saving]
  refine ⟨⟨β,a,b,c⟩,Cκ+Cv+146*|C|,η*saving,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2*π)] with T he hπ
  intro k hk hsq n hn
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hT := (Real.log_nonneg_iff hT0).mp (zero_le_one.trans hL)
  let U := T ^ (-η)
  let K := kred k n
  let y := Y T k n
  let d := D k n
  obtain ⟨hy,hKY,hlK,hly,hd⟩ := geometry hθ hh hT hπ hk hn
  have hK1 : 1 ≤ (K:ℝ) := by
    exact_mod_cast (SumKAux.kred_bounds (p:=n) (one_le_of_mem_Krange hk)).1
  have hKs := hsq.squarefree_of_dvd (SumKAux.kred_dvd k n)
  have hU : U ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr hη.le)
  have hU0 : 0 < U := by unfold U; positivity
  have hKy : (K:ℝ) ≤ y := (div_le_one hy).mp (hKY.trans hU)
  have he₃ := hE3 K hKs y hKy
  have he₂ := hE2 K hKs y (-d/2) hKy
  have he' : Imean w T k n - main w ⟨β,a,b,c⟩ T k n =
      (I3 w K y - w.kap1*y / (Nat.totient K:ℝ) * G3 a b c K y) -
        2*d*(Iper w K y (-d/2) - w.kap1*y/(Nat.totient K:ℝ) * Gdiv β K y (-d/2)) := by
    dsimp only [Imean,main,Gmean,y,K,d]
    ring
  have hup : T^(-(η*saving)) = U^saving := by
    unfold U
    rw [← Real.rpow_mul hT0.le,neg_mul]
  rw [he',hup]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add he₃ (mul_le_mul_of_nonneg_left he₂ (abs_nonneg _))).trans
    (combined_bound hL hU0 hU hy hK1 hKY hlK hly hd hCκ hCv)


theorem log_saving {θ h γ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 1)
    (hh : h < 1) (hγ : 0 < γ) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ n ∈ Krange h T, n.primeFactors.card ≤ r →
      (∑ k ∈ Krange θ T, R (kred k n)) * T^(-γ) * Real.log T^6 ≤ 2^r * 2^(r+4) := by
  obtain ⟨T₀,_,hp⟩ := eventually_rpow_neg_mul_log_pow_le hγ (r+4+6)
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 2,
    eventually_ge_atTop (Real.exp 1)] with T ht hT₂ he
  intro n hn hr
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hT := (Real.log_nonneg_iff hT0).mp (zero_le_one.trans hL)
  have hnT := (le_of_mem_Krange hT0.le hn).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hh.le).trans_eq (Real.rpow_one T))
  have hn1 := one_le_of_mem_Krange hn
  have hsum := M1.sum_kred_le hθ₀.le hθ.le hT hn1 (Flat.card_divisors_le hT₂ hn1 hnT hr)
  rw [mul_assoc,← pow_add] at hsum
  have h2 : 1+Real.log T ≤ 2*Real.log T := by linarith only [hL]
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith only [hL]) h2 (r+4)) (by positivity))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum'
    (by positivity : 0 ≤ T^(-γ))) (by positivity : 0 ≤ Real.log T^6)).trans
  calc
    _ = 2^r * 2^(r+4) * (T^(-γ) * Real.log T^(r+4+6)) := by rw [pow_add (Real.log T),mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (hp T ht)

/-- The two coefficient bounds on the detector side. -/
structure Outer (θ M T : ℝ) (b : ℕ → ℝ) : Prop where
  bdd : ∀ k ∈ Krange θ T, |b k| ≤ M
  sf : ∀ k ∈ Krange θ T, ¬Squarefree k → b k=0

def total (θ h T : ℝ) (b a : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :=
  ∑ k ∈ Krange θ T, ((b k / k:ℝ):ℂ) * ∑ n ∈ Krange h T, (a n:ℂ) * P k n

theorem total_sub (θ h T : ℝ) (b a : ℕ → ℝ) (P Q : ℕ → ℕ → ℂ) :
    total θ h T b a P - total θ h T b a Q = total θ h T b a (fun k n => P k n - Q k n) := by
  simp only [total,mul_sub,Finset.sum_sub_distrib]

theorem total_swap (θ h T : ℝ) (b a : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    total θ h T b a P =
    ∑ n ∈ Krange h T, (a n:ℂ) * ∑ k ∈ Krange θ T, ((b k/k:ℝ):ℂ) * P k n := by
  simp only [total,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

theorem total_bound {θ h T M N C : ℝ} {r : ℕ} {b a : ℕ → ℝ} {P : ℕ → ℕ → ℂ}
    (hh : h < 1) (hC : 0 ≤ C) (hT : 2 ≤ T) (ha : WPD.CondN h r M T a) (hb : Outer θ N T b)
    (hinner : ∀ n ∈ Krange h T, n.primeFactors.card ≤ r →
      ‖∑ k ∈ Krange θ T, ((b k/k:ℝ):ℂ) * P k n‖ ≤ C*T/n) :
    ‖total θ h T b a P‖ ≤ (|M| * Flat.Cflat*C)*T := by
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT₀ := zero_lt_one.trans_le hT1
  have hF := Flat.flat_bound hT (Krange h T) a M (fun n hn =>
    ⟨one_le_of_mem_Krange hn,(le_of_mem_Krange hT₀.le hn).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 hh.le).trans_eq (Real.rpow_one T))⟩)
    (fun n _ => ha.bdd n)
  rw [total_swap]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ C*T))
    (le_of_eq (by ring)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases hz : a n=0
  · simp [hz]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hinner n hn (ha.supp n hz).2.2)
    (abs_nonneg _)).trans_eq (by ring)

theorem total_I (hRH : RiemannHypothesis) (w : Weight) {θ h : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < 1) (hh : h < 1)
    {N M : ℝ} {r : ℕ} (hN : 0 ≤ N) (b a : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, Outer θ N T (b T))
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h r M T (a T)) :
    ∃ (B : Coeffs) (C : ℝ), 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ‖total θ h T (b T) (a T) (fun k n => (Imean w T k n:ℂ)) -
        total θ h T (b T) (a T) (fun k n => (main w B T k n:ℂ))‖ ≤ C*T := by
  obtain ⟨B,C,γ,hC,hγ,hclose⟩ := means_close hRH w hθ hh
  let V := N*C*(2^r * 2^(r+4))/(2*π)
  have hV : 0 ≤ V := by unfold V; positivity
  have hflat : 0 ≤ Flat.Cflat := (Real.exp_pos _).le
  refine ⟨B,|M| * Flat.Cflat*V,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,ha,hb,hclose,log_saving hθ₀ hθ hh hγ r] with
    T hT haT hbT he hp
  have hT0 : 0 < T := by linarith only [hT]
  rw [total_sub]
  refine total_bound hh hV hT haT hbT ?_
  intro n hn hr
  have hn0 : (0:ℝ) < n := by exact_mod_cast one_le_of_mem_Krange hn
  have hs (k : ℕ) (hk : k ∈ Krange θ T) :
      ‖((b T k/k:ℝ):ℂ) * ((Imean w T k n:ℂ) - (main w B T k n:ℂ))‖ ≤
      N*C*T/(2*π*n) * (R (kred k n)*T^(-γ)*Real.log T^6) := by
    have hR := R_nonneg (kred k n)
    by_cases hk' : Squarefree k
    · have hk0 : (0:ℝ) < k := by exact_mod_cast one_le_of_mem_Krange hk
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_div,Nat.abs_cast]
      apply (mul_le_mul (div_le_div_of_nonneg_right (hbT.bdd k hk) hk0.le)
        (he k hk hk' n hn) (abs_nonneg _) (by positivity)).trans
      unfold Y
      apply le_of_eq
      field_simp

    · rw [hbT.sf k hk hk']
      simp only [zero_div,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hs).trans
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (hp n hn hr) (by positivity)).trans
  exact le_of_eq (by unfold V; ring)

theorem packet_bound (hRH : RiemannHypothesis) (w : Weight) {θ h : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < 1/2) (hh : h < 1)
    {N M : ℝ} {r : ℕ} (hN : 0 ≤ N) (hM : 0 ≤ M) (b a : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, Outer θ N T (b T))
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h r M T (a T)) :
    ∃ (B : Coeffs) (C : ℝ), 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ‖total θ h T (b T) (a T) (packet w T) -
        total θ h T (b T) (a T) (fun k n => (main w B T k n:ℂ))‖ ≤ C*T*Real.log T := by
  obtain ⟨B,C,hC,hI⟩ := total_I hRH w hθ₀ (by linarith only [hθ] : θ < 1) hh hN b a hb ha
  obtain ⟨K,hK,hdis⟩ := mixed_bound w hθ₀ hθ hh hM a ha
  refine ⟨B,N*K+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),hb,hI,hdis] with T he hbT hi hd
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (total θ h T (b T) (a T) (fun k n => (Imean w T k n:ℂ))) _).trans
  apply (add_le_add (le_refl _) hi).trans
  rw [total_sub]
  have hdiff : total θ h T (b T) (a T)
      (fun k n => packet w T k n - (Imean w T k n:ℂ)) =
      ∑ k ∈ Krange θ T, ((b T k/k:ℝ):ℂ) * mixedRow w h T (a T) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hs : Squarefree k
    · congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only
      rw [mean_identity w hT0 (one_le_of_mem_Krange hk) (one_le_of_mem_Krange hn) hs]
    · simp [hbT.sf k hk hs]
  rw [hdiff]
  apply (add_le_add ((weighted_total_le (b T) hbT.bdd hbT.sf _).trans
    (mul_le_mul_of_nonneg_left hd hN)) (le_mul_of_one_le_right (mul_nonneg hC hT0.le) hL)).trans
  exact le_of_eq (by ring)

end Mixed979.Principal
end

/-
SPDX-License-Identifier: Apache-2.0
Combination of the diagonal, forward and complete mean terms.
The bound on the fibers of k ↦ k/gcd(k,n) adapts Knausgård STVA217,
Distinct67.WPD.M1.sum_comp_kred_le, to squarefree k.
-/


noncomputable section
open LowBand BHB BHB.Red Distinct67 Distinct67.WPD Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Principal
open Residual
set_option maxHeartbeats 1200000

def logWeight (T : ℝ) (K : ℕ) :=
  ∏ p ∈ K.primeFactors, un T p / ((p:ℝ)-1)

def massWeight (T : ℝ) (K : ℕ) :=
  (∏ p ∈ K.primeFactors, un T p) / K

theorem massWeight_nonneg {T : ℝ} (hT : 1 < T) (K : ℕ) : 0 ≤ massWeight T K :=
  div_nonneg (Finset.prod_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hT).le) (Nat.cast_nonneg _)

theorem totient_prod {K : ℕ} (hs : Squarefree K) :
    (Nat.totient K:ℝ) = ∏ p ∈ K.primeFactors, ((p:ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul,Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp => by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

theorem logWeight_eq {T : ℝ} (hT : 1 < T) {K : ℕ} (hs : Squarefree K) :
    logWeight T K * Real.log T ^ size K = logprod K / (Nat.totient K:ℝ) := by
  have hL := Real.log_pos hT
  rw [logWeight,logprod,totient_prod hs,size,← Finset.prod_const,← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold un
  rw [div_right_comm,div_mul_cancel₀ _ hL.ne']

theorem logWeight_bound {T : ℝ} (hT : 1 < T) {K : ℕ} (hs : Squarefree K)
    (hK : size K ≤ 2) : |logWeight T K| ≤ 4 * massWeight T K := by
  have he : massWeight T K = ∏ p ∈ K.primeFactors, un T p / (p:ℝ) := by
    rw [massWeight,Finset.prod_div_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have ha (p : ℕ) : 0 ≤ un T p := div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hT).le
  have h : |logWeight T K| ≤ (2:ℝ) ^ size K * massWeight T K := by
    rw [he,logWeight,size,← Finset.prod_const,← Finset.prod_mul_distrib,Finset.abs_prod]
    refine Finset.prod_le_prod (fun p _ => abs_nonneg _) fun p hp => ?_
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : 0 < (p:ℝ)-1 := by linarith only [hp2]
    have hp0 : (0:ℝ) < p := by linarith only [hp2]
    have hnonneg := ha p
    rw [abs_of_nonneg (by positivity)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hp2 hnonneg]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hK).trans_eq (by norm_num))
    (massWeight_nonneg hT K))

theorem fiber_bound {n r : ℕ} (hn : 0 < n) (hr : n.primeFactors.card ≤ r)
    (θ T : ℝ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ k ∈ (Krange θ T).filter Squarefree, g (kred k n) ≤
      2^r * ∑ K ∈ Krange θ T, g K := by
  set S := (Krange θ T).filter Squarefree
  have hmaps : ∀ k ∈ S, kred k n ∈ Krange θ T := by
    intro k hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    obtain ⟨h1,h2⟩ := SumKAux.kred_bounds (p:=n) hk'.1
    exact Finset.mem_Icc.mpr ⟨h1,h2.trans hk'.2⟩
  calc
    _ = ∑ K ∈ Krange θ T, ∑ k ∈ S with kred k n = K, g (kred k n) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ K ∈ Krange θ T, (2:ℝ)^r * g K := by
      refine Finset.sum_le_sum fun K _ => ?_
      have hcard : (S.filter (fun k => kred k n = K)).card ≤
          (n.divisors.filter Squarefree).card := by
        refine Finset.card_le_card_of_injOn (fun k => Nat.gcd k n) ?_ ?_
        · intro k hk
          have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n,hn.ne'⟩,
            hsq.squarefree_of_dvd (Nat.gcd_dvd_left k n)⟩
        · intro k₁ hk₁ k₂ hk₂ h
          have h₁ := Ident.gcd_mul_kred k₁ n
          have h₂ := Ident.gcd_mul_kred k₂ n
          have he : Nat.gcd k₁ n = Nat.gcd k₂ n := h
          rw [he,(Finset.mem_filter.mp hk₁).2,← (Finset.mem_filter.mp hk₂).2,h₂] at h₁
          exact h₁.symm
      have hc := hcard.trans ((Ident.card_sqfree_divisors_le hn.ne').trans
        (Nat.pow_le_pow_right (by norm_num) hr))
      calc
        _ = ∑ k ∈ S with kred k n = K, g K :=
          Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg K)
    _ = _ := by rw [Finset.mul_sum]

theorem fiber_mass {θ T : ℝ} (hθ : θ < 1) (hT : 2 ≤ T)
    {n r : ℕ} (hn : 1 ≤ n) (hr : n.primeFactors.card ≤ r) :
    ∑ k ∈ (Krange θ T).filter Squarefree, massWeight T (kred k n) ≤
      2^r * Flat.Cflat := by
  have hT1 : 1 < T := by linarith only [hT]
  have hT0 := zero_lt_one.trans hT1
  apply (fiber_bound hn hr θ T _ (massWeight_nonneg hT1)).trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let a := fun k : ℕ => ∏ p ∈ k.primeFactors, un T p
  have ha (k : ℕ) : 0 ≤ a k := Finset.prod_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hT1).le
  have hF := Flat.flat_bound hT (Krange θ T) a 1 (fun k hk =>
    ⟨one_le_of_mem_Krange hk,(le_of_mem_Krange hT0.le hk).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1.le hθ.le).trans_eq (Real.rpow_one T))⟩)
    (fun k _ => by rw [abs_of_nonneg (ha k),one_mul])
  simpa only [abs_of_nonneg (ha _),abs_one,one_mul,a,massWeight] using hF


def label (k n : ℕ) := n / Nat.gcd k n

def fmul (T : ℝ) (k n : ℕ) :=
  let z := label k n
  if kred k n = 1 then Real.log T * Real.log z ^ 2 -
    Real.log z ^ 3 + 2 * Real.log z * (∑ p ∈ z.primeFactors, Real.log p ^ 2) -
      (∑ p ∈ z.primeFactors, Real.log p ^ 3)
  else 0

def remainder (B : Coeffs) (T : ℝ) (k n : ℕ) :=
  fmul T k n - Gmean B T k n / (Nat.totient (kred k n) : ℝ) -
    Real.log T ^ 3 * ckn₂ T k n

theorem label_le (k n : ℕ) : label k n ≤ n := Nat.div_le_self .. 

theorem local_identity (B : Coeffs) {T : ℝ} (hT : 1 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : Squarefree k) :
    remainder B T k n =
      -((ArithmeticFunction.moebius (kred k n):ℝ) * logWeight T (kred k n) *
        diff B.β B.a B.b B.c (Real.log (2*π)) (Real.log T) (Real.log (label k n)) (kred k n)) := by
  let K := kred k n
  let Z := label k n
  let L := Real.log T
  let ℓ := Real.log (2*π)
  let u := Real.log Z
  let v := Real.log K
  let X := L+v-u-ℓ
  let M := (ArithmeticFunction.moebius K:ℝ) * logWeight T K
  let V := ∑ p ∈ Z.primeFactors, Real.log p^2
  let U := ∑ p ∈ Z.primeFactors, Real.log p^3
  have hL := Real.log_pos hT
  have hKs := hs.squarefree_of_dvd (SumKAux.kred_dvd k n)
  have hu : u = Real.log n - Real.log (Nat.gcd k n) :=
    Ident.log_div_nat (Nat.gcd_dvd_right k n) hn
  have hv : v = Real.log k - Real.log (Nat.gcd k n) :=
    Ident.log_div_nat (Nat.gcd_dvd_left k n) hk
  have hD : D k n = v-u := by rw [D,hu,hv]; ring
  have hX : Real.log (Y T k n) = X := by
    rw [Y,Ident.log_Y (zero_lt_one.trans hT) hk hn]
    unfold X
    rw [hu,hv]; dsimp only [L,ℓ]; ring
  have hG : Gmean B T k n / (Nat.totient K:ℝ) =
      M * (L^size K * (cube B.a B.b B.c K X - 2*(v-u) * quad B.β K X (v-u))) := by
    rw [Gmean,G3_rows _ _ _ hKs,Gdiv_rows _ hKs,hD,hX]
    have hM : M * L^size K = (ArithmeticFunction.moebius K:ℝ) *
        (logprod K / (Nat.totient K:ℝ)) := by
      unfold M L
      rw [mul_assoc,logWeight_eq hT hKs]
    rw [← mul_assoc M, hM]
    dsimp only [K]; ring
  have hck : L^3 * ckn₂ T k n = M * (L^3 * row2 (u/L) (v/L) (size K) +
      (if K=1 then -u^3+2*u*V-U else 0)) := by
    have hsum (j : ℕ) : (∑ p ∈ Z.primeFactors, (un T p)^j) =
        (∑ p ∈ Z.primeFactors, Real.log p^j) / L^j := by
      simp only [un,div_pow,Finset.sum_div,L]
    change L^3 * (M * (row2 (u/L) (v/L) (size K) + (if K=1 then -(u/L)^3 +
      2*(u/L)*(∑ p ∈ Z.primeFactors, (un T p)^2) - (∑ p ∈ Z.primeFactors, (un T p)^3)
      else 0))) = _
    rw [hsum 2,hsum 3]
    dsimp only [L,U,V]
    split_ifs
    · field_simp

    · ring
  have hf : fmul T k n = M * ((if size K=0 then L*u^2 else 0) +
      (if K=1 then -u^3+2*u*V-U else 0)) := by
    change (if K=1 then L*u^2-u^3+2*u*V-U else 0) = _
    by_cases hK : K=1
    · have hM : M = 1 := by simp [M,hK,logWeight]
      rw [hM,hK]
      simp only [size,Nat.primeFactors_one,Finset.card_empty,ite_true]
      ring
    · have hz : size K ≠ 0 := fun h => hK (empty_of_size_zero hKs h)
      rw [ite_eq_right hK,ite_eq_right hz,ite_eq_right hK,add_zero,mul_zero]
  unfold remainder
  rw [hf,hG,hck]
  change _ = -(M * (L^size K * (cube B.a B.b B.c K X - 2*(v-u) * quad B.β K X (v-u))
    + L^3 * row2 (u/L) (v/L) (size K) - (if size K=0 then L*u^2 else 0)))
  ring

def C (B : Coeffs) := constant B.β B.a B.b B.c (Real.log (2*π))
theorem C_nonneg (B : Coeffs) : 0 ≤ C B := constant_nonneg ..

theorem remainder_bound (B : Coeffs) {T : ℝ} (hT : 1 < T) (hL : 1 ≤ Real.log T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : Squarefree k)
    (hkT : (k:ℝ) ≤ T) (hnT : (n:ℝ) ≤ T) :
    |remainder B T k n| ≤ 4 * C B * Real.log T ^ 2 * massWeight T (kred k n) := by
  let K := kred k n
  have hKs := hs.squarefree_of_dvd (SumKAux.kred_dvd k n)
  have hm := massWeight_nonneg hT K
  have hC := C_nonneg B
  rw [local_identity B hT hk hn hs,abs_neg]
  by_cases h2 : size K ≤ 2
  · rw [abs_mul,abs_mul]
    have hμ : |(ArithmeticFunction.moebius K:ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hK1 := SumKAux.kred_bounds (p:=n) hk
    have hKlog : Real.log K ≤ Real.log T := Real.log_le_log
      (by exact_mod_cast hK1.1) ((Nat.cast_le.mpr hK1.2).trans hkT)
    have hZ1 : 1 ≤ label k n := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right k n))
      (Nat.gcd_pos_of_pos_right k hn)
    have hZlog : Real.log (label k n) ≤ Real.log T := Real.log_le_log
      (by exact_mod_cast hZ1) ((Nat.cast_le.mpr (label_le k n)).trans hnT)
    apply (mul_le_mul (mul_le_mul hμ (logWeight_bound hT hKs h2) (abs_nonneg _) zero_le_one)
      (diff_bound B.β B.a B.b B.c (Real.log (2*π)) hL (Real.log_natCast_nonneg _)
        hZlog hKs hKlog) (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by unfold C; ring)
  · rw [diff_large _ _ _ _ _ _ _ (by omega : 3 ≤ size K),mul_zero,abs_zero]
    exact mul_nonneg (by positivity) hm


def lead (θ h T : ℝ) (b a : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ k ∈ Krange θ T, ∑ n ∈ Krange h T, b k * a n / n * F k n

def smoothLead (B : Coeffs) (T : ℝ) (k n : ℕ) :=
  Gmean B T k n / (Nat.totient (kred k n):ℝ)

theorem main_eq (w : Weight) (B : Coeffs) (θ h T : ℝ) (b a : ℕ → ℝ) :
    total θ h T b a (fun k n => (main w B T k n:ℂ)) =
      ((w.kap1 * (T/(2*π)) * lead θ h T b a (smoothLead B T):ℝ):ℂ) := by
  rw [total,lead,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hk0 : (0:ℝ) < k := by exact_mod_cast one_le_of_mem_Krange hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast one_le_of_mem_Krange hn
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,main,smoothLead,Y]
  congr 1
  field_simp


theorem lead_MM {θ h T M : ℝ} {r : ℕ} {b a : ℕ → ℝ}
    (ha : WPD.CondN h r M T a) (hb : ∀ k, k ∉ Krange θ T → b k=0) :
    lead θ h T b a (ckn₂ T) = MM₂ T b a := by
  rw [MM₂,tsum_eq_sum (s:=Krange θ T) (fun k hk => by simp [hb k hk])]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  refine tsum_eq_sum fun n hn => ?_
  have hz : a n=0 := by
    by_contra h
    have h' := ha.supp n h
    exact hn (Finset.mem_Icc.mpr ⟨h'.1,Nat.le_floor h'.2.1⟩)
  simp [hz]

theorem lead_remainder (B : Coeffs) (θ h T : ℝ) (b a : ℕ → ℝ) :
    lead θ h T b a (remainder B T) =
      lead θ h T b a (fmul T) - lead θ h T b a (smoothLead B T) -
      Real.log T ^ 3 * lead θ h T b a (ckn₂ T) := by
  unfold lead
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold remainder smoothLead
  ring

theorem lead_bound (B : Coeffs) {θ h T M N : ℝ} (hθ : θ < 1) (hh : h < 1)
    (hT : 2 ≤ T) (hL : 1 ≤ Real.log T) {r : ℕ} (hN : 0 ≤ N)
    {b a : ℕ → ℝ} (hb : Outer θ N T b) (ha : WPD.CondN h r M T a) :
    |lead θ h T b a (remainder B T)| ≤
      (|M| * Flat.Cflat * (N*4*C B*(2^r*Flat.Cflat))) * Real.log T^2 := by
  have hT1 : 1 < T := by linarith only [hT]
  have hT0 := zero_lt_one.trans hT1
  have hC := C_nonneg B
  have hflat : 0 ≤ Flat.Cflat := (Real.exp_pos _).le
  have hkr {x : ℝ} (hx : x < 1) {m : ℕ} (hm : m ∈ Krange x T) : (m:ℝ) ≤ T :=
    (le_of_mem_Krange hT0.le hm).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1.le hx.le).trans_eq (Real.rpow_one T))
  have hF := Flat.flat_bound hT (Krange h T) a M
    (fun n hn => ⟨one_le_of_mem_Krange hn,hkr hh hn⟩) (fun n _ => ha.bdd n)
  let V := N*4*C B*(2^r*Flat.Cflat)
  have hV : 0 ≤ V := by unfold V; positivity
  have hbnd (n : ℕ) (hn : n ∈ Krange h T) (hr : n.primeFactors.card ≤ r) :
      |∑ k ∈ Krange θ T, b k * remainder B T k n| ≤ V*Real.log T^2 := by
    have he : (∑ k ∈ Krange θ T, b k * remainder B T k n) =
        ∑ k ∈ (Krange θ T).filter Squarefree, b k * remainder B T k n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset ..) fun k hk hks => ?_
      rw [hb.sf k hk (fun hs => hks (Finset.mem_filter.mpr ⟨hk,hs⟩)),zero_mul]
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ (Krange θ T).filter Squarefree,
          N*(4*C B*Real.log T^2*massWeight T (kred k n)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk',hs⟩ := Finset.mem_filter.mp hk
        rw [abs_mul]
        exact mul_le_mul (hb.bdd k hk') (remainder_bound B hT1 hL (one_le_of_mem_Krange hk')
          (one_le_of_mem_Krange hn) hs (hkr hθ hk') (hkr hh hn)) (abs_nonneg _) hN
      _ ≤ N*(4*C B*Real.log T^2*(2^r*Flat.Cflat)) := by
        rw [← Finset.mul_sum,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (fiber_mass hθ hT (one_le_of_mem_Krange hn) hr) (by positivity)) hN
      _ = _ := by unfold V; ring
  unfold lead
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Krange h T, |a n|/n * (V*Real.log T^2) := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hz : a n=0
      · simp [hz]
      have he : (∑ k ∈ Krange θ T,b k * a n / n * remainder B T k n) =
          a n / n * ∑ k ∈ Krange θ T,b k * remainder B T k n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul,abs_div,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hbnd n hn (ha.supp n hz).2.2) (by positivity)
    _ ≤ |M| * Flat.Cflat * (V*Real.log T^2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by unfold V; ring


theorem combined (hRH : RiemannHypothesis) (w : Weight) {θ h : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < 1/2) (hh : h < 1)
    {N M : ℝ} {r : ℕ} (hN : 0 ≤ N) (hM : 0 ≤ M) (b a : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, Outer θ N T (b T))
    (hz : ∀ᶠ T : ℝ in atTop, ∀ k, k ∉ Krange θ T → b T k=0)
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h r M T (a T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ‖((w.kap1*(T/(2*π))*lead θ h T (b T) (a T) (fmul T):ℝ):ℂ) -
        total θ h T (b T) (a T) (packet w T) -
        ((w.kap1*MM₂ T (b T) (a T)*TMA.Dsc T*Real.log T^2:ℝ):ℂ)‖ ≤
      K*T*Real.log T^2 := by
  obtain ⟨B,Q,hQ,hP⟩ := packet_bound hRH w hθ₀ hθ hh hN hM b a hb ha
  let E := |M| * Flat.Cflat * (N*4*C B*(2^r*Flat.Cflat))
  have hflat : 0 ≤ Flat.Cflat := (Real.exp_pos _).le
  have hE : 0 ≤ E := by unfold E; positivity [C_nonneg B]
  refine ⟨|w.kap1|/(2*π)*E+Q,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),eventually_ge_atTop 2,hb,hz,ha,hP] with
    T he hT hbT hzT haT hpt
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hr : |lead θ h T (b T) (a T) (remainder B T)| ≤ E*Real.log T^2 :=
    lead_bound B (by linarith only [hθ]) hh hT hL hN hbT haT
  rw [main_eq] at hpt
  have hb1 := (mul_le_mul_of_nonneg_left hr (abs_nonneg (w.kap1*(T/(2*π)))))
  rw [← abs_mul,lead_remainder,lead_MM haT hzT] at hb1
  have eq : ((w.kap1*(T/(2*π))*lead θ h T (b T) (a T) (fmul T):ℝ):ℂ) -
        total θ h T (b T) (a T) (packet w T) -
        ((w.kap1*MM₂ T (b T) (a T)*TMA.Dsc T*Real.log T^2:ℝ):ℂ) =
      ((w.kap1*(T/(2*π))*(lead θ h T (b T) (a T) (fmul T) -
        lead θ h T (b T) (a T) (smoothLead B T) -
        Real.log T^3*MM₂ T (b T) (a T)):ℝ):ℂ) -
      (total θ h T (b T) (a T) (packet w T) -
        ((w.kap1*(T/(2*π))*lead θ h T (b T) (a T) (smoothLead B T):ℝ):ℂ)) := by
    unfold TMA.Dsc
    push_cast
    ring
  rw [eq]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add hb1 hpt).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < T/(2*π))]
  have hQ1 := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans hL) hL) (mul_nonneg hQ hT0.le)
  apply (add_le_add (le_refl _) hQ1).trans
  exact le_of_eq (by ring)

end Mixed979.Principal
end
