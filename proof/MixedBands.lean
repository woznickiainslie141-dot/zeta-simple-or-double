/-
SPDX-License-Identifier: Apache-2.0
The logarithmic and conductor bounds in the two ranges assemble uniformly
for a single CondN label family. No condition involving a gcd of k and n is
imposed, and the k = 1 row is included.
-/
import MixedLong
import MixedPeriod

/-
SPDX-License-Identifier: Apache-2.0
A common discrepancy functional for both bands, real or marked labels.
Uses the convolution reindexing and the character discrepancy from Kristian
Muri Knausgård, STVA217, b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b.
-/

noncomputable section
open Distinct67 BHB BHB.Red BHB.Arith Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Residual
set_option maxHeartbeats 750000

def W (w : Weight) (T : ℝ) (k u : ℕ) :=
  wtwo w.h T ((u:ℝ)/k) - wmean w.h T ((u:ℝ)/k) (rmean k u)

def pair (w : Weight) (T : ℝ) (k n : ℕ) (G : ℕ → ℝ) :=
  ∑' m : ℕ, (G m:ℂ) * W w T k (m*n)

def row (w : Weight) (T : ℝ) (S : Finset ℕ) (a G : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ S, (a n:ℂ) * pair w T k n G

def mass (θ T : ℝ) (F : ℕ → ℂ) :=
  ∑ k ∈ (Krange θ T).filter Squarefree, 1/(k:ℝ) * ‖F k‖

def conv (i j : ℕ) := dconv (lg i) (vm j)

theorem conv01 : conv 0 1 = BHB.MT.kap2 := by
  funext n
  rw [conv,Asm.dconv_eq_sum_divisors,BHB.MT.kap2]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdiv : n/d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  simp [lg,vm,hdiv]

theorem conv20 (n : ℕ) :
    conv 2 0 n = ∑ d ∈ n.divisors, Λ d * Real.log (n/d:ℕ)^2 := by
  rw [conv,Asm.dconv_eq_sum_divisors]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdiv : n/d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  simp [lg,vm,hdiv,mul_comm]

theorem conv11 (n : ℕ) :
    conv 1 1 n = ∑ d ∈ n.divisors, Λ d * Real.log d * Real.log (n/d:ℕ) := by
  rw [conv,Asm.dconv_eq_sum_divisors]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdiv : n/d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  simp [lg,vm,hdiv,mul_comm]

theorem short_cube (n : ℕ) :
    kap 2 n = Real.log n ^ 3 - conv 2 0 n - 2*conv 1 1 n := by
  rw [conv20,conv11,kap_two_short]

theorem db_conv {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 1) : DB 4 1 (conv i j) := by
  simpa only [one_mul,conv] using (DB_lg hi).dconv (DB_vm hj) zero_le_one zero_le_one


theorem W_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ u : ℕ, ‖W w T k u‖ ≤ C/(1+(u:ℝ)/(k*T))^2 := by
  obtain ⟨A,hA⟩ := LowBand.ArithAux.wtwo_decay w hT hk
  obtain ⟨B,hB⟩ := LowBand.ArithAux.wmean_decay w hT hk
  refine ⟨A+B,fun u => ?_⟩
  rw [add_div]
  exact (norm_sub_le ..).trans (add_le_add (hA u) (hB u))

theorem scaled_summable {k n : ℕ} {T : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hT : 0 < T)
    {G : ℕ → ℝ} {s : ℕ} {B : ℝ} (hg : DB s B G) {F : ℕ → ℂ} {C : ℝ}
    (hF : ∀ u : ℕ, ‖F u‖ ≤ C/(1+(u:ℝ)/(k*T))^2) :
    Summable (fun m => (G m:ℂ) * F (m*n)) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hs := (hg.summable_decay (c:=(n:ℝ)/(k*T)) (by positivity)).mul_left C
  apply Summable.of_norm_bounded hs
  intro m
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hF (m*n)) (abs_nonneg _)).trans_eq (by push_cast; ring)

theorem W_summable (w : Weight) {k n : ℕ} {T : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hT : 0 < T)
    {G : ℕ → ℝ} {s : ℕ} {B : ℝ} (hg : DB s B G) :
    Summable (fun m => (G m:ℂ) * W w T k (m*n)) :=
  scaled_summable hk hn hT hg (W_decay w hT hk).choose_spec

theorem pair_split (w : Weight) {k n : ℕ} {T : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hT : 0 < T)
    {G : ℕ → ℝ} {s : ℕ} {B : ℝ} (hg : DB s B G) :
    pair w T k n G =
      (∑' m : ℕ, (G m:ℂ)*wtwo w.h T (((m*n:ℕ):ℝ)/k)) -
      (∑' m : ℕ, (G m:ℂ)*wmean w.h T (((m*n:ℕ):ℝ)/k) (rmean k (m*n))) := by
  obtain ⟨_,hA⟩ := LowBand.ArithAux.wtwo_decay w hT hk
  obtain ⟨_,hB⟩ := LowBand.ArithAux.wmean_decay w hT hk
  rw [← (scaled_summable hk hn hT hg hA).tsum_sub (scaled_summable hk hn hT hg hB)]
  unfold pair W
  exact tsum_congr fun m => mul_sub .. 


theorem row_eq_dev (w : Weight) {k : ℕ} {T : ℝ} (hk : 1 ≤ k) (hT : 0 < T)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    {a G : ℕ → ℝ} {r s : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 1 ≤ s)
    (ha : DB r A a) (hg : DB s B G) (hz : ∀ n, n ∉ S → a n = 0) :
    row w T S a G k = Dev w.h T (dconv a G) k 1 + Dev w.h T (dconv a G) k (-1) := by
  obtain ⟨_,hW⟩ := W_decay w hT hk
  have h := D9.LongDevAux.reindex_S hS a G hs hB hg hk hT _ hW
  have hd := D9.LongDevAux.dconv_eq_sum_S S a G hz hg.zero
  simp_rw [← hd] at h
  have h' := pair_split w hk (n:=1) le_rfl hT (ha.dconv hg hA hB)
  unfold pair at h'
  simp only [Nat.mul_one] at h'
  exact h.trans (h'.trans (Asm.tsum_wtwo_sub_tsum_wmean w (ha.dconv hg hA hB) hk hT))

theorem row_mass_le_dev (w : Weight) {θ θ' T : ℝ} (hθ : θ ≤ θ') (hT : 1 ≤ T)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    {a G : ℕ → ℝ} {r s : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 1 ≤ s)
    (ha : DB r A a) (hg : DB s B G) (hz : ∀ n, n ∉ S → a n = 0) :
    mass θ T (row w T S a G) ≤
      DevSum w.h θ' T (dconv a G) 1 + DevSum w.h θ' T (dconv a G) (-1) := by
  have hsub : (Krange θ T).filter Squarefree ⊆ Krange θ' T := by
    intro k hk
    have hk₀ := (Finset.mem_filter.mp hk).1
    exact Finset.mem_Icc.mpr ⟨one_le_of_mem_Krange hk₀,
      Nat.le_floor ((le_of_mem_Krange (zero_le_one.trans hT) hk₀).trans
        (Real.rpow_le_rpow_of_exponent_le hT hθ))⟩
  unfold DevSum
  rw [← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity))
  refine Finset.sum_le_sum fun k hk => ?_
  rw [row_eq_dev w (one_le_of_mem_Krange (Finset.mem_filter.mp hk).1)
    (zero_lt_one.trans_le hT) hS hA hB hs ha hg hz, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

theorem mass_congr {θ T : ℝ} {F G : ℕ → ℂ}
    (h : ∀ k ∈ Krange θ T, Squarefree k → F k = G k) :
    mass θ T F = mass θ T G := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2]

theorem mass_nonneg {θ T : ℝ} {F : ℕ → ℂ} : 0 ≤ mass θ T F :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem mass_add {θ T : ℝ} (F G : ℕ → ℂ) :
    mass θ T (fun k => F k + G k) ≤ mass θ T F + mass θ T G := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

theorem mass_sub {θ T : ℝ} (F G : ℕ → ℂ) :
    mass θ T (fun k => F k - G k) ≤ mass θ T F + mass θ T G := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)

theorem mass_mul_le {θ T : ℝ} {c : ℕ → ℂ} {C : ℝ}
    (hC : ∀ k ∈ Krange θ T, ‖c k‖ ≤ C) (F : ℕ → ℂ) :
    mass θ T (fun k => c k * F k) ≤ C * mass θ T F := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC k
    (Finset.mem_filter.mp hk).1) (norm_nonneg _)) (by positivity)

theorem weighted_total_le {θ T M : ℝ} (b : ℕ → ℝ)
    (h : ∀ k ∈ Krange θ T, |b k| ≤ M) (hz : ∀ k ∈ Krange θ T, ¬Squarefree k → b k=0)
    (F : ℕ → ℂ) :
    ‖∑ k ∈ Krange θ T, ((b k/k:ℝ):ℂ)*F k‖ ≤ M * mass θ T F := by
  have he : (∑ k ∈ Krange θ T, ((b k/k:ℝ):ℂ)*F k) =
      ∑ k ∈ (Krange θ T).filter Squarefree, ((b k/k:ℝ):ℂ)*F k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset ..) fun k hk hk' => ?_
    rw [hz k hk (fun hsq => hk' (Finset.mem_filter.mpr ⟨hk,hsq⟩))]
    simp
  rw [he]
  unfold mass
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,Nat.abs_cast]
  have hx := mul_le_mul_of_nonneg_right (h k (Finset.mem_filter.mp hk).1)
    (show 0 ≤ 1/(k:ℝ)*‖F k‖ by positivity)
  exact le_trans (le_of_eq (by ring)) hx

theorem db1_bounded {M : ℝ} {a : ℕ → ℝ} (hM : 0 ≤ M) (ha : a 0 = 0)
    (hb : ∀ n, |a n| ≤ M) : DB 1 M a := by
  intro n
  by_cases hn : n = 0
  · simp [hn,ha,dtau_zero_right]
  have hl : 1 ≤ (1 + Real.log n)^1 := by
    rw [pow_one]; exact le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  exact (hb n).trans ((le_mul_of_one_le_right hM hl).trans
    (le_mul_of_one_le_right (mul_nonneg hM (zero_le_one.trans hl)) (one_le_dtau le_rfl hn)))

theorem dev_low (w : Weight) {θ₁ M : ℝ} (hθ0 : 0 < θ₁) (hθ1 : θ₁ < 1/2) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : ℕ → ℝ), a 0 = 0 → (∀ n, |a n| ≤ M) → SuppLe (T ^ θ₁) a →
      ∀ (i j : ℕ), i ≤ 2 → j ≤ 1 → ∀ s : ℤ, (s=1 ∨ s= -1) →
        DevSum w.h θ₁ T (dconv a (conv i j)) s ≤ C*T := by
  obtain ⟨K,T₀,hK⟩ := DevSum_seqA_le w hθ0 hθ1
  refine ⟨(M+1)*|K|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT he
  have hT₀ := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  intro a ha hb hs i j hi hj s hs'
  let F : ℕ → ℝ := fun n => a n/(M+1)
  have hM1 : 0 < M+1 := by positivity
  have hF : DB 1 1 F := db1_bounded zero_le_one (by simp [F,ha]) (by
    intro n
    rw [show F n = a n/(M+1) from rfl, abs_div,abs_of_pos hM1]
    exact (div_le_one hM1).mpr (by linarith only [hb n]))
  have hFs : SuppLe (T^θ₁) F := by intro n hn; simp [F,hs n hn]
  have h := hK T hT F [i] j s hF hFs (by simp) (by simpa using hi) hj hs'
  have hd : dconv a (conv i j) = fun n => (M+1)*seqA F [i] j n := by
    rw [Asm.seqA_one]
    funext n
    rw [conv,Asm.dconv_eq_sum_divisors a, Asm.dconv_eq_sum_divisors F,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold F
    field_simp
  have hd' : DevSum w.h θ₁ T (dconv a (conv i j)) s =
      (M+1)*DevSum w.h θ₁ T (seqA F [i] j) s := by
    rw [hd,DevSum,DevSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Asm.Dev_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM1,mul_left_comm]
  rw [hd',mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) hT₀.le) (zero_le_one.trans hL)).trans
    (div_le_self (by positivity) hL))) hM1.le


open D9.LongDevAux (Jk J_unit J_bound)
open LowBand

/-- Squared external logarithms, uniform in the k-dependent coefficients.
    Adapted from STVA217, Distinct67.WPD.LongDev.log_part. -/
theorem log_part (w : Weight) {θ h B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1/2) (hh1 : h < 1)
    (hM0 : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℕ → ℕ → ℝ,
    (∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, |z k n| ≤ B * Real.log T^2) →
    mass θ T (fun k => ∑ n ∈ Krange h T, (z k n : ℂ) * Jk w T k n) ≤ C * T := by
  obtain ⟨CJ0, hCJ00, hCJ⟩ := J_bound w
  set H := max h θ with hHdef
  have hθH : θ ≤ H := le_max_right _ _
  have hhH : h ≤ H := le_max_left _ _
  have hH1 : H < 1 := max_lt hh1 (by linarith only [hθ0, hθ1])
  have hε : (0 : ℝ) < 1 - H := by linarith
  set CJ := CJ0 * (B + 1) with hCJdef
  have hCJ0 : 0 ≤ CJ := by positivity
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 8
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁, eventually_ge_atTop 2,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hT2 hTε
  intro z hz0
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith only [hθ0, hθH, hH1, hL])
  have hTsplit : T ^ (1 - H) * T ^ H = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (H) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (H) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith only [hH1])).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (H) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith only [hθH])
  have hS : ∀ n ∈ Krange h T, 1 ≤ n ∧ n ≤ ⌊T ^ H⌋₊ ∧ (n : ℝ) ≤ T ^ H := by
    intro n hn
    have hmem := hn
    have h1 := BHB.Red.one_le_of_mem_Krange hmem
    have h2 : (n : ℝ) ≤ T ^ H := (BHB.Red.le_of_mem_Krange hT0.le hmem).trans
      (Real.rpow_le_rpow_of_exponent_le hT1.le hhH)
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (H)⌋₊ := by
    intro k hk

    have h1 := one_le_of_mem_Krange hk
    have h2 := le_of_mem_Krange hT0.le hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (H)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((Krange h T).card : ℝ) ≤ M := by
    have hsub : Krange h T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have hcc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcc
    exact_mod_cast (by omega : (Krange h T).card ≤ M)

  have hterm : ∀ k ∈ (Krange θ T).filter Squarefree, 1/(k:ℝ) *
      ‖∑ n ∈ Krange h T, (z k n : ℂ) * Jk w T k n‖ ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 4 * M) := by
    intro k hks
    obtain ⟨hk,hsq⟩ := Finset.mem_filter.mp hks
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ BHB.Arith.dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
    have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
    have hlk0 := Real.log_natCast_nonneg k
    have hn_bound : ∀ n ∈ Krange h T, ‖(z k n : ℂ) * Jk w T k n‖ ≤
        (if ¬ k ∣ n then 6 * CJ * L ^ 3 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)
          else 0) := by
      intro n hn
      obtain ⟨hn1, _, hnT⟩ := hS n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      by_cases hkn : k ∣ n
      · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
      rw [if_pos hkn]
      have hpi : 0 < 2 * π * n := by positivity
      have hnT' : 2 * π * n ≤ T :=
        (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
      have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
        rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
      have h1 : (1 : ℝ) ≤ 2 * π * n := by
        have hp3 := Real.pi_gt_three
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        calc (1 : ℝ) ≤ 2 * π * 1 := by linarith only [hθ0, hθH, hH1, hp3]
          _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
      have hYle : k * T / (2 * π * n) ≤ T * T := by
        rw [div_le_iff₀ hpi]
        calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
          _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
      have hYpos : 0 < k * T / (2 * π * n) := by positivity
      have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
        have h := Real.log_le_log hYpos hYle
        rw [Real.log_mul hT0.ne' hT0.ne'] at h
        linarith only [hL, h]
      have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY

      have hz : |z k n| ≤ (B+1) * L ^ 2 := (hz0 k hk n hn).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2 := by positivity
      calc |z k n| * ‖Jk w T k n‖
          ≤ ((B + 1) * L ^ 2) * (CJ0 * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)) :=
            mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogY hCJ00) hX)) (norm_nonneg _) (by positivity)
        _ = 3 * CJ * L ^ 3 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
            rw [hCJdef]; ring
        _ ≤ 6 * CJ * L ^ 3 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
            have : 0 ≤ CJ * L ^ 3 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              positivity
            nlinarith only [this]
    have hsp := ReflectedLog.label_spacing hk1 ((Krange h T).filter (fun n => ¬ k ∣ n))
      (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
    have hcf : (((Krange h T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
      (by exact_mod_cast Finset.card_filter_le _ _ : (((Krange h T).filter (fun n => ¬ k ∣ n)).card : ℝ)
        ≤ (Krange h T).card).trans hcard
    have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
    have hsum : ‖∑ n ∈ Krange h T, (z k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 4 * M * BHB.Arith.dtau 2 k ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
      rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
      have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
        calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
              mul_le_mul (by linarith only [hkM']) (by linarith only [hL, hlk]) (by positivity) (by positivity)
          _ = 4 * L * M := by ring
      have h2 : (((Krange h T).filter (fun n => ¬ k ∣ n)).card : ℝ) * BHB.Arith.dtau 2 k ^ 2 ≤
          M * BHB.Arith.dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
      have h3 : 6 * CJ * L ^ 3 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2) ≤
          30 * CJ * L ^ 4 * M * BHB.Arith.dtau 2 k ^ 2 := by
        have hA : 4 * L * M ≤ 4 * L * M * BHB.Arith.dtau 2 k ^ 2 :=
          le_mul_of_one_le_right (by positivity) hτ1
        have hB : M * BHB.Arith.dtau 2 k ^ 2 ≤ L * (M * BHB.Arith.dtau 2 k ^ 2) :=
          le_mul_of_one_le_left (by positivity) hL
        have hC : 0 ≤ 6 * CJ * L ^ 3 := by positivity
        calc 6 * CJ * L ^ 3 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2)
            ≤ 6 * CJ * L ^ 3 * (4 * L * M * BHB.Arith.dtau 2 k ^ 2 + L * (M * BHB.Arith.dtau 2 k ^ 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
          _ = 30 * CJ * L ^ 4 * M * BHB.Arith.dtau 2 k ^ 2 := by ring
      refine le_trans ?_ h3
      exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
    calc 1/(k:ℝ) * ‖∑ n ∈ Krange h T, (z k n : ℂ) * Jk w T k n‖
        ≤ 1 / k * (30 * CJ * L ^ 4 * M * BHB.Arith.dtau 2 k ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 4 * M) := by ring
  have hKsum : ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith only [hθ0, hθH, hH1, hL]
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith only [hθ0, hθH, hH1, hlN0]) (by linarith only [hL, hlN]) 4
    have hK : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 8 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (H) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (H) = T * T ^ (-(1 - H)) := by
      rw [← Real.rpow_one_add' hT0.le (by linarith only [hθ0, hθH])]
      norm_num
    calc L ^ 8 * M ≤ L ^ 8 * T ^ (H) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - H)) * L ^ 8) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T

  have hsub : (Krange θ T).filter Squarefree ⊆ Krange θ T := Finset.filter_subset _ _
  refine (Finset.sum_le_sum hterm).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => by positivity)).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange θ T, BHB.Arith.dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 4 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 4 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 8 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)

end Mixed979.Residual
end

noncomputable section
open Distinct67 Distinct67.WPD BHB BHB.Red BHB.Arith Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Residual
set_option maxHeartbeats 900000

theorem card_Krange_le {T θ : ℝ} (hT : 0 ≤ T) : ((Krange θ T).card : ℝ) ≤ T^θ := by
  simp only [Krange,ymol,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_nonneg hT _)

theorem short_log (w : Weight) {θ θ₁ M : ℝ} (hθ : θ < 1/2) (hθ₁ : θ₁ < 1/2)
    (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : ℕ → ℝ), (∀ n, |a n| ≤ M) →
      mass θ T (row w T (Krange θ₁ T) a Period.weight) ≤ C*T := by
  obtain ⟨A,hA,hb⟩ := Period.J3_bound w
  have hε : 0 < 1 - (θ+θ₁) := by linarith only [hθ,hθ₁]
  obtain ⟨T₀,_,hp⟩ := eventually_rpow_neg_mul_log_pow_le hε 4
  have hε₁ : 0 < 1 - θ₁ := by linarith only [hθ₁]
  refine ⟨81*M*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (Real.exp 1),
    (tendsto_rpow_atTop hε₁).eventually_ge_atTop (2*π)] with T ht he hTε
  intro a ha
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL0 := zero_le_one.trans hL
  have hT := (Real.log_nonneg_iff hT0).mp hL0
  have hTM : 2*π*T^θ₁ ≤ T := by
    apply le_trans (mul_le_mul_of_nonneg_right hTε (by positivity : 0 ≤ T^θ₁))
    rw [← Real.rpow_add hT0]; norm_num
  have hfinal : T ^ θ * T ^ θ₁ * Real.log T ^ 4 ≤ T := by
    rw [← Real.rpow_add hT0]
    have hx : T ^ (θ+θ₁) = T * T ^ (-(1-(θ+θ₁))) := by
      calc
        _ = T^(1+(-(1-(θ+θ₁)))) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hT0, Real.rpow_one]
    rw [hx,mul_assoc]
    exact mul_le_of_le_one_right hT0.le (hp T ht)
  have hpair (k : ℕ) (hk : k ∈ Krange θ T) (hsq : Squarefree k)
      (n : ℕ) (hn : n ∈ Krange θ₁ T) :
      1/(k:ℝ) * ‖(a n:ℂ) * pair w T k n Period.weight‖ ≤ 81*M*A*Real.log T^4 := by
    have hk1 := one_le_of_mem_Krange hk
    have hn1 := one_le_of_mem_Krange hn
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hkT := (le_of_mem_Krange hT0.le hk).trans
      ((Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hθ] : θ ≤ 1)).trans_eq (Real.rpow_one T))
    have hpi : 0 < 2*π*n := by positivity
    have hpi1 : 1 ≤ 2*π*n := (show (1:ℝ) ≤ 2*π by linarith only [Real.pi_gt_three]).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn1))
    have hY : 1 ≤ k*T/(2*π*n) := by
      rw [one_le_div hpi]
      exact ((mul_le_mul_of_nonneg_left (le_of_mem_Krange hT0.le hn) (by positivity)).trans
        hTM).trans (le_mul_of_one_le_left hT0.le (by exact_mod_cast hk1))
    have hY' : k*T/(2*π*n) ≤ T*T :=
      (div_le_self (by positivity) hpi1).trans (mul_le_mul_of_nonneg_right hkT hT0.le)
    have hy : 1+Real.log (k*T/(2*π*n)) ≤ 3*Real.log T := by
      have h := Real.log_le_log (zero_lt_one.trans_le hY) hY'
      rw [Real.log_mul hT0.ne' hT0.ne'] at h
      linarith only [h,hL]
    have hlk : 2+Real.log k ≤ 3*Real.log T := by
      linarith only [hL,Real.log_le_log hk0 hkT]
    have hnY := Real.log_nonneg hY
    have hnk := Real.log_natCast_nonneg k
    have h := (hb T hT0 k n hsq hn1 hY).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlk hk0.le) hA)
      (pow_le_pow_left₀ (by positivity) hy 3) (by positivity) (by positivity))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (ha n) h (norm_nonneg _) hM)
      (show 0 ≤ 1/(k:ℝ) by positivity)).trans
    apply le_of_eq
    field_simp
    <;> ring
  have hrow (k : ℕ) (hk : k ∈ (Krange θ T).filter Squarefree) :
      1/(k:ℝ)*‖row w T (Krange θ₁ T) a Period.weight k‖ ≤
        T^θ₁ * (81*M*A*Real.log T^4) := by
    obtain ⟨hk',hsq⟩ := Finset.mem_filter.mp hk
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ 1/(k:ℝ))).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (hpair k hk' hsq)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_Krange_le hT0.le) (by positivity)
  apply (Finset.sum_le_sum hrow).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (((Krange θ T).filter Squarefree).card:ℝ) ≤ T^θ :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_Krange_le hT0.le)
  calc
    _ ≤ T^θ * (T^θ₁ * (81*M*A*Real.log T^4)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (81*M*A)*(T ^ θ * T ^ θ₁ * Real.log T ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (by positivity)


theorem row_support (w : Weight) (T : ℝ) (G : ℕ → ℝ)
    {S S' : Finset ℕ} {a : ℕ → ℝ}
    (hS : ∀ n, n ∉ S → a n=0) (hS' : ∀ n, n ∉ S' → a n=0) :
    row w T S a G = row w T S' a G := by
  funext k
  have he (A : Finset ℕ) (hA : ∀ n, n ∉ A → a n=0) (hle : A ⊆ S ∪ S') :
      row w T A a G k = row w T (S ∪ S') a G k := by
    refine Finset.sum_subset hle fun n _ hn => ?_
    simp [hA n hn]
  exact (he S hS Finset.subset_union_left).trans (he S' hS' Finset.subset_union_right).symm

theorem cutoff_support {T θ : ℝ} {a : ℕ → ℝ} (ha : a 0=0)
    (hs : SuppLe (T^θ) a) (n : ℕ) (hn : n ∉ Krange θ T) : a n=0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · exact ha
  · exact hs n (lt_of_not_ge (fun h => hn (Finset.mem_Icc.mpr ⟨hp,Nat.le_floor h⟩)))

theorem pair_cube (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    pair w T k n (kap 2) =
      pair w T k n Period.weight - pair w T k n (conv 2 0) - 2 * pair w T k n (conv 1 1) := by
  have hc := W_summable w hk hn hT db_kap3
  have h20 := W_summable w hk hn hT (db_conv (i:=2) (j:=0) le_rfl (by decide))
  have h11 := W_summable w hk hn hT (db_conv (i:=1) (j:=1) (by decide) le_rfl)
  have he : pair w T k n (kap 2) + pair w T k n (conv 2 0) + 2 * pair w T k n (conv 1 1)
      = pair w T k n Period.weight := by
    unfold pair
    rw [← hc.tsum_add h20,← tsum_mul_left,← (hc.add h20).tsum_add (h11.mul_left 2)]
    refine tsum_congr fun m => ?_
    simp only [Pi.add_apply,short_cube,Period.weight]
    push_cast; ring
  rw [← he]
  ring

theorem row_cube (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (θ₁ : ℝ) (a : ℕ → ℝ) :
    row w T (Krange θ₁ T) a (kap 2) k =
      row w T (Krange θ₁ T) a Period.weight k - row w T (Krange θ₁ T) a (conv 2 0) k -
      2*row w T (Krange θ₁ T) a (conv 1 1) k := by
  unfold row
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [pair_cube w hT hk (one_le_of_mem_Krange hn)]
  ring

theorem mass_low (w : Weight) {θ θ₁ M : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ θ₁)
    (hθ₁ : θ₁ < 1/2) (hM : 0 ≤ M) {G : ℕ → ℝ} (hG : G=BHB.MT.kap2 ∨ G=kap 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : ℕ → ℝ), a 0=0 → (∀ n, |a n| ≤ M) → SuppLe (T^θ₁) a →
      mass θ T (row w T (Krange θ₁ T) a G) ≤ C*T := by
  obtain ⟨K,hK,hs⟩ := dev_low w (hθ₀.trans_le hθ) hθ₁ hM
  obtain ⟨L,hL,hl⟩ := short_log w (hθ.trans_lt hθ₁) hθ₁ hM
  refine ⟨L+6*K,by positivity,?_⟩
  filter_upwards [hs,hl,eventually_ge_atTop 1] with T hsT hlT hT
  have hT₀ := zero_lt_one.trans_le hT
  intro a ha hb hc
  let S := Krange θ₁ T
  have hpos : ∀ n ∈ S, 1 ≤ n := fun _ hn => one_le_of_mem_Krange hn
  have hrow (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 1) :
      mass θ T (row w T S a (conv i j)) ≤ K*T + K*T := by
    apply (row_mass_le_dev w hθ hT hpos hM zero_le_one (by decide : 1 ≤ 4)
      (db1_bounded hM ha hb) (db_conv hi hj) (cutoff_support ha hc)).trans
    exact add_le_add (hsT a ha hb hc i j hi hj 1 (Or.inl rfl))
      (hsT a ha hb hc i j hi hj (-1) (Or.inr rfl))
  rcases hG with rfl | rfl
  · rw [← conv01]
    apply (hrow 0 1 (by decide) le_rfl).trans
    nlinarith only [mul_nonneg hK hT₀.le,mul_nonneg hL hT₀.le]
  · have he : mass θ T (row w T S a (kap 2)) = mass θ T (fun k =>
        row w T S a Period.weight k - row w T S a (conv 2 0) k -
        2*row w T S a (conv 1 1) k) :=
      mass_congr fun k hk _ => row_cube w hT₀ (one_le_of_mem_Krange hk) θ₁ a
    rw [he]
    apply (mass_sub _ _).trans
    have h2 : ∀ k ∈ Krange θ T, ‖(2:ℂ)‖ ≤ (2:ℝ) := by intros; norm_num
    apply (add_le_add ((mass_sub _ _).trans
      (add_le_add (hlT a hb) (hrow 2 0 le_rfl (by decide))))
      ((mass_mul_le h2 _).trans (mul_le_mul_of_nonneg_left (hrow 1 1 (by decide) le_rfl)
        (by norm_num)))).trans
    exact le_of_eq (by ring)

def low (θ₁ : ℝ) (a : ℝ → ℕ → ℝ) (T : ℝ) : ℕ → ℝ :=
  fun n => if (n:ℝ) ≤ T^θ₁ then a T n else 0

theorem row_bound (w : Weight) {θ h : ℝ} (hθ0 : 0 < θ) (hθ12 : θ < 1/2) (hh1 : h < 1)
    {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T))
    {G : ℕ → ℝ} (hG : G=BHB.MT.kap2 ∨ G=kap 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      mass θ T (row w T (Krange h T) (a T) G) ≤ C*T := by
  let θ₁ := cutθ θ h
  obtain ⟨C₀,hC₀,h₀⟩ := mass_low w hθ0 (lt_cutθ hθ12 hh1).le (cutθ_lt hθ12 hh1) hM hG
  obtain ⟨C₁,hC₁,h₁⟩ := dev_high w hθ0 hθ12 hh1 hM a ha hG 1 (Or.inl rfl)
  obtain ⟨C₂,hC₂,h₂⟩ := dev_high w hθ0 hθ12 hh1 hM a ha hG (-1) (Or.inr rfl)
  refine ⟨C₀+(C₁+C₂),by positivity,?_⟩
  filter_upwards [ha,h₀,h₁,h₂,eventually_gt_atTop 1] with T haT h₀T h₁T h₂T hT
  have hb := abs_label_le hh1 hM hT haT
  have hs (n : ℕ) (hn : n ∉ Krange h T) : a T n=0 := by
    by_contra he
    obtain ⟨h1,h2,_⟩ := haT.supp n he
    exact hn (Finset.mem_Icc.mpr ⟨h1,Nat.le_floor h2⟩)
  have hz : a T 0=0 := hs 0 (by simp [Krange])
  have hlb (n : ℕ) : |low θ₁ a T n| ≤ M := by unfold low; split_ifs; exact hb n; rwa [abs_zero]
  have hhb (n : ℕ) : |high θ₁ a T n| ≤ M := by unfold high; split_ifs; exact hb n; rwa [abs_zero]
  have hlz : low θ₁ a T 0=0 := by simp [low,hz]
  have hhz : high θ₁ a T 0=0 := by simp [high,hz]
  have hls (n : ℕ) (hn : n ∉ Krange h T) : low θ₁ a T n=0 := by simp [low,hs n hn]
  have hhs (n : ℕ) (hn : n ∉ Krange h T) : high θ₁ a T n=0 := by simp [high,hs n hn]
  have hcut : SuppLe (T^θ₁) (low θ₁ a T) := fun n hn => ite_eq_right hn.not_ge
  have he : row w T (Krange h T) (a T) G = fun k =>
      row w T (Krange h T) (low θ₁ a T) G k + row w T (Krange h T) (high θ₁ a T) G k := by
    funext k
    unfold row
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hm : (n:ℝ) ≤ T^θ₁
    · simp [low,high,hm,hm.not_gt]
    · simp [low,high,hm,lt_of_not_ge hm]
  rw [he,row_support w T G hls (cutoff_support hlz hcut),add_mul,add_mul]
  apply (mass_add _ _).trans
  refine add_le_add (h₀T _ hlz hlb hcut) ?_
  have hd : ∃ i : ℕ, 1 ≤ i ∧ DB i 1 G := by
    rcases hG with rfl | rfl
    · exact ⟨2,by decide,D9.LongDevAux.DB_kap2⟩
    · exact ⟨3,by decide,db_kap3⟩
  obtain ⟨i,hi,hdb⟩ := hd
  exact (row_mass_le_dev w (le_thetaP θ h) hT.le (fun _ hn => one_le_of_mem_Krange hn)
    hM zero_le_one hi (db1_bounded hM hhz hhb) hdb hhs).trans (add_le_add h₁T h₂T)


/-- The unsigned Poisson divisor coefficient. The entire reflected term
    carries a minus sign in the explicit formula. -/
def dualWeight (k n m : ℕ) : ℝ :=
  ∑ q ∈ m.divisors, Λ q * (Real.log q + Real.log n - Real.log k)^2

def D (k n : ℕ) := Real.log k - Real.log n

theorem dualWeight_eq (k n m : ℕ) :
    dualWeight k n m = D k n ^ 2 * D9.LongDevAux.lgf m -
      2 * D k n * BHB.MT.kap2 m + kap 2 m := by
  have h : dualWeight k n m = -dual 2 m (D k n) := by
    rw [dualWeight,dual,neg_neg]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold D
    ring
  have h' : BHB.MT.kap2 m = kap 1 m := by simp [BHB.MT.kap2,kap]
  rw [h,h',dual_two,D9.LongDevAux.lgf]
  ring

theorem dual_pair (w : Weight) {T : ℝ} (hT : 0 < T)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    pair w T k n (dualWeight k n) =
      ((D k n ^ 2:ℝ):ℂ) * D9.LongDevAux.Jk w T k n -
      ((2 * D k n:ℝ):ℂ) * pair w T k n BHB.MT.kap2 + pair w T k n (kap 2) := by
  have hl := W_summable w hk hn hT D9.LongDevAux.DB_lgf
  have h2 := W_summable w hk hn hT D9.LongDevAux.DB_kap2
  have h3 := W_summable w hk hn hT db_kap3
  have he : D9.LongDevAux.Jk w T k n = pair w T k n D9.LongDevAux.lgf :=
    (pair_split w hk hn hT D9.LongDevAux.DB_lgf).symm
  rw [he]
  unfold pair
  rw [← tsum_mul_left,← tsum_mul_left,← (hl.mul_left _).tsum_sub (h2.mul_left _),
    ← ((hl.mul_left _).sub (h2.mul_left _)).tsum_add h3]
  refine tsum_congr fun m => ?_
  simp only [Pi.sub_apply,dualWeight_eq]
  push_cast
  ring

def mixedRow (w : Weight) (h T : ℝ) (a : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ Krange h T, (a n:ℂ) * pair w T k n (dualWeight k n)

theorem mixedRow_eq (w : Weight) (h : ℝ) {T : ℝ} (hT : 1 < T)
    (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    mixedRow w h T a k =
    (∑ n ∈ Krange h T, ((a n * D k n ^ 2:ℝ):ℂ) * D9.LongDevAux.Jk w T k n)
      - ((2 * Real.log k:ℝ):ℂ) * row w T (Krange h T) a BHB.MT.kap2 k
      + ((2 * Real.log T:ℝ):ℂ) * row w T (Krange h T) (fun n => un T n * a n) BHB.MT.kap2 k
      + row w T (Krange h T) a (kap 2) k := by
  unfold mixedRow row
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [dual_pair w (zero_lt_one.trans hT) hk (one_le_of_mem_Krange hn)]
  unfold un D
  push_cast
  have hl : (Real.log T:ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hT).ne'
  field_simp
  <;> ring

theorem mixed_bound (w : Weight) {θ h : ℝ} (hθ0 : 0 < θ) (hθ12 : θ < 1/2) (hh1 : h < 1)
    {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      mass θ T (mixedRow w h T (a T)) ≤ C*T*Real.log T := by
  let b := fun (T : ℝ) (n : ℕ) => un T n * a T n
  have hb : ∀ᶠ T : ℝ in atTop, CondN h R (2*M) T (b T) := by
    filter_upwards [ha,eventually_gt_atTop 1] with T h1 h2
    exact normalized_label hh1 hM h2 h1
  obtain ⟨A,hA,h₀⟩ := log_part w hθ0 hθ12 hh1 hM
  obtain ⟨B,hB,h₁⟩ := row_bound w hθ0 hθ12 hh1 hM a ha (Or.inl rfl)
  obtain ⟨C,hC,h₂⟩ := row_bound w hθ0 hθ12 hh1 (by positivity) b hb (Or.inl rfl)
  obtain ⟨E,hE,h₃⟩ := row_bound w hθ0 hθ12 hh1 hM a ha (Or.inr rfl)
  refine ⟨A+2*B+2*C+E,by positivity,?_⟩
  filter_upwards [ha,h₀,h₁,h₂,h₃,eventually_ge_atTop (Real.exp 1)] with T haT h₀T h₁T h₂T h₃T he
  have hT0 := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have hL0 := zero_lt_one.trans_le hL
  have hT := (Real.log_pos_iff hT0.le).mp hL0
  have hkr {x : ℝ} (hx : x < 1) {k : ℕ} (hk : k ∈ Krange x T) : Real.log k ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast one_le_of_mem_Krange hk)
      ((le_of_mem_Krange hT0.le hk).trans
        ((Real.rpow_le_rpow_of_exponent_le hT.le hx.le).trans_eq (Real.rpow_one T)))
  have hθ1 : θ < 1 := by linarith only [hθ12]
  let z := fun k n => a T n * D k n ^ 2
  have hz : ∀ k ∈ Krange θ T, ∀ n ∈ Krange h T, |z k n| ≤ M * Real.log T^2 := by
    intro k hk n hn
    have hd : |D k n| ≤ Real.log T := by
      rw [D,abs_le]
      constructor <;> linarith only [hkr hθ1 hk,hkr hh1 hn,Real.log_natCast_nonneg k,
        Real.log_natCast_nonneg n]
    rw [show z k n = a T n * D k n ^ 2 by rfl,abs_mul,abs_pow]
    exact mul_le_mul (abs_label_le hh1 hM hT haT n)
      (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity) hM
  have hk' : ∀ k ∈ Krange θ T, ‖((2 * Real.log k:ℝ):ℂ)‖ ≤ 2*Real.log T := by
    intro k hk
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity [Real.log_natCast_nonneg k])]
    linarith only [hkr hθ1 hk]
  have hT' : ∀ _k ∈ Krange θ T, ‖((2 * Real.log T:ℝ):ℂ)‖ ≤ 2*Real.log T := by
    intro k hk
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have heq := mass_congr (θ:=θ) (T:=T) (fun k hk _ =>
    mixedRow_eq w h hT (a T) (one_le_of_mem_Krange hk))
  rw [heq]
  apply (mass_add _ _).trans
  apply (add_le_add ((mass_add _ _).trans
    (add_le_add ((mass_sub _ _).trans
      (add_le_add (h₀T z hz) ((mass_mul_le hk' _).trans
        (mul_le_mul_of_nonneg_left h₁T (by positivity)))))
      ((mass_mul_le hT' _).trans (mul_le_mul_of_nonneg_left h₂T (by positivity))))) h₃T).trans
  nlinarith only [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ A*T),
    mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ E*T)]

end Mixed979.Residual
end
