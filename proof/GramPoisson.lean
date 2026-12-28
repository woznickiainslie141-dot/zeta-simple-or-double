import GramOrdered
import Batteries.Tactic.OpenPrivate
section


/- SPDX-License-Identifier: Apache-2.0
   Adapts Kristian Muri Knausgård, STVA217, 25 December 2026,
   https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
   part 16. The exponential sums use an arbitrary real kernel, assuming
   the two one-sided admissibility conditions. This permits logarithms
   of the weight variable in both derivative orders. -/

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
open BHB BHB.Arith BHB.Arith.Asm
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Gram979

def BiAdm (w : ℝ → ℝ) : Prop :=
  ∀ ⦃s : ℤ⦄, s = 1 ∨ s = -1 → Adm (hside w s)

theorem BiAdm.decay {w : ℝ → ℝ} (hw : BiAdm w) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |w x| ≤ C / (1 + |x|)^n := by
  obtain ⟨Cp, hp, hP⟩ := (hw (s := 1) (Or.inl rfl)).decay' n
  obtain ⟨Cm, hm, hM⟩ := (hw (s := -1) (Or.inr rfl)).decay' n
  refine ⟨max Cp Cm, hp.trans_le (le_max_left _ _), fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · have h : |w x| ≤ Cp / (1 + |x|)^n := by
      simpa [abs_of_nonneg hx, hside] using hP x hx
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h : |w x| ≤ Cm / (1 + |x|)^n := by
      simpa [abs_of_nonpos hx, hside, sub_eq_add_neg] using hM (-x) (neg_nonneg.mpr hx)
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem biAdm_weight (w : Weight) : BiAdm w.h := fun _ hs => adm_hside w hs

theorem adm_summable_Dev (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun u : ℕ =>
      ‖(a u : ℂ) * (cdev k s u * (w ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))‖ := by
  obtain ⟨C, hC0, hC⟩ := hw.decay 2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < 2 * π / (k * T) := by positivity
  have hsum := (DB.summable_decay ha hc).mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun u => norm_nonneg _) (fun u => ?_) hsum
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := Reduce.norm_cdev_le k s u
  have h2 := hC ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T))
  have hsabs : |(s : ℝ)| = 1 := by
    rcases hs with rfl | rfl <;> simp
  have h3 : |(s : ℝ) * (2 * π * ((u : ℝ) / k) / T)| = 2 * π / (k * T) * u := by
    rw [abs_mul, hsabs, one_mul, abs_of_nonneg (by positivity)]
    field_simp
  rw [h3] at h2
  have h4 : 0 ≤ C / (1 + 2 * π / (k * T) * u) ^ 2 := by positivity
  calc |a u| * (‖cdev k s u‖ * |w ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T))|)
      ≤ |a u| * (2 * (C / (1 + 2 * π / (k * T) * u) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    _ = 2 * C * (|a u| / (1 + 2 * π / (k * T) * u) ^ 2) := by ring

theorem adm_Dev_eq_sum_DevG (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Dev w T a k s = ∑ g ∈ k.divisors, DevG w T a k s g := by
  have hk0 : k ≠ 0 := by omega
  have hsum : Summable (fun u : ℕ =>
      (a u : ℂ) * (cdev k s u * (w ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))) :=
    (adm_summable_Dev w hw ha hk hT hs).of_norm
  set f : ℕ → ℂ := fun u =>
    (a u : ℂ) * (cdev k s u * (w ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) with hf
  have h1 : ∀ u, f u = ∑ g ∈ k.divisors, if Nat.gcd u k = g then f u else 0 := by
    intro u
    rw [Finset.sum_ite_eq, if_pos (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u k, hk0⟩)]
  have hsg : ∀ g ∈ k.divisors, Summable (fun u => if Nat.gcd u k = g then f u else 0) := by
    intro g _
    have h := hsum.indicator {u : ℕ | Nat.gcd u k = g}
    refine h.congr fun u => ?_
    simp [Set.indicator]
  have hDev : Dev w T a k s = ∑' u : ℕ, f u := rfl
  rw [hDev, tsum_congr h1, Summable.tsum_finsetSum hsg]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, zero_mul]))
  have hK0 : K ≠ 0 := fun h => hk0 (by rw [h, mul_zero])
  have hinj : Function.Injective (fun m : ℕ => g * m) :=
    fun m m' h => Nat.eq_of_mul_eq_mul_left hg0 h
  have hsupp : Function.support (fun u => if Nat.gcd u (g * K) = g then f u else 0)
      ⊆ Set.range (fun m : ℕ => g * m) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases h : Nat.gcd u (g * K) = g
    · obtain ⟨m, hm⟩ : g ∣ u := h ▸ Nat.gcd_dvd_left u (g * K)
      exact ⟨m, hm.symm⟩
    · rw [if_neg h] at hu
      exact absurd rfl hu
  rw [← hinj.tsum_eq hsupp]
  unfold DevG
  rw [Nat.mul_div_cancel_left K hg0]
  refine tsum_congr fun m => ?_
  have hiff : Nat.gcd (g * m) (g * K) = g ↔ Nat.Coprime m K := by
    rw [Nat.gcd_mul_left, Nat.Coprime]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [h, mul_one])
    · intro h
      rw [h, mul_one]
  by_cases hc : Nat.Coprime m K
  · rw [if_pos (hiff.mpr hc), if_pos hc, hf]
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
    have : ((g * m : ℕ) : ℝ) / ((g * K : ℕ) : ℝ) = (m : ℝ) / (K : ℝ) := by
      push_cast
      field_simp
    simp only [this]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
open scoped Classical in
theorem adm_DevG_eq (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k g K : ℕ} [NeZero K]
    (hk : g * K = k) (hg : 1 ≤ g) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    DevG w T a k s g = (1 / (Nat.totient K : ℂ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
        gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s : ℤ) : ZMod K) *
          TW0 (hside w s) (rd a g 1) (2 * π / ((K : ℝ) * T)) χ := by
  subst hk
  have hg0 : 0 < g := hg
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hH := hw hs
  have hb : DB s₀ (|B| * ((1 + Real.log g) ^ s₀ * dtau s₀ g)) (rd a g 1) :=
    DB.rd (Reduce.DB_abs_const ha) (abs_nonneg B) hg 1
  have hc : 0 < 2 * π / ((K : ℝ) * T) := by positivity
  unfold DevG
  rw [Nat.mul_div_cancel_left K hg0]
  have hterm : ∀ m : ℕ, (if Nat.Coprime m K then
      (a (g * m) : ℂ) * (cdev (g * K) s (g * m) *
        (w ((s : ℝ) * (2 * π * ((m : ℝ) / ((K : ℕ) : ℝ)) / T)) : ℂ)) else 0)
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ K)).filter (fun χ => χ ≠ 1),
          ((1 / (Nat.totient K : ℂ)) * (gaussSum χ⁻¹ ZMod.stdAddChar * χ ((s : ℤ) : ZMod K))) *
            ((rd a g 1 m : ℂ) * χ (m : ZMod K) *
              (hside w s (2 * π / ((K : ℝ) * T) * m) : ℂ)) := by
    intro m
    have hrd : rd a g 1 m = a (g * m) := by
      unfold rd
      rw [if_pos (Nat.coprime_one_right m)]
    have harg : (s : ℝ) * (2 * π * ((m : ℝ) / ((K : ℕ) : ℝ)) / T)
        = (s : ℝ) * (2 * π / ((K : ℝ) * T) * m) := by ring
    by_cases hm : Nat.Coprime m K
    · rw [if_pos hm, cdev_eq_sum_char rfl hg hm hs, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hrd]
      unfold hside
      rw [harg]
      push_cast
      rw [map_mul]
      ring
    · rw [if_neg hm]
      symm
      refine Finset.sum_eq_zero fun χ _ => ?_
      have h0 : χ (m : ZMod K) = 0 :=
        MulChar.map_nonunit χ (fun h => hm ((ZMod.isUnit_iff_coprime m K).mp h))
      rw [h0]
      ring
  rw [tsum_congr hterm, Summable.tsum_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun χ _ => ?_
    rw [tsum_mul_left]
    unfold TW0
    ring
  · intro χ _
    exact ((summable_TW0 hH hb hc χ).of_norm).mul_left _

open scoped Classical in
theorem adm_norm_Dev_le (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ‖Dev w T a k s‖ ≤ ∑ g ∈ k.divisors, ∑ q ∈ (k / g).divisors.filter (fun q => 1 < q),
      (Real.sqrt q / (Nat.totient (k / g) : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖TW0 (hside w s) (rd a g (k / g / q))
            (2 * π / ((q : ℝ) * ((k / g / q : ℕ) : ℝ) * T)) ψ‖ := by
  have hk0 : k ≠ 0 := by omega
  rw [adm_Dev_eq_sum_DevG w hw ha hk hT hs]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun g hg => ?_)
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h => hk0 (by rw [h, zero_mul]))
  have hK0 : K ≠ 0 := fun h => hk0 (by rw [h, mul_zero])
  have : NeZero K := ⟨hK0⟩
  rw [Nat.mul_div_cancel_left K hg0, adm_DevG_eq w hw ha rfl hg0 hT hs, norm_mul]
  have hnorm : ‖(1 / (Nat.totient K : ℂ))‖ = 1 / (Nat.totient K : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnorm]
  have hR : ∑ q ∈ K.divisors.filter (fun q => 1 < q),
      (Real.sqrt q / (Nat.totient K : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖TW0 (hside w s) (rd a g (K / q))
            (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖
      = (1 / (Nat.totient K : ℝ)) * ∑ q ∈ K.divisors.filter (fun q => 1 < q),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Real.sqrt q * ‖TW0 (hside w s) (rd a g (K / q))
            (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [hR]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (sum_char_le_sum_primitive K
    (fun q ψ => Real.sqrt q * ‖TW0 (hside w s) (rd a g (K / q))
      (2 * π / ((q : ℝ) * ((K / q : ℕ) : ℝ) * T)) ψ‖) (fun q ψ => by positivity))
  refine Finset.sum_le_sum fun χ _ => ?_
  have hq : χ.conductor ∣ K := DirichletCharacter.conductor_dvd_level χ
  have hcast : (χ.conductor : ℝ) * ((K / χ.conductor : ℕ) : ℝ) = (K : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hq]
  have h1 : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
    have h := norm_gaussSum_le_sqrt_conductor K χ⁻¹
    rwa [DirichletCharacter.conductor_inv] at h
  have h2 : ‖χ ((s : ℤ) : ZMod K)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  rw [norm_mul, norm_mul, TW0_eq_primitive]
  simp only [hcast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ ((s : ℤ) : ZMod K)‖
      ≤ Real.sqrt χ.conductor * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt χ.conductor := mul_one _

open scoped Classical in
theorem adm_DevSum_le_triple (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {θ T : ℝ}
    (hT : 1 ≤ T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    DevSum w θ T a s ≤ ∑ g ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, ∑ r ∈ Finset.Icc 1 ⌊T ^ θ⌋₊,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
              ‖TW0 (hside w s) (rd a g r) (2 * π / (q * r * T)) ψ‖) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  unfold DevSum Krange ymol
  exact Reduce.triple_sum_le ⌊T ^ θ⌋₊ (fun k => ‖Dev w T a k s‖)
    (fun g r q => ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun ψ => ψ.IsPrimitive),
      ‖TW0 (hside w s) (rd a g r) (2 * π / ((q : ℝ) * (r : ℝ) * T)) ψ‖)
    (fun g r q => Finset.sum_nonneg fun ψ _ => norm_nonneg _)
    (fun k hk => adm_norm_Dev_le w hw ha (Finset.mem_Icc.mp hk).1 hT0 hs)

theorem adm_DevSum_le_aux (w : ℝ → ℝ) (hw : BiAdm w) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (e₁ e₂ : ℕ)
    (he₁ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 16 / n ≤ (1 + Real.log N) ^ e₁)
    (he₂ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 9 / n ≤ (1 + Real.log N) ^ e₂)
    {T : ℝ} (hT : Real.exp 2 ≤ T) (a : ℕ → ℝ) {s₀ : ℕ} {B A K₁ K₂ : ℝ} (ha : DB s₀ B a)
    (hA : 1 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hSC : SCU θ (hside w s) T A a K₁)
    (hLC : LCU θ (hside w s) T a K₂) :
    DevSum w θ T a s ≤ 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) *
      (K₁ * Real.log T ^ (2 * A)
        + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hL2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL0 : 0 ≤ Real.log T := by linarith only [hθ, hθ', hL2]
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith only [hT, hθ, hθ', this]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = K₁ * Real.log T ^ (2 * A)
      + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    have h1 : 0 ≤ Real.log T ^ (2 * A) := Real.rpow_nonneg hL0 _
    have h2 : 0 ≤ Real.log T ^ (-(A / 2)) := Real.rpow_nonneg hL0 _
    have h3 : 0 ≤ T ^ (-eps θ) := Real.rpow_nonneg hT0.le _
    positivity
  rw [← hU]
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = ⌊T ^ θ⌋₊ := ⟨_, rfl⟩
  have h0 : DevSum w θ T a s ≤ ∑ g ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, ∑ r ∈ Finset.Icc 1 ⌊T ^ θ⌋₊,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w s) (rd a g r) r T q := adm_DevSum_le_triple w hw ha (θ := θ) hT1 hs
  rw [← hY] at h0
  refine h0.trans ?_
  have hterm : ∀ g ∈ Finset.Icc 1 Y, ∀ r ∈ Finset.Icc 1 Y,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w s) (rd a g r) r T q
        ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) := by
    intro g hg r hr
    rw [Finset.mem_Icc] at hg hr
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hφ : (0 : ℝ) < (Nat.totient r : ℝ) := by
      have : 0 < Nat.totient r := Nat.totient_pos.mpr hr.1
      exact_mod_cast this
    have h1 : ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w s) (rd a g r) r T q
        = ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      have hq0 : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      rw [rpow_neg_three_halves hq0]
      ring
    have h2 := inner_q_sum_le hθ hθ' (hside w s) hT a hA hK₁ hK₂ hSC hLC hg.1 hr.1
    rw [← hU, ← hY] at h2
    rw [h1]
    have h3 : r / (Nat.totient r : ℝ) ≤ dtau 2 r := div_totient_le hr.1
    have h4 : 0 ≤ dtau 2 g ^ 16 := pow_nonneg (dtau_nonneg 2 g) 16
    have h5 : 0 ≤ dtau 2 r ^ 8 := pow_nonneg (dtau_nonneg 2 r) 8
    have h6 : dtau 2 r ^ 8 / (Nat.totient r : ℝ) ≤ dtau 2 r ^ 9 / r := by
      rw [div_le_div_iff₀ hφ hr0]
      rw [div_le_iff₀ hφ] at h3
      calc dtau 2 r ^ 8 * (r : ℝ) ≤ dtau 2 r ^ 8 * (dtau 2 r * (Nat.totient r : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 h5
        _ = dtau 2 r ^ 9 * (Nat.totient r : ℝ) := by ring
    calc (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q)
        ≤ (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) * (6 * (wt g r * (r * T)) * U) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 8 / (Nat.totient r : ℝ)) * (6 * T * U)) := by
          unfold wt
          field_simp
      _ ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h6 (by positivity)) (div_nonneg h4 hg0.le)
  have hlogY : 1 + Real.log (Y : ℝ) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos Y with h0' | hpos
    · rw [h0']
      simp only [Nat.cast_zero, Real.log_zero, add_zero]
      linarith only [hL2, hθ, hθ']
    · have hYr : (0 : ℝ) < Y := by exact_mod_cast hpos
      have h1 : (Y : ℝ) ≤ T ^ θ := by
        rw [hY]
        exact Nat.floor_le (Real.rpow_nonneg hT0.le θ)
      have h2 := Real.log_le_log hYr h1
      rw [Real.log_rpow hT0] at h2
      have h3 : θ * Real.log T ≤ 1 / 2 * Real.log T := mul_le_mul_of_nonneg_right hθ'.le hL0
      linarith only [h2, h3, hL2]
  have hlogY0 : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_natCast_nonneg Y
    linarith only [hθ, hθ', this]
  have hS1 : ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g ≤ Real.log T ^ e₁ :=
    (he₁ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₁)
  have hS2 : ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r ≤ Real.log T ^ e₂ :=
    (he₂ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₂)
  have hS1nn : 0 ≤ ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g :=
    Finset.sum_nonneg fun g _ => div_nonneg (pow_nonneg (dtau_nonneg 2 g) 16) (Nat.cast_nonneg g)
  have hS2nn : 0 ≤ ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r :=
    Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (dtau_nonneg 2 r) 9) (Nat.cast_nonneg r)
  have h6TU : 0 ≤ 6 * T * U := by positivity
  calc ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
        (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
            Xq (hside w s) (rd a g r) r T q
      ≤ ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
          (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun r hr => hterm g hg r hr
    _ = (∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g) *
          ((∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r) * (6 * T * U)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.log T ^ e₁ * (Real.log T ^ e₂ * (6 * T * U)) :=
        mul_le_mul hS1 (mul_le_mul_of_nonneg_right hS2 h6TU)
          (mul_nonneg hS2nn h6TU) (pow_nonneg hL0 e₁)
    _ = 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) * U := by ring

theorem adm_DevSum_le_of_SCU_LCU (w : ℝ → ℝ) (hw : BiAdm w) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (C₀ T₀ : ℝ) (c₁ : ℕ), 0 < C₀ ∧ ∀ T ≥ T₀, ∀ (a : ℕ → ℝ) (s₀ : ℕ) (B A K₁ K₂ : ℝ),
      DB s₀ B a → 1 ≤ A → 0 ≤ K₁ → 0 ≤ K₂ → SCU θ (hside w s) T A a K₁ →
      LCU θ (hside w s) T a K₂ →
      DevSum w θ T a s ≤ C₀ * T * Real.log T ^ c₁ *
        (K₁ * Real.log T ^ (2 * A)
          + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  refine ⟨6, Real.exp 2, 2 ^ 16 + 2 ^ 9, by norm_num,
    fun T hT a s₀ B A K₁ K₂ ha hA hK₁ hK₂ hSC hLC => ?_⟩
  have h := adm_DevSum_le_aux w hw hθ hθ' hs (2 ^ 16) (2 ^ 9) (fun N => sum_dtau_pow_div_le 2 16 N)
    (fun N => sum_dtau_pow_div_le 2 9 N) hT a ha hA hK₁ hK₂ hSC hLC
  rw [← pow_add] at h
  exact h
theorem adm_DevSum_seqA_le (w : ℝ → ℝ) (hw : BiAdm w) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ) (s : ℤ),
      DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      (s = 1 ∨ s = -1) → DevSum w θ T (seqA F is j) s ≤ C * T / Real.log T := by
  have key : ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ C T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (F : ℕ → ℝ)
      (is : List ℕ) (j : ℕ), DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) →
      j ≤ 1 → DevSum w θ T (seqA F is j) s ≤ C * T / Real.log T := by
    intro s hs
    have hH := hw hs
    obtain ⟨C₀, T₀, c₁, hC₀, h5⟩ := adm_DevSum_le_of_SCU_LCU w hw hθ hθ' hs
    obtain ⟨CL, TL, c, hCL, hLC⟩ := LCU_seqA hθ hθ' (hside w s) hH
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * ((c₁ : ℝ) + c + 2) := ⟨_, rfl⟩
    have hc₁0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hA1 : 1 ≤ A := by
      rw [hAdef]
      linarith only [hθ, hθ']
    obtain ⟨B', hB'def⟩ : ∃ B' : ℝ, B' = 2 * A + c₁ + 1 := ⟨_, rfl⟩
    have hB'0 : 0 < B' := by
      rw [hB'def]
      linarith only [hAdef, hθ, hθ']
    obtain ⟨CS, TS, hCS, hSC⟩ := SCU_seqA hθ hθ' (hside w s) hH A B' (by linarith only [hθ, hθ', hAdef]) hB'0
    have hε : 0 < eps θ := by
      unfold eps
      linarith only [hθ']
    obtain ⟨TE, hTE3, hE⟩ := eventually_rpow_neg_mul_log_pow_le hε (c₁ + c + 2)
    refine ⟨C₀ * (CS + 2 * CL), max (max T₀ TL) (max TS TE),
      le_trans hTE3 (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun T hT F is j hF hsupp his his' hj => ?_⟩
    have hT₀ : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTL : TL ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hTS : TS ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have hTE : TE ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hT3 : 3 ≤ T := le_trans hTE3 hTE
    have hT0 : 0 < T := by linarith only [hTE, hTE3, hθ, hθ']
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT3
    have hL0 : 0 < Real.log T := by linarith only [hL1, hθ, hθ']
    have hSC' := hSC T hTS F is j hF hsupp his his' hj
    have hLC' := hLC T hTL F is j hF hsupp his his' hj
    have hK₁ : 0 ≤ CS / Real.log T ^ B' := div_nonneg hCS.le (Real.rpow_nonneg hL0.le _)
    have hK₂ : 0 ≤ CL * Real.log T ^ c := mul_nonneg hCL.le (pow_nonneg hL0.le c)
    have h := h5 T hT₀ (seqA F is j) 7 1 A (CS / Real.log T ^ B') (CL * Real.log T ^ c)
      (DB_seqA hF his his' hj) hA1 hK₁ hK₂ hSC' hLC'
    refine h.trans ?_
    have hE' := hE T hTE
    rw [pow_add, pow_add] at hE'
    have hB' : Real.log T ^ B' = Real.log T ^ (2 * A) * Real.log T ^ c₁ * Real.log T := by
      rw [hB'def, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_natCast, Real.rpow_one]
    have hA2 : Real.log T ^ (-(A / 2))
        = (Real.log T ^ c₁ * Real.log T ^ c * Real.log T ^ 2)⁻¹ := by
      have e : A / 2 = ((c₁ + c + 2 : ℕ) : ℝ) := by
        rw [hAdef]
        push_cast
        ring
      rw [Real.rpow_neg hL0.le, e, Real.rpow_natCast, pow_add, pow_add]
    rw [hB', hA2]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log T ^ (2 * A) := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]
      exact Real.rpow_pos_of_pos hL0 _
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.log T ^ c₁ := ⟨_, rfl⟩
    have hp0 : 0 < p := by
      rw [hp]
      exact pow_pos hL0 _
    obtain ⟨pc, hpc⟩ : ∃ pc : ℝ, pc = Real.log T ^ c := ⟨_, rfl⟩
    have hpc0 : 0 < pc := by
      rw [hpc]
      exact pow_pos hL0 _
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = T ^ (-eps θ) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      exact Real.rpow_nonneg hT0.le _
    rw [← hp, ← hpc, ← hδ] at hE'
    rw [← hx, ← hp, ← hpc, ← hδ]
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
    rw [← hL] at hE' hL0 hL1 ⊢
    have e1 : p * (CS / (x * p * L) * x) = CS / L := by
      field_simp
    have e2 : p * (CL * pc * (p * pc * L ^ 2)⁻¹) = CL / L ^ 2 := by
      field_simp
    have e3 : p * (CL * pc * (δ * L)) = CL * (δ * (p * pc * L ^ 2)) / L := by
      field_simp
    have b2 : CL / L ^ 2 ≤ CL / L :=
      div_le_div_of_nonneg_left hCL.le hL0 (by nlinarith only [hL1])
    have b3 : CL * (δ * (p * pc * L ^ 2)) / L ≤ CL / L :=
      div_le_div_of_nonneg_right (by nlinarith only [hCL, hE', hθ, hθ']) hL0.le
    have hCT : 0 ≤ C₀ * T := mul_nonneg hC₀.le hT0.le
    calc C₀ * T * p * (CS / (x * p * L) * x + CL * pc * ((p * pc * L ^ 2)⁻¹ + δ * L))
        = C₀ * T * (p * (CS / (x * p * L) * x) + p * (CL * pc * (p * pc * L ^ 2)⁻¹)
            + p * (CL * pc * (δ * L))) := by ring
      _ = C₀ * T * (CS / L + CL / L ^ 2 + CL * (δ * (p * pc * L ^ 2)) / L) := by
          rw [e1, e2, e3]
      _ ≤ C₀ * T * (CS / L + CL / L + CL / L) :=
          mul_le_mul_of_nonneg_left (by linarith only [b2, b3]) hCT
      _ = C₀ * (CS + 2 * CL) * T / L := by ring
  obtain ⟨Cp, Tp, hTp3, hp⟩ := key 1 (Or.inl rfl)
  obtain ⟨Cm, Tm, hTm3, hm⟩ := key (-1) (Or.inr rfl)
  refine ⟨max Cp Cm, max Tp Tm, fun T hT F is j s hF hsupp his his' hj hs => ?_⟩
  have hTp : Tp ≤ T := le_trans (le_max_left _ _) hT
  have hTm : Tm ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith only [hTp, hTp3, hθ, hθ']
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith only [hTp, hTp3, hθ, hθ'])
  rcases hs with rfl | rfl
  · refine (hp T hTp F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le) hL0.le
  · refine (hm T hTm F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le) hL0.le

end Gram979
end

end

section


/- SPDX-License-Identifier: Apache-2.0
   Mellin inversion for logarithmically modified weights. Portions extending
   the Fourier argument adapt STVA217 part 16, cited in GramDev.lean. -/

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real FourierTransform SchwartzMap
open BHB BHB.Arith BHB.Arith.WeightAux
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Gram979

def Moments (f : ℝ → ℝ) : Prop := ∀ q : ℕ, Integrable (fun v : ℝ => v^q * f v)

theorem Moments.zero {f : ℝ → ℝ} (hf : Moments f) : Integrable f := by
  simpa using hf 0

theorem Moments.mul_id {f : ℝ → ℝ} (hf : Moments f) : Moments (fun v => v * f v) := by
  intro q
  simpa only [pow_succ, mul_assoc] using hf (q+1)

theorem Moments.add {f g : ℝ → ℝ} (hf : Moments f) (hg : Moments g) :
    Moments (fun v => f v + g v) := by
  intro q
  simp only [mul_add]
  exact (hf q).add (hg q)

theorem Moments.const_mul {f : ℝ → ℝ} (hf : Moments f) (c : ℝ) :
    Moments (fun v => c * f v) := by
  intro q
  simpa only [mul_left_comm c] using (hf q).const_mul c

theorem poly_exp_bd (q : ℕ) (v : ℝ) :
    |v|^q ≤ (2 * (q:ℝ))^q * Real.exp (|v|/2) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst q
    simpa using Real.one_le_exp_iff.mpr (by positivity : 0 ≤ |v|/2)
  have hq : (0 : ℝ) < q := by exact_mod_cast h
  have ht : |v| ≤ 2 * (q:ℝ) * Real.exp (|v| / (2 * q)) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := pow_le_pow_left₀ (abs_nonneg v) ht q
  rw [mul_pow, ← Real.exp_nat_mul, show (q:ℝ) * (|v|/(2*q)) = |v|/2 by field_simp] at hh
  exact hh

theorem moments_of_exp_decay {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h : ∀ v, |f v| ≤ C * Real.exp (-|v|)) : Moments f := by
  intro q
  have he := integrable_exp_neg_abs.comp_mul_left' (show ((1:ℝ)/2) ≠ 0 by norm_num)
  refine Integrable.mono' (he.const_mul ((2 * (q:ℝ))^q * C))
    (by fun_prop : Continuous fun v : ℝ => v^q * f v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul (poly_exp_bd q v) (h v) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc
    (2 * (q:ℝ))^q * Real.exp (|v|/2) * (C * Real.exp (-|v|)) =
        ((2 * (q:ℝ))^q * C) * (Real.exp (|v|/2) * Real.exp (-|v|)) := by ring
    _ = _ := by rw [← Real.exp_add, show |v|/2 + -|v| = -(1/2 * |v|) by ring]

def SmoothMoments (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ Moments f ∧ ∃ g h : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧
    (∀ t, HasDerivAt g (h t) t) ∧ Moments g ∧ Moments h

theorem SmoothMoments.mul_id {f : ℝ → ℝ} (hf : SmoothMoments f) :
    SmoothMoments (fun t => t * f t) := by
  obtain ⟨hc,h0,g,h,hf,hg,h1,h2⟩ := hf
  refine ⟨contDiff_id.mul hc, h0.mul_id, fun t => f t + t * g t,
    fun t => g t + (g t + t * h t), ?_, ?_, h0.add h1.mul_id, h1.add (h1.add h2.mul_id)⟩
  · intro t
    simpa using (hasDerivAt_id t).fun_mul (hf t)
  · intro t
    simpa using (hf t).fun_add ((hasDerivAt_id t).fun_mul (hg t))

theorem SmoothMoments.mul_pow {f : ℝ → ℝ} (hf : SmoothMoments f) (q : ℕ) :
    SmoothMoments (fun t => t^q * f t) := by
  induction q with
  | zero => simpa using hf
  | succ q ih =>
    simpa only [pow_succ', mul_assoc] using ih.mul_id

theorem SmoothMoments.rep {f : ℝ → ℝ} (hf : SmoothMoments f) :
    ∃ G : ℝ → ℂ, Integrable G ∧ ∀ v : ℝ, (f v:ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * v) := by
  obtain ⟨hc,h0,g,h,hf,hg,h1,h2⟩ := hf
  have e1 : deriv (fun v => (f v:ℂ)) = fun v => (g v:ℂ) :=
    funext fun v => (hf v).ofReal_comp.deriv
  have e2 : deriv (fun v => (g v:ℂ)) = fun v => (h v:ℂ) :=
    funext fun v => (hg v).ofReal_comp.deriv
  apply fourier_rep (g := fun v => (f v:ℂ)) (Complex.ofRealCLM.contDiff.comp hc) h0.zero.ofReal
  · rw [e1]
    exact h1.zero.ofReal
  · rw [e1, e2]
    exact h2.zero.ofReal

theorem expAtom_moments_of_decay {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m) {psi : ℝ → ℝ}
    (hc : Continuous psi) (hpsi : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |psi x| ≤ C / (1 + |x|) ^ K) :
    Moments (expAtom (s : ℝ) m psi) := by
  obtain ⟨C1, hC1⟩ := hpsi 0
  obtain ⟨C2, hC2⟩ := hpsi (m + 1)
  have hC1' : ∀ x, |psi x| ≤ C1 := fun x => by
    have h := hC1 x
    rwa [pow_zero, div_one] at h
  refine moments_of_exp_decay (expAtom_continuous _ _ hc) (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · exact (expAtom_le_of_nonpos hm hC1' hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
theorem expAtom_weight_moments (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    Moments (expAtom (s : ℝ) m w.h) := by
  obtain ⟨C1, hC10, hC1⟩ := weight_abs_le_mul w
  obtain ⟨C2, hC2⟩ := w.h_decay (m + 1)
  have hc : Continuous w.h := (BHB.Arith.WeightAux.weight_contDiff w 0).continuous
  refine moments_of_exp_decay (expAtom_continuous _ _ hc) (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    have hX : 0 < Real.exp v := Real.exp_pos v
    have hX1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    have h1 := hC1 ((s : ℝ) * Real.exp v)
    rw [abs_sign_mul hs, abs_of_pos hX] at h1
    unfold expAtom
    rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonpos hv, neg_neg]
    calc Real.exp v ^ m * |w.h ((s : ℝ) * Real.exp v)|
        ≤ 1 * (C1 * Real.exp v) :=
          mul_le_mul (pow_le_one₀ hX.le hX1) h1 (abs_nonneg _) zero_le_one
      _ = C1 * Real.exp v := one_mul _
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
theorem smoothMoments_weight (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) (j : ℕ) :
    SmoothMoments (expAtom (s:ℝ) j w.h) := by
  obtain ⟨h', h'', hd1, hd2, hc2, hdec⟩ := weight_hasDerivAt_two w
  have hc1 : Continuous h' := continuous_iff_continuousAt.2 fun x => (hd2 x).continuousAt
  have hdec1 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC x)⟩
  have hdec2 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h'' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC x)⟩
  have i0 : Moments (expAtom (s : ℝ) j w.h) := expAtom_weight_moments w hs j
  have i1 : Moments (expAtom (s : ℝ) (j + 1) h') :=
    expAtom_moments_of_decay hs (by omega) hc1 hdec1
  have i2 : Moments (expAtom (s : ℝ) (j + 1 + 1) h'') :=
    expAtom_moments_of_decay hs (by omega) hc2 hdec2
  set g1 : ℝ → ℝ := fun v => (j : ℝ) * expAtom (s : ℝ) j w.h v + (s : ℝ) * expAtom (s : ℝ) (j + 1) h' v
    with hg1
  set g2 : ℝ → ℝ := fun v => (j : ℝ) * g1 v + (s : ℝ) * (((j + 1 : ℕ) : ℝ) *
    expAtom (s : ℝ) (j + 1) h' v + (s : ℝ) * expAtom (s : ℝ) (j + 1 + 1) h'' v) with hg2
  have hD1 : ∀ v, HasDerivAt (expAtom (s : ℝ) j w.h) (g1 v) v := fun v => expAtom_hasDerivAt _ _ hd1 v
  have hD2 : ∀ v, HasDerivAt g1 (g2 v) v := fun v =>
    ((expAtom_hasDerivAt _ _ hd1 v).const_mul (j : ℝ)).add
      ((expAtom_hasDerivAt _ _ hd2 v).const_mul (s : ℝ))
  have ig1 : Moments g1 := (i0.const_mul _).add (i1.const_mul _)
  have ig2 : Moments g2 := (ig1.const_mul _).add (((i1.const_mul _).add (i2.const_mul _)).const_mul _)
  refine ⟨?_,i0,g1,g2,hD1,hD2,ig1,ig2⟩
  unfold expAtom
  exact (Real.contDiff_exp.pow j).mul ((BHB.Arith.WeightAux.weight_contDiff w 2).comp (contDiff_const.mul Real.contDiff_exp))

def logHeight (w : Weight) (q : ℕ) (x : ℝ) : ℝ := Real.log x ^ q * w.h x

theorem logHeight_rep (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) (j q : ℕ) :
    ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
      ((x^j * hside (logHeight w q) s x : ℝ) : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x) := by
  obtain ⟨G, hG, hrep⟩ := ((smoothMoments_weight w hs j).mul_pow q).rep
  refine ⟨G,hG,fun x hx => ?_⟩
  rw [← hrep (Real.log x)]
  unfold hside logHeight expAtom
  rw [Real.exp_log hx, ← Real.log_abs ((s:ℝ)*x), abs_sign_mul hs, abs_of_pos hx]
  congr 1
  ring

end Gram979
end

end

section


open MeasureTheory Complex Filter Topology
open scoped BigOperators Real FourierTransform SchwartzMap
open BHB BHB.Arith BHB.Arith.WeightAux
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Gram979

def Rapid (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C / (1+|x|)^n

theorem rapid_of_large {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ C / (1+|x|)^n) : Rapid f := by
  intro n
  obtain ⟨C,hC⟩ := h n
  have hh : Continuous (fun x => f x * (1 + |x|)^n) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hh.continuousOn
  refine ⟨max B C, fun x => ?_⟩
  rcases le_total |x| 1 with hx | hx
  · rw [le_div_iff₀ (by positivity)]
    have hb := hB x (abs_le.mp hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1+|x|)^n)] at hb
    exact hb.trans (le_max_left _ _)
  · exact (hC x hx).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem Rapid.add {f g : ℝ → ℝ} (hf : Rapid f) (hg : Rapid g) : Rapid (fun x => f x + g x) := by
  intro n
  obtain ⟨C,hC⟩ := hf n
  obtain ⟨D,hD⟩ := hg n
  refine ⟨C+D,fun x => ?_⟩
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add (hC x) (hD x))

theorem Rapid.const_mul {f : ℝ → ℝ} (hf : Rapid f) (c : ℝ) : Rapid (fun x => c * f x) := by
  intro n
  obtain ⟨C,hC⟩ := hf n
  refine ⟨|c| * C,fun x => ?_⟩
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem Rapid.div_id {f : ℝ → ℝ} (hf : Rapid f) (hc : Continuous (fun x => f x / x)) :
    Rapid (fun x => f x / x) := by
  apply rapid_of_large hc
  intro n
  obtain ⟨C,hC⟩ := hf n
  refine ⟨C,fun x hx => ?_⟩
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) hx).trans (hC x)

theorem Rapid.mul_log {f : ℝ → ℝ} (hf : Rapid f) (q : ℕ)
    (hc : Continuous (fun x => Real.log x ^ q * f x)) : Rapid (fun x => Real.log x ^ q * f x) := by
  apply rapid_of_large hc
  intro n
  obtain ⟨C,hC⟩ := hf (q+n)
  refine ⟨C,fun x hx => ?_⟩
  rw [abs_mul,abs_pow]
  have hh : |Real.log x| ≤ 1 + |x| := by
    rw [← Real.log_abs x, abs_of_nonneg (Real.log_nonneg hx)]
    have := Real.log_le_sub_one_of_pos (show 0 < |x| by linarith only [hx])
    linarith
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh q) (hC x)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem tiny_log (q : ℕ) :
    Tendsto (fun x : ℝ => |Real.log x|^q * |x|) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x^q / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 q one_ne_zero
  rw [Metric.tendsto_nhds] at h
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h ε hε)
  have ha : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(max A 1)⁻¹, by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hε
  have hx' : 0 < |x| := abs_pos.mpr hx0
  have hax : A ≤ |x|⁻¹ := (le_max_left _ _).trans
    ((le_inv_comm₀ ha hx').mpr hx.le)
  have h1 := hA _ hax
  rw [Real.dist_eq, sub_zero, abs_div, abs_pow, Real.log_inv, abs_neg, Real.log_abs,
    abs_of_pos (inv_pos.mpr hx'), div_inv_eq_mul] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact h1

theorem tiny_log_mul {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C * |x|) (q : ℕ) :
    Tendsto (fun x => Real.log x ^ q * f x) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => C * (|Real.log x|^q * |x|)) (𝓝 0) (𝓝 0) := by
    simpa using (tiny_log q).const_mul C
  refine squeeze_zero_norm (fun x => ?_) h
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf x) (by positivity)

theorem cont_mul_log {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C * |x|)
    (hc : ∀ x, x ≠ 0 → ContinuousAt f x) (q : ℕ) :
    Continuous (fun x => Real.log x ^ q * f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    have h0 : f 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hf 0) (abs_nonneg _))
    unfold ContinuousAt
    simpa only [h0, mul_zero] using (tiny_log_mul hf q)
  exact ((Real.continuousAt_log hx).pow q).mul (hc x hx)

theorem weight_div_linear (w : Weight) :
    ∃ B : ℝ, ∀ x : ℝ, |w.h x / x| ≤ B * |x| := by
  obtain ⟨B,_,hB⟩ := Red.S2DAux.h_le_sq w
  refine ⟨B,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_div, abs_of_nonneg (w.h_nonneg _), div_le_iff₀ (abs_pos.mpr hx),
    mul_assoc, ← sq, sq_abs]
  exact hB x

theorem logHeight_deriv_zero (w : Weight) (q : ℕ) :
    HasDerivAt (logHeight w q) 0 0 := by
  obtain ⟨B,hB⟩ := weight_div_linear w
  rw [hasDerivAt_iff_tendsto_slope]
  have h := (tiny_log_mul hB q).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact h.congr fun x => by
    rw [slope_def_field]
    simp [logHeight, w.h_zero, mul_div_assoc]

theorem logHeight_cont_rapid (w : Weight) (q : ℕ) :
    Continuous (logHeight w q) ∧ Rapid (logHeight w q) := by
  obtain ⟨B,_,hB⟩ := weight_abs_le_mul w
  have hc := cont_mul_log hB (fun x _ => w.h_cont.continuousAt) q
  exact ⟨hc,Rapid.mul_log (f := w.h) w.h_decay q hc⟩

theorem logHeight_deriv (w : Weight) (q : ℕ) :
    ∃ g : ℝ → ℝ, (∀ x, HasDerivAt (logHeight w q) (g x) x) ∧ Continuous g ∧ Rapid g := by
  obtain ⟨h',h'',hd1,hd2,hc2,hdec⟩ := weight_hasDerivAt_two w
  have h0 : h' 0 = 0 := by
    have h : HasDerivAt w.h 0 0 := by
      have e : logHeight w 0 = w.h := funext fun t => by simp [logHeight]
      rw [← e]
      exact logHeight_deriv_zero w 0
    exact (hd1 0).unique h
  obtain ⟨D,hD⟩ := hdec 0
  have hh : ∀ x : ℝ, |h'' x| ≤ D := fun x => by
    have h := hD x
    rw [pow_zero, div_one] at h
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have h'lin : ∀ x : ℝ, |h' x| ≤ D * |x| := by
    intro x
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h') (f' := h'')
      (s := Set.univ) (C := D) (fun t _ => (hd2 t).hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hh t) convex_univ
      (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
    simpa only [h0, sub_zero, Real.norm_eq_abs] using h
  have h'rap : Rapid h' := by
    intro n
    obtain ⟨C,hC⟩ := hdec n
    exact ⟨C,fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (hC x)⟩
  have c1 := cont_mul_log h'lin (fun x _ => (hd2 x).continuousAt) q
  obtain ⟨B,hB⟩ := weight_div_linear w
  have hc : ∀ x, x ≠ 0 → ContinuousAt (fun x => w.h x / x) x :=
    fun x hx => w.h_cont.continuousAt.div continuousAt_id hx
  have c2 := cont_mul_log hB hc (q-1)
  have c3 : Continuous (fun x => w.h x / x) := by simpa using cont_mul_log hB hc 0
  have h3 : Rapid w.h := w.h_decay
  refine ⟨fun x => Real.log x^q * h' x + (q:ℝ) * (Real.log x^(q-1) * (w.h x / x)),
    ?_, c1.add (continuous_const.mul c2),
    (h'rap.mul_log q c1).add (((h3.div_id c3).mul_log (q-1) c2).const_mul _)⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simpa [h0,w.h_zero] using logHeight_deriv_zero w q
  unfold logHeight
  convert ((Real.hasDerivAt_log hx).pow q).mul (hd1 x) using 1
  simp only [Pi.pow_apply]
  ring

/-- Multiplication by any nonnegative integral power of log preserves the
arithmetic admissibility on both signs. No Fourier support is assumed of
the new kernel. -/
theorem biAdm_logHeight (w : Weight) (q : ℕ) : BiAdm (logHeight w q) := by
  intro s hs
  obtain ⟨g,hd,hc,hr⟩ := logHeight_deriv w q
  have habs : |(s:ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [hside,logHeight,w.h_zero]
  · intro K
    obtain ⟨C,hC⟩ := (logHeight_cont_rapid w q).2 K
    refine ⟨C,fun x hx => ?_⟩
    have h := hC ((s:ℝ)*x)
    rw [abs_mul, habs, one_mul, abs_of_nonneg hx] at h
    exact h
  · refine ⟨fun x => g ((s:ℝ)*x) * (s:ℝ), fun x => ?_, by fun_prop, fun K => ?_⟩
    · have h1 : HasDerivAt (fun x : ℝ => (s:ℝ)*x) (s:ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (s:ℝ)
      exact (hd _).comp x h1
    · obtain ⟨C,hC⟩ := hr K
      refine ⟨C,fun x hx => ?_⟩
      have h := hC ((s:ℝ)*x)
      rw [abs_mul, habs, one_mul, abs_of_nonneg hx] at h
      rw [abs_mul, habs, mul_one]
      exact h
  · simpa only [pow_zero, one_mul] using logHeight_rep w hs 0 q
  · exact logHeight_rep w hs 2 q

theorem logHeight_dev_bound (w : Weight) (q : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ) (s : ℤ),
      DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      (s = 1 ∨ s = -1) → DevSum (logHeight w q) θ T (seqA F is j) s ≤ C * T / Real.log T :=
  adm_DevSum_seqA_le _ (biAdm_logHeight w q) hθ hθ'

end Gram979
end

end

section



/- SPDX-License-Identifier: Apache-2.0
   Ordered two-sided linear sums. The finite shift and convergence
   arguments adapt STVA217 part 16, cited in GramDev.lean. -/

open MeasureTheory Complex Filter Topology
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB BHB.Arith BHB.Arith.Asm Distinct67.MarkedGram
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Gram979

def tapSeq (g : MarkedTap) (θ T : ℝ) (k : ℕ) : ℝ :=
  if k ∈ Krange θ T then MK.BHB.bcoef g θ T k else 0
theorem abs_tapSeq_le_one (g : MarkedTap) (θ T : ℝ) (k : ℕ) : |tapSeq g θ T k| ≤ 1 := by
  unfold tapSeq
  split_ifs with h
  · exact abs_bMarked_le_one_of_mem_Krange g h
  · rw [abs_zero]
    exact zero_le_one
theorem tapSeq_zero (g : MarkedTap) (θ T : ℝ) : tapSeq g θ T 0 = 0 := by
  unfold tapSeq
  rw [if_neg]
  intro h
  have := (mem_Krange h).1
  omega
theorem DB_tapSeq_aux (g : MarkedTap) (θ T : ℝ) : DB 1 1 (tapSeq g θ T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [tapSeq_zero, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one_aux hn.ne', mul_one, one_mul, pow_one]
    have h1 := abs_tapSeq_le_one g θ T n
    have h2 := Real.log_natCast_nonneg n
    linarith only [h1, h2]
theorem SuppLe_tapSeq (g : MarkedTap) (θ T : ℝ) : SuppLe (T ^ θ) (tapSeq g θ T) := by
  intro n hn
  unfold tapSeq
  rw [if_neg]
  intro hmem
  unfold Krange at hmem
  rw [Finset.mem_Icc] at hmem
  have h1 : (n : ℝ) ≤ ymol θ T := by
    have h2 : (n : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hmem.2
    have h3 : 0 ≤ ymol θ T := by
      by_contra hneg
      push_neg at hneg
      have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact le_trans h2 (Nat.floor_le h3)
  unfold ymol at h1
  linarith only [h1, hn]
theorem sum_tap_shift (g : MarkedTap) (θ T : ℝ) (X : ℕ → ℝ) (G : ℕ → ℝ) (hG : G 0 = 0) (u : ℕ) :
    ∑ k₁ ∈ Krange θ T, MK.BHB.bcoef g θ T k₁ * (X k₁ * shiftSeq k₁ G u)
      = dconv (fun k => tapSeq g θ T k * X k) G u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [dconv_zero_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold shiftSeq
    rw [if_pos (dvd_zero k), Nat.zero_div, hG, mul_zero, mul_zero]
  · rw [dconv_eq_sum_divisors']
    have e1 : ∑ k₁ ∈ Krange θ T, MK.BHB.bcoef g θ T k₁ * (X k₁ * shiftSeq k₁ G u)
        = ∑ k₁ ∈ (Krange θ T).filter (fun k => k ∣ u), MK.BHB.bcoef g θ T k₁ * X k₁ * G (u / k₁) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold shiftSeq
      split_ifs <;> ring
    have e2 : ∑ d ∈ u.divisors, tapSeq g θ T d * X d * G (u / d)
        = ∑ d ∈ u.divisors.filter (fun k => k ∈ Krange θ T), MK.BHB.bcoef g θ T d * X d * G (u / d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold tapSeq
      split_ifs <;> ring
    rw [e1]
    show _ = ∑ d ∈ u.divisors, tapSeq g θ T d * X d * G (u / d)
    rw [e2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, hu.ne'⟩, h1⟩
    · rintro ⟨⟨h2, _⟩, h1⟩
      exact ⟨h1, h2⟩
theorem sum_tap_shift_one (g : MarkedTap) (θ T : ℝ) (G : ℕ → ℝ) (hG : G 0 = 0) (u : ℕ) :
    ∑ k₁ ∈ Krange θ T, MK.BHB.bcoef g θ T k₁ * shiftSeq k₁ G u = dconv (tapSeq g θ T) G u := by
  have h := sum_tap_shift g θ T (fun _ => 1) G hG u
  simp only [one_mul, mul_one] at h
  exact h
theorem adm_summable_Dev_term (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun u : ℕ =>
      (a u : ℂ) * (cdev k s u * (w ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) :=
  (adm_summable_Dev w hw ha hk hT hs).of_norm
theorem adm_summable_wtwo_term (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    Summable fun u : ℕ => (a u : ℂ) * wtwo w T ((u : ℝ) / k) := by
  obtain ⟨C, hC0, hC⟩ := hw.decay 2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < 2 * π / (k * T) := by positivity
  have hsum := (ha.summable_decay hc).mul_left (2 * C)
  refine Summable.of_norm_bounded hsum fun u => ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * π * ((u : ℝ) / k) / T := ⟨_, rfl⟩
  have hx : X = 2 * π / (k * T) * u := by rw [hX]; field_simp
  have hx0 : 0 ≤ 2 * π / (k * T) * (u : ℝ) := by positivity
  have habs : |X| = 2 * π / (k * T) * u := by rw [hx]; exact abs_of_nonneg hx0
  have h1 := hC (-X)
  have h2 := hC X
  rw [abs_neg, habs] at h1
  rw [habs] at h2
  have h3 := norm_wtwo_le_abs w T ((u : ℝ) / k)
  rw [← hX] at h3
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |a u| * ‖wtwo w T ((u : ℝ) / k)‖
      ≤ |a u| * (C / (1 + 2 * π / (k * T) * u) ^ 2 + C / (1 + 2 * π / (k * T) * u) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (abs_nonneg _)
    _ = 2 * C * (|a u| / (1 + 2 * π / (k * T) * u) ^ 2) := by ring
theorem adm_tsum_wtwo_sub_tsum_wmean (w : ℝ → ℝ) (hw : BiAdm w) {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    Summable (fun u : ℕ => (a u : ℂ) * wmean w T ((u : ℝ)/k) (rmean k u)) ∧
    ∑' u : ℕ, (a u : ℂ) * wtwo w T ((u : ℝ) / k)
        - ∑' u : ℕ, (a u : ℂ) * wmean w T ((u : ℝ) / k) (rmean k u)
      = Dev w T a k 1 + Dev w T a k (-1) := by
  have h1 := adm_summable_wtwo_term w hw ha hk hT
  have d1 : HasSum (fun u : ℕ => (a u : ℂ) *
      (cdev k 1 u * (w (((1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)))
      (Dev w T a k 1) := (adm_summable_Dev_term w hw ha hk hT (s := 1) (Or.inl rfl)).hasSum
  have d2 : HasSum (fun u : ℕ => (a u : ℂ) *
      (cdev k (-1) u * (w (((-1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)))
      (Dev w T a k (-1)) := (adm_summable_Dev_term w hw ha hk hT (s := -1) (Or.inr rfl)).hasSum
  have hs : HasSum (fun u : ℕ => (a u : ℂ) * wmean w T ((u : ℝ) / k) (rmean k u))
      (∑' u : ℕ, (a u : ℂ) * wtwo w T ((u : ℝ) / k) - Dev w T a k 1 - Dev w T a k (-1)) := by
    have h := (h1.hasSum.sub d1).sub d2
    have hfun : (fun u : ℕ => (a u : ℂ) * wmean w T ((u : ℝ) / k) (rmean k u))
        = fun u : ℕ => (a u : ℂ) * wtwo w T ((u : ℝ) / k)
          - (a u : ℂ) * (cdev k 1 u * (w (((1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))
          - (a u : ℂ) *
            (cdev k (-1) u * (w (((-1 : ℤ) : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ)) := by
      funext u
      unfold wmean wtwo cdev
      push_cast
      simp only [one_mul, neg_mul, neg_div]
      ring
    rw [hfun]
    exact h
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  ring

/-- The two choices of phase correspond to the actual additive character
and the mean on reduced classes, respectively. -/
def phase (mean : Bool) (h : ℝ → ℝ) (T : ℝ) (k u : ℕ) : ℂ :=
  if mean then wmean h T ((u:ℝ)/k) (rmean k u) else wtwo h T ((u:ℝ)/k)

theorem summable_phase (b : Bool) {h : ℝ → ℝ} (hh : BiAdm h)
    {s₀ : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s₀ B a)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    Summable (fun u : ℕ => (a u : ℂ) * phase b h T k u) := by
  cases b
  · exact adm_summable_wtwo_term h hh ha hk hT
  · exact (adm_tsum_wtwo_sub_tsum_wmean h hh ha hk hT).1

theorem phase_logHeight (b : Bool) (w : Weight) (q : ℕ) (T : ℝ) (k u : ℕ) :
    phase b (logHeight w q) T k u =
      (Real.log (2*π*((u:ℝ)/k)/T):ℂ)^q * phase b w.h T k u := by
  have he : ∀ x : ℝ, Real.log (-x) = Real.log x := fun x => by rw [← Real.log_abs (-x), abs_neg, Real.log_abs]
  cases b <;> simp only [phase, Bool.false_eq_true, if_true, if_false, wmean, wtwo, logHeight,
    he, Complex.ofReal_mul, Complex.ofReal_pow] <;> ring

abbrev DualKernel := ℝ → ℕ → ℕ → ℕ → ℂ

def dualInner (b : Bool) (w : Weight) (T : ℝ) (F : DualKernel) (h k : ℕ) : ℂ :=
  ∑' M : ℕ, F T h k M * phase b w.h T k (M*h)

def dual (b : Bool) (w : Weight) (left right : MarkedTap) (θ T : ℝ) (F : DualKernel) : ℂ :=
  ∑ k ∈ Krange θ T, ((MK.BHB.bcoef right θ T k / k : ℝ) : ℂ) *
    ∑ h ∈ Krange θ T, (MK.BHB.bcoef left θ T h : ℂ) * dualInner b w T F h k

def diff (w : Weight) (left right : MarkedTap) (θ : ℝ) (F : DualKernel) (T : ℝ) : ℂ :=
  (dual false w left right θ T F - dual true w left right θ T F) / T

structure Transfer (w : Weight) (left right : MarkedTap) (θ : ℝ) (F : DualKernel) : Prop where
  conv : ∀ (b : Bool) (T : ℝ), 1 < T → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
    Summable (fun M : ℕ => F T h k M * phase b w.h T k (M*h))
  limit : Tendsto (diff w left right θ F) atTop (𝓝 0)

def flat (a b c : ℕ) : ℕ → ℝ := dconv (lg b) (dconv (lg a) (vm c))

def basis (a b c q : ℕ) : DualKernel := fun T h k M =>
  (flat a b c M : ℂ) * (Real.log (2 * π * (((M*h:ℕ):ℝ)/k) / T) : ℂ)^q

theorem db_flat {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1) :
    DB 6 1 (flat a b c) := by
  have h := (DB_lg hb).dconv ((DB_lg ha).dconv (DB_vm hc) zero_le_one
    zero_le_one) zero_le_one (by norm_num)
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

theorem dualInner_basis (mean : Bool) (w : Weight) (T : ℝ) (a b c q : ℕ) {h : ℕ} (k : ℕ)
    (hh : 1 ≤ h) :
    dualInner mean w T (basis a b c q) h k =
      ∑' u : ℕ, (shiftSeq h (flat a b c) u : ℂ) * phase mean (logHeight w q) T k u := by
  rw [← tsum_shiftSeq hh]
  unfold dualInner basis
  exact tsum_congr fun M => by rw [phase_logHeight, mul_assoc]

theorem conv_basis (mean : Bool) (w : Weight) {T : ℝ} (hT : 0 < T)
    {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1) (q : ℕ)
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    Summable (fun M : ℕ => basis a b c q T h k M * phase mean w.h T k (M*h)) := by
  have hs := summable_phase mean (biAdm_logHeight w q)
    (DB_shiftSeq (by norm_num) (by norm_num) (db_flat ha hb hc) hh) hk hT
  have hi : Function.Injective (fun M : ℕ => M*h) := fun _ _ p => Nat.eq_of_mul_eq_mul_right hh p
  refine (hs.comp_injective hi).congr fun M => ?_
  simp only [Function.comp_apply, shiftSeq, if_pos (Dvd.intro_left M rfl : h ∣ M*h),
    Nat.mul_div_cancel M hh, phase_logHeight, basis, mul_assoc]

theorem dual_basis (mean : Bool) (w : Weight) (left right : MarkedTap) (θ : ℝ)
    {T : ℝ} (hT : 0 < T) {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1) (q : ℕ) :
    dual mean w left right θ T (basis a b c q) =
      ∑ k ∈ Krange θ T, ((MK.BHB.bcoef right θ T k / k : ℝ) : ℂ) *
        ∑' u : ℕ, (seqA (tapSeq left θ T) [b,a] c u : ℂ) * phase mean (logHeight w q) T k u := by
  unfold dual
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  have hi : ∀ h ∈ Krange θ T, Summable fun u : ℕ =>
      (MK.BHB.bcoef left θ T h : ℂ) * ((shiftSeq h (flat a b c) u : ℂ) *
        phase mean (logHeight w q) T k u) := by
    intro h hh
    exact (summable_phase mean (biAdm_logHeight w q)
      (DB_shiftSeq (by norm_num) (by norm_num) (db_flat ha hb hc) (mem_Krange hh).1)
      (mem_Krange hk).1 hT).mul_left _
  have hg : flat a b c 0 = 0 := dconv_zero_right _ _
  rw [seqA_two]
  change _ = ∑' u : ℕ, (dconv (tapSeq left θ T) (flat a b c) u : ℂ) *
    phase mean (logHeight w q) T k u
  calc
    _ = ∑ h ∈ Krange θ T, ∑' u : ℕ, (MK.BHB.bcoef left θ T h : ℂ) *
        ((shiftSeq h (flat a b c) u : ℂ) * phase mean (logHeight w q) T k u) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [dualInner_basis mean w T a b c q k (mem_Krange hh).1, tsum_mul_left]
    _ = _ := by
      rw [← Summable.tsum_finsetSum hi]
      refine tsum_congr fun u => ?_
      rw [← sum_tap_shift_one left θ T (flat a b c) hg]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ => by ring

theorem dual_basis_difference (w : Weight) (left right : MarkedTap) (θ : ℝ)
    {T : ℝ} (hT : 0 < T) {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1) (q : ℕ) :
    ‖dual false w left right θ T (basis a b c q) - dual true w left right θ T (basis a b c q)‖
      ≤ DevSum (logHeight w q) θ T (seqA (tapSeq left θ T) [b,a] c) 1 +
        DevSum (logHeight w q) θ T (seqA (tapSeq left θ T) [b,a] c) (-1) := by
  have hs : ∀ i ∈ [b,a], i ≤ 2 := by simp [ha,hb]
  have hdb := DB_seqA (DB_tapSeq_aux left θ T) (by simp : [b,a].length ≤ 2) hs hc
  rw [dual_basis false w left right θ hT ha hb hc, dual_basis true w left right θ hT ha hb hc,
    ← Finset.sum_sub_distrib]
  unfold DevSum
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have h1 := (mem_Krange hk).1
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast h1
  have he := (adm_tsum_wtwo_sub_tsum_wmean _ (biAdm_logHeight w q) hdb h1 hT).2
  simp only [phase, Bool.false_eq_true, if_true, if_false]
  rw [← mul_sub, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hk0, ← mul_add]
  exact mul_le_mul (div_le_div_of_nonneg_right (abs_bMarked_le_one_of_mem_Krange right hk) hk0.le)
    (norm_add_le _ _) (norm_nonneg _) (by positivity)

theorem transfer_basis (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1) (q : ℕ) :
    Transfer w left right θ (basis a b c q) := by
  refine ⟨fun mean T hT _ _ => conv_basis mean w (by linarith only [hT] : 0 < T) ha hb hc q, ?_⟩
  obtain ⟨C,T₀,h⟩ := logHeight_dev_bound w q hθ hθ'
  have hl : Tendsto (fun T : ℝ => (2*C) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0:ℝ)] with T hT hT0
  have hq := h T hT (tapSeq left θ T) [b,a] c
  have he : ∀ s : ℤ, s = 1 ∨ s = -1 →
      DevSum (logHeight w q) θ T (seqA (tapSeq left θ T) [b,a] c) s ≤ C*T/Real.log T :=
    fun s => hq s (DB_tapSeq_aux left θ T) (SuppLe_tapSeq left θ T) (by simp) (by simp [ha,hb]) hc
  unfold diff
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0, div_le_iff₀ hT0]
  refine (dual_basis_difference w left right θ hT0 ha hb hc q).trans ?_
  refine (add_le_add (he 1 (Or.inl rfl)) (he (-1) (Or.inr rfl))).trans_eq ?_
  ring

section
variable {w : Weight} {left right : MarkedTap} {θ : ℝ} {F G : DualKernel}

theorem Transfer.congr (hf : Transfer w left right θ F)
    (he : ∀ T : ℝ, 1 < T → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → ∀ M : ℕ, F T h k M = G T h k M) :
    Transfer w left right θ G := by
  refine ⟨?_, hf.limit.congr' ?_⟩
  · intro b T hT h k hh hk
    exact (hf.conv b T hT h k hh hk).congr fun M => by rw [he T hT h k hh hk]
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hdual : ∀ b, dual b w left right θ T F = dual b w left right θ T G := by
    intro b
    unfold dual
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    refine Finset.sum_congr rfl fun h hh => ?_
    congr 1
    unfold dualInner
    exact tsum_congr fun M => by rw [he T hT h k (mem_Krange hh).1 (mem_Krange hk).1]
  unfold diff
  rw [hdual, hdual]

theorem dual_smul (b : Bool) (w : Weight) (left right : MarkedTap) (θ T : ℝ)
    (F : DualKernel) (z : ℝ → ℂ) :
    dual b w left right θ T (fun t h k M => z t * F t h k M) =
      z T * dual b w left right θ T F := by
  unfold dual dualInner
  simp only [mul_assoc, tsum_mul_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (z T)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

theorem Transfer.smul (hf : Transfer w left right θ F) {z : ℝ → ℂ} {c : ℂ}
    (hz : Tendsto z atTop (𝓝 c)) :
    Transfer w left right θ (fun T h k M => z T * F T h k M) := by
  refine ⟨?_,?_⟩
  · intro b T hT h k hh hk
    simpa only [mul_assoc] using (hf.conv b T hT h k hh hk).mul_left (z T)
  have ht := hz.mul hf.limit
  rw [mul_zero] at ht
  refine ht.congr fun T => ?_
  unfold diff
  rw [dual_smul, dual_smul]
  ring

theorem dual_add (hf : Transfer w left right θ F) (hg : Transfer w left right θ G)
    (b : Bool) {T : ℝ} (hT : 1 < T) :
    dual b w left right θ T (fun t h k M => F t h k M + G t h k M) =
      dual b w left right θ T F + dual b w left right θ T G := by
  unfold dual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← mul_add]
  congr 1
  unfold dualInner
  simp only [add_mul]
  exact Summable.tsum_add (hf.conv b T hT h k (mem_Krange hh).1 (mem_Krange hk).1)
    (hg.conv b T hT h k (mem_Krange hh).1 (mem_Krange hk).1)

theorem Transfer.add (hf : Transfer w left right θ F) (hg : Transfer w left right θ G) :
    Transfer w left right θ (fun t h k M => F t h k M + G t h k M) := by
  refine ⟨?_,?_⟩
  · intro b T hT h k hh hk
    simp only [add_mul]
    exact (hf.conv b T hT h k hh hk).add (hg.conv b T hT h k hh hk)
  have ht := hf.limit.add hg.limit
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  unfold diff
  rw [dual_add hf hg false hT, dual_add hf hg true hT]
  ring

theorem Transfer.cmul (hf : Transfer w left right θ F) (z : ℂ) :
    Transfer w left right θ (fun T h k M => z * F T h k M) :=
  hf.smul (tendsto_const_nhds (x := z))

theorem Transfer.sub (hf : Transfer w left right θ F) (hg : Transfer w left right θ G) :
    Transfer w left right θ (fun t h k M => F t h k M - G t h k M) := by
  apply (hf.add (hg.cmul (-1))).congr
  intros
  ring
end

end Gram979
end

end

section


open MeasureTheory Complex Filter Topology
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB BHB.Arith BHB.Arith.Asm Distinct67.MarkedGram
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Gram979

def pK (a c j : ℕ) : DualKernel := fun T h k M =>
  ∑ r ∈ M.divisors, ∑ n ∈ r.divisors,
    (Real.log ((r:ℝ)/n):ℂ)^a * ((Λ n:ℂ) * (Real.log n:ℂ)^c) *
      ((Real.log ((r:ℝ)*h/k):ℂ)/(Real.log T:ℂ))^j

theorem basis_expand (a b c q : ℕ) (T : ℝ) (h k M : ℕ) :
    basis a b c q T h k M =
      ∑ r ∈ M.divisors, ∑ n ∈ r.divisors,
        (Real.log ((r:ℝ)/n):ℂ)^a * ((Λ n:ℂ) * (Real.log n:ℂ)^c) *
          (Real.log ((M:ℝ)/r):ℂ)^b *
          (Real.log (2*π*(((M*h:ℕ):ℝ)/k)/T):ℂ)^q := by
  unfold basis flat
  rw [dconv_eq_sum_divisors, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hd : r ∣ M := Nat.dvd_of_mem_divisors hr
  have hr0 := (Nat.pos_of_mem_divisors hr).ne'
  rw [dconv_lg_vm]
  unfold lg
  rw [if_neg (div_ne_zero_of_mem_divisors hr), Nat.cast_div hd (by exact_mod_cast hr0)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem split_log {T : ℝ} (hT : 1 < T) {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    {M r : ℕ} (hr : r ∈ M.divisors) :
    (Real.log ((r:ℝ)*h/k):ℂ) = (MT.L0 T:ℂ)
      + (Real.log (2*π*(((M*h:ℕ):ℝ)/k)/T):ℂ) - (Real.log ((M:ℝ)/r):ℂ) := by
  have ht0 : 0 < T := by linarith only [hT]
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hr0 : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
  have hm0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr
    (show M ∣ M ∧ M ≠ 0 from ⟨dvd_refl M, (Nat.mem_divisors.mp hr).2⟩))
  rw [Nat.cast_mul, MT.L0_eq ht0]
  rw [Real.log_div (by positivity) hk0.ne', Real.log_mul hr0.ne' hh0.ne',
    Real.log_div (by positivity) ht0.ne',
    Real.log_mul (show (2:ℝ)*π ≠ 0 by positivity) (show (M:ℝ)*h/k ≠ 0 by positivity),
    Real.log_div (by positivity) hk0.ne', Real.log_mul hm0.ne' hh0.ne',
    Real.log_div hm0.ne' hr0.ne']
  push_cast
  ring

theorem const_invLog : Tendsto (fun T : ℝ => (Real.log T : ℂ)⁻¹) atTop (𝓝 0) := by
  have hi : Tendsto (fun T : ℝ => 1 / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hi

theorem ratio_limit : Tendsto (fun T : ℝ => (MT.L0 T:ℂ)/(Real.log T:ℂ)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp L0_ratio

theorem transfer_pK_one (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    {a c : ℕ} (ha : a ≤ 2) (hc : c ≤ 1) :
    Transfer w left right θ (pK a c 1) := by
  have h0 := transfer_basis w left right hθ hθ' ha (show 0 ≤ 2 by norm_num) hc 0
  have h1 := transfer_basis w left right hθ hθ' ha (show 0 ≤ 2 by norm_num) hc 1
  have h2 := transfer_basis w left right hθ hθ' ha (show 1 ≤ 2 by norm_num) hc 0
  apply ((h0.smul ratio_limit).add ((h1.sub h2).smul const_invLog)).congr
  intro T hT h k hh hk M
  unfold pK
  simp only [basis_expand, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [split_log hT hh hk hr]
  ring

theorem transfer_pK_two (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    {a c : ℕ} (ha : a ≤ 2) (hc : c ≤ 1) :
    Transfer w left right θ (pK a c 2) := by
  have h00 := transfer_basis w left right hθ hθ' ha (show 0 ≤ 2 by norm_num) hc 0
  have h01 := transfer_basis w left right hθ hθ' ha (show 0 ≤ 2 by norm_num) hc 1
  have h10 := transfer_basis w left right hθ hθ' ha (show 1 ≤ 2 by norm_num) hc 0
  have h02 := transfer_basis w left right hθ hθ' ha (show 0 ≤ 2 by norm_num) hc 2
  have h11 := transfer_basis w left right hθ hθ' ha (show 1 ≤ 2 by norm_num) hc 1
  have h20 := transfer_basis w left right hθ hθ' ha (show 2 ≤ 2 by norm_num) hc 0
  have hlin := ((h01.sub h10).cmul 2).smul (ratio_limit.mul const_invLog)
  have hquad := ((h02.sub (h11.cmul 2)).add h20).smul (const_invLog.pow 2)
  apply (((h00.smul (ratio_limit.pow 2)).add hlin).add hquad).congr
  intro T hT h k hh hk M
  unfold pK
  simp only [basis_expand, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [split_log hT hh hk hr]
  ring

theorem transfer_pK (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    {a c : ℕ} (ha : a ≤ 2) (hc : c ≤ 1) (j : Order) :
    Transfer w left right θ (pK a c j.n) := by
  cases j
  · exact transfer_pK_one w left right hθ hθ' ha hc
  · exact transfer_pK_two w left right hθ hθ' ha hc

theorem sign_cancel (i : ℕ) (x : ℂ) : (-1 : ℂ)^i * (-x)^i = x^i := by
  rw [← mul_pow]
  simp

def raw (i j d h k M : ℕ) : ℂ :=
  (-1:ℂ)^(i+j+d) * (i ! : ℂ) * (j ! : ℂ) * coefficient i j d h k M

theorem raw_one (i j h k M : ℕ) :
    raw i j 1 h k M = ∑ r ∈ M.divisors, ∑ n ∈ r.divisors,
      (Real.log ((r:ℝ)/n):ℂ)^i * (Λ n:ℂ) * (Real.log ((r:ℝ)*h/k):ℂ)^j := by
  have hi : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold raw coefficient
  simp only [Finset.mul_sum, betaWeight_one]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 := (Nat.pos_of_mem_divisors hn).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hn) (by exact_mod_cast hn0),
    pow_succ, pow_add]
  field_simp
  rw [← sign_cancel i (Real.log ((r:ℝ)/n):ℂ), ← sign_cancel j (Real.log ((r:ℝ)*h/k):ℂ)]
  ring

theorem raw_zero (i j h k M : ℕ) :
    raw i j 0 h k M = ∑ r ∈ M.divisors,
      (Real.log r:ℂ)^i * (Real.log ((r:ℝ)*h/k):ℂ)^j := by
  have hi : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold raw coefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hr).ne')]
  · rw [betaWeight_zero, if_pos rfl, Nat.div_one, Nat.add_zero, pow_add]
    field_simp
    rw [← sign_cancel i (Real.log r:ℂ), ← sign_cancel j (Real.log ((r:ℝ)*h/k):ℂ)]
    ring
  · intro n _ hn
    simp [hn]

def normalizedRaw (i j d : ℕ) : DualKernel := fun T h k M =>
  raw i j d h k M / (Real.log T:ℂ)^j

theorem norm_prime (i j : ℕ) :
    normalizedRaw i j 1 = pK i 0 j := by
  funext T h k M
  unfold normalizedRaw pK
  rw [raw_one]
  simp only [Finset.sum_div, pow_zero, mul_one, div_pow, mul_div_assoc]

theorem norm_diagonal (i j : ℕ) (T : ℝ) (h k M : ℕ) :
    normalizedRaw i j 0 T h k M =
      ∑ r ∈ M.divisors, (Real.log r:ℂ)^i *
        ((Real.log ((r:ℝ)*h/k):ℂ)/(Real.log T:ℂ))^j := by
  unfold normalizedRaw
  rw [raw_zero]
  simp only [Finset.sum_div, div_pow, mul_div_assoc]

theorem norm_diagonal_one (j : ℕ) :
    normalizedRaw 1 j 0 = pK 0 0 j := by
  funext T h k M
  rw [norm_diagonal]
  unfold pK
  simp only [pow_zero, pow_one, mul_one, one_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ArithmeticFunction.vonMangoldt_sum]

theorem norm_diagonal_two (j : ℕ) :
    normalizedRaw 2 j 0 = fun T h k M => pK 1 0 j T h k M + pK 0 1 j T h k M := by
  funext T h k M
  rw [norm_diagonal]
  unfold pK
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hv : (Real.log r:ℂ) = ∑ n ∈ r.divisors, (Λ n:ℂ) := by
    rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
  rw [sq, show (Real.log r : ℂ) * (Real.log r : ℂ) =
    (Real.log r : ℂ) * ∑ n ∈ r.divisors, (Λ n:ℂ) by rw [← hv],
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hr0 : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_mem_divisors hn
  rw [Real.log_div hr0.ne' hn0.ne', Complex.ofReal_sub]
  ring

theorem transfer_raw (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) (i j : Order) {d : ℕ} (hd : d ≤ 1) :
    Transfer w left right θ (normalizedRaw i.n j.n d) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · cases i
    · rw [Order.n, norm_diagonal_one]
      exact transfer_pK w left right hθ hθ' (by norm_num) (by norm_num) j
    · rw [Order.n, norm_diagonal_two]
      exact (transfer_pK w left right hθ hθ' (by norm_num) (by norm_num) j).add
        (transfer_pK w left right hθ hθ' (by norm_num) (by norm_num) j)
  · rw [norm_prime]
    exact transfer_pK w left right hθ hθ' (by cases i <;> simp [Order.n]) (by norm_num) j

def scaledRaw (i j d : ℕ) : DualKernel := fun T h k M =>
  ((Real.log T:ℂ)^(i+j+d))⁻¹ * raw i j d h k M

theorem transfer_scaledRaw (w : Weight) (left right : MarkedTap)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) (i j : Order) {d : ℕ} (hd : d ≤ 1) :
    Transfer w left right θ (scaledRaw i.n j.n d) := by
  apply ((transfer_raw w left right hθ hθ' i j hd).smul (const_invLog.pow (i.n+d))).congr
  intros
  unfold normalizedRaw scaledRaw
  simp only [pow_add, mul_inv, div_eq_mul_inv, inv_pow]
  ring

theorem weighted_eq_dual (i j d : ℕ) (left right : MarkedTap) (w : Weight) (θ T : ℝ) :
    weightedCoefficients i j d left right w.h θ T =
      -2 * dual true w left right θ T (fun _ => coefficient i j d) := by
  unfold weightedCoefficients dual dualInner
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [phase, if_true, Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem dual_scaledRaw_eq (i j d : ℕ) (left right : MarkedTap) (w : Weight) (θ T : ℝ) :
    dual true w left right θ T (scaledRaw i j d) / T =
      (-1:ℂ)^(i+j+d) * (i ! : ℂ) * (j ! : ℂ) * (-(1:ℂ)/2) *
      (weightedCoefficients i j d left right w.h θ T / ((T * Real.log T^(i+j+d):ℝ):ℂ)) := by
  unfold scaledRaw raw
  rw [dual_smul, dual_smul, weighted_eq_dual]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

def constituent (i j d : ℕ) (left right : MarkedTap) (θ : ℝ) : ℂ :=
  (-1:ℂ)^(i+j+d) * (i ! : ℂ) * (j ! : ℂ) * fixedCoefficient i j d left right θ 1

theorem dual_scaledRaw_limit (left right : MarkedTap) (hright : right.marks2 = [])
    (hRH : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2) (i j : Order) {d : ℕ} (hd : d ≤ 1) :
    Tendsto (fun T => dual false w left right θ T (scaledRaw i.n j.n d) / T) atTop
      (𝓝 ((w.kap1:ℂ)/(2 * π) * constituent i.n j.n d left right θ)) := by
  have ha := (transfer_scaledRaw w left right hθ hθ' i j hd).limit
  have hb := (weightedCoefficients_limit i.n j.n d left right hright hRH w hθ hθ').const_mul
    ((-1:ℂ)^(i.n+j.n+d) * (i.n ! : ℂ) * (j.n ! : ℂ) * (-(1:ℂ)/2))
  have h := ha.add hb
  have hc : (0:ℂ) + (-1:ℂ)^(i.n+j.n+d) * (i.n ! : ℂ) * (j.n ! : ℂ) * (-(1:ℂ)/2) *
      ((-(w.kap1:ℂ)/(π:ℂ)) * fixedCoefficient i.n j.n d left right θ 1) =
      (w.kap1:ℂ)/(2 * π) * constituent i.n j.n d left right θ := by
    unfold constituent
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hc] at h
  refine h.congr fun T => ?_
  rw [← dual_scaledRaw_eq]
  unfold diff
  ring

end Gram979
end

end

section


/- SPDX-License-Identifier: Apache-2.0
   Adapts Kristian Muri Knausgård, STVA217, 25 December 2026,
   https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
   part 15. The explicit formula now takes arbitrary real coefficients
   supported on the two index ranges, including rank-two sums of the
   coefficients for both derivatives. -/

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
open BHB BHB.Red BHB.Red.S2DAux
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Gram979.EF

def gen_Ztr (A : ℕ → ℕ → ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    (A k m : ℂ) * ((m*k:ℕ):ℂ)^(-s)

def gen_S2D (A : ℕ → ℕ → ℝ) (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℝ) * ‖gen_Ztr A θ T ρ‖ ^ 2 * h ((ρ : ℂ).im / T)
def gen_M2tr (A : ℕ → ℕ → ℝ) (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ r : ℝ, h (r / T) * Zeta23.EF.gammaBracket r *
    ‖gen_Ztr A θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
def gen_P2 (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) : ℂ :=
  (Hc w (I / (2 * T)) + Hc w (-I / (2 * T))) * gen_Ztr A θ T 0 * gen_Ztr A θ T 1
def gen_S2main (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
    ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ) *
      ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))

theorem gen_Ztr_eq_sum (A : ℕ → ℕ → ℝ) (θ T : ℝ) (s : ℂ) :
    gen_Ztr A θ T s = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (A k m : ℂ) * ((m * k : ℕ) : ℂ) ^ (-s) := by

  rfl
theorem gen_Ztr_zero (A : ℕ → ℕ → ℝ) (θ T : ℝ) :
    gen_Ztr A θ T 0 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), (A k m : ℂ) := by
  rw [gen_Ztr_eq_sum A]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [neg_zero, Complex.cpow_zero, mul_one]
theorem gen_Ztr_one (A : ℕ → ℕ → ℝ) (θ T : ℝ) :
    gen_Ztr A θ T 1 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (A k m : ℂ) / ((m : ℂ) * (k : ℂ)) := by
  rw [gen_Ztr_eq_sum A]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.cpow_neg_one, Nat.cast_mul, div_eq_mul_inv]
theorem gen_normSq_Ztr_eq (A : ℕ → ℕ → ℝ) (θ T : ℝ) (s : ℂ) :
    ((‖gen_Ztr A θ T s‖ ^ 2 : ℝ) : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ) *
          (((m₁ * k₁ : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-s))) := by
  have h : ((‖gen_Ztr A θ T s‖ ^ 2 : ℝ) : ℂ) = gen_Ztr A θ T s * (starRingEnd ℂ) (gen_Ztr A θ T s) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [h, gen_Ztr_eq_sum A]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [sum2_mul_sum2]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring

theorem gen_S2D_eq_sum (A : ℕ → ℕ → ℝ) (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (gen_S2D A w.h θ T : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := by
  unfold gen_S2D
  rw [Complex.ofReal_tsum]
  have hq : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ) *
          ((Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)))
        (((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    obtain ⟨hs, he⟩ := zsum_cpow_mul_conj hRH w hT (one_le_mul_of_mem hk₁ hm₁)
      (one_le_mul_of_mem hk₂ hm₂)
    have he' : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := he
    have h3 := hs.hasSum.mul_left ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ)
    rw [he'] at h3
    have e : ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ)
          * ((((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
            * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
      rw [div_eq_mul_inv, Complex.ofReal_mul, mul_assoc, Nat.cast_mul, Nat.cast_mul]
    rw [e]
    exact h3
  have hsum := hasSum_sum (fun k₁ hk₁ => hasSum_sum (fun m₁ hm₁ => hasSum_sum (fun k₂ hk₂ =>
    hasSum_sum (fun m₂ hm₂ => hq k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂))))
  rw [← hsum.tsum_eq]
  refine tsum_congr fun ρ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, gen_normSq_Ztr_eq A]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring

theorem gen_pole_sum (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
      = gen_P2 A w θ T := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
        = Hc w (I / (2 * T))
            * ((A k₁ m₁ : ℂ) * ((A k₂ m₂ : ℂ) / ((m₂ : ℂ) * (k₂ : ℂ))))
          + Hc w (-I / (2 * T))
            * ((A k₂ m₂ : ℂ) * ((A k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ)))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    have e1 := sqrt_div_div_sqrt_mul ha hb
    have e2 := inv_sqrt_mul_div_sqrt_div ha hb
    have e1c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₂ : ℂ) * (k₂ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, e1]
      push_cast
      rfl
    have e2c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₁ : ℂ) * (k₁ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_div, e2]
      push_cast
      rfl
    rw [Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul]
    calc (↑(A k₁ m₁) * ↑(A k₂ m₂)
            * (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ))
          * (Hc w (I / (2 * T)) * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)
            + Hc w (-I / (2 * T)) / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))
        = Hc w (I / (2 * T)) * ((A k₁ m₁ : ℂ) * ((A k₂ m₂ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))))
          + Hc w (-I / (2 * T)) * ((A k₂ m₂ : ℂ) * ((A k₁ m₁ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)))) := by ring
      _ = _ := by
          rw [e1c, e2c]
          ring
  rw [sum4_congr hterm, sum4_lin,
    sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (A k₂ m₂ : ℂ) * ((A k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ))))]
  unfold gen_P2
  rw [gen_Ztr_zero A, gen_Ztr_one A, mul_assoc, sum2_mul_sum2]
  ring
theorem gen_M2tr_integrand_eq (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((w.h (r / T) * Zeta23.EF.gammaBracket r * ‖gen_Ztr A θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((w.h (r / T) : ℂ)
            * cexp (-(I * (r : ℂ) * (Real.log (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)))
            * (Zeta23.EF.gammaBracket r : ℂ)) := by
  rw [Complex.ofReal_mul, gen_normSq_Ztr_eq A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [cpow_mul_conj_line (one_le_mul_of_mem hk₁ hm₁) (one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring
theorem gen_Gam_sum (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Gam w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = (gen_M2tr A w.h θ T : ℂ) := by
  unfold gen_M2tr
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [gen_M2tr_integrand_eq A]
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((w.h (r / T) : ℂ)
      * cexp (-(I * (r : ℂ) * (Real.log x : ℂ))) * (Zeta23.EF.gammaBracket r : ℂ))) :=
    fun c x => (integrable_Gam w hT x).const_mul c
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [integral_const_mul]
  unfold Gam
  push_cast
  ring

def gen_S2term (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) : ℂ :=
  ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ) *
    ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))
theorem gen_S2main_eq_sum_S2term (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) :
    gen_S2main A w θ T = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T,
      ∑ m₂ ∈ Mrange (Xtr T), gen_S2term A w θ T k₁ m₁ k₂ m₂ := rfl
theorem gen_conj_S2term (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) :
    (starRingEnd ℂ) (gen_S2term A w θ T k₁ m₁ k₂ m₂)
      = ((A k₁ m₁ * A k₂ m₂ : ℝ) : ℂ) *
        ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * (starRingEnd ℂ) (w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))) := by
  unfold gen_S2term
  rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
theorem gen_Pside_sum (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = gen_S2main A w θ T + (starRingEnd ℂ) (gen_S2main A w θ T) := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = gen_S2term A w θ T k₁ m₁ k₂ m₂ + (starRingEnd ℂ) (gen_S2term A w θ T k₂ m₂ k₁ m₁) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    rw [Nat.cast_mul, Nat.cast_mul, Pside_split w hT, gen_conj_S2term A, div_eq_mul_inv,
      Complex.ofReal_mul, mul_assoc, mul_add, mul_add]
    congr 1
    · unfold gen_S2term
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_plus_term w T ha hb n]
      have e3 : (m₁ : ℝ) * k₁ * m₂ * k₂ * n = (m₁ : ℝ) * k₁ * ((m₂ : ℝ) * k₂) * n := by ring
      have e4 : (n : ℝ) * m₁ * k₁ / (m₂ * k₂) = (n : ℝ) * ((m₁ : ℝ) * k₁) / (m₂ * k₂) := by ring
      rw [e3, e4]
    · rw [mul_comm (A k₂ m₂) (A k₁ m₁)]
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_minus_term w T ha hb n]
      have e3 : (m₂ : ℝ) * k₂ * m₁ * k₁ * n = (m₂ : ℝ) * k₂ * ((m₁ : ℝ) * k₁) * n := by ring
      have e4 : (n : ℝ) * m₂ * k₂ / (m₁ * k₁) = (n : ℝ) * ((m₂ : ℝ) * k₂) / (m₁ * k₁) := by ring
      rw [e3, e4]
  rw [sum4_congr hterm]
  simp only [Finset.sum_add_distrib]
  rw [sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (starRingEnd ℂ) (gen_S2term A w θ T k₂ m₂ k₁ m₁)), gen_S2main_eq_sum_S2term A]
  simp only [map_sum]

def gen_qsum (A : ℕ → ℕ → ℝ) (θ T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
    ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
      * F (m₁ * k₁) (m₂ * k₂)
theorem gen_qsum_add (A : ℕ → ℕ → ℝ) (θ T : ℝ) (F G : ℕ → ℕ → ℂ) :
    gen_qsum A θ T (fun a b => F a b + G a b) = gen_qsum A θ T F + gen_qsum A θ T G := by
  unfold gen_qsum
  simp only [mul_add, Finset.sum_add_distrib]
theorem gen_qsum_sub (A : ℕ → ℕ → ℝ) (θ T : ℝ) (F G : ℕ → ℕ → ℂ) :
    gen_qsum A θ T (fun a b => F a b - G a b) = gen_qsum A θ T F - gen_qsum A θ T G := by
  unfold gen_qsum
  simp only [mul_sub, Finset.sum_sub_distrib]
theorem gen_S2D_eq_qsum (A : ℕ → ℕ → ℝ) (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (gen_S2D A w.h θ T : ℂ) = gen_qsum A θ T (fun N₁ N₂ => Kx w.h T ((N₁ : ℝ) / N₂)) := by
  unfold gen_qsum
  exact gen_S2D_eq_sum A hRH w θ hT
theorem gen_qsum_pole (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    gen_qsum A θ T (fun N₁ N₂ => Hc w (I / (2 * T)) * (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
      + Hc w (-I / (2 * T)) / (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)) = gen_P2 A w θ T := by
  unfold gen_qsum
  exact gen_pole_sum A w θ T
theorem gen_qsum_Gam (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    gen_qsum A θ T (fun N₁ N₂ => Gam w T ((N₁ : ℝ) / N₂)) = (gen_M2tr A w.h θ T : ℂ) := by
  unfold gen_qsum
  exact gen_Gam_sum A w θ hT
theorem gen_qsum_Pside (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    gen_qsum A θ T (fun N₁ N₂ => Pside w T ((N₁ : ℝ) / N₂))
      = gen_S2main A w θ T + (starRingEnd ℂ) (gen_S2main A w θ T) := by
  unfold gen_qsum
  exact gen_Pside_sum A w θ hT
theorem gen_qsum_congr_pos (A : ℕ → ℕ → ℝ) (θ T : ℝ) {F G : ℕ → ℕ → ℂ}
    (h : ∀ N₁ N₂ : ℕ, 1 ≤ N₁ → 1 ≤ N₂ → F N₁ N₂ = G N₁ N₂) : gen_qsum A θ T F = gen_qsum A θ T G := by
  unfold gen_qsum
  refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun m₁ hm₁ =>
    Finset.sum_congr rfl fun k₂ hk₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  have h1 : 1 ≤ m₁ * k₁ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm₁).1)
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk₁).1))
  have h2 : 1 ≤ m₂ * k₂ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm₂).1)
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk₂).1))
  rw [h _ _ h1 h2]
theorem gen_S2D_eq (A : ℕ → ℕ → ℝ) (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    gen_S2D A w.h θ T = gen_M2tr A w.h θ T + (gen_P2 A w θ T).re - 2 * (gen_S2main A w θ T).re := by
  have h1 := gen_S2D_eq_qsum A hRH w θ hT
  have h2 : gen_qsum A θ T (fun N₁ N₂ => Kx w.h T ((N₁ : ℝ) / N₂))
      = gen_qsum A θ T (fun N₁ N₂ => (Hc w (I / (2 * T)) * (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
          + Hc w (-I / (2 * T)) / (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
          - Pside w T ((N₁ : ℝ) / N₂)) + Gam w T ((N₁ : ℝ) / N₂)) := by
    refine gen_qsum_congr_pos A θ T fun N₁ N₂ hN₁ hN₂ => ?_
    have hpos : (0 : ℝ) < (N₁ : ℝ) / N₂ := by
      have a1 : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
      have a2 : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
      positivity
    exact Kx_eq hRH w hT hpos
  rw [h2, gen_qsum_add A, gen_qsum_sub A, gen_qsum_pole A w θ hT, gen_qsum_Pside A w θ hT, gen_qsum_Gam A w θ hT] at h1
  have h3 := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at h3
  linarith only [h3]

end Gram979.EF
end

end

section


/- Extra logarithms in the compact Fourier packet. -/

noncomputable section
open Filter Topology Complex BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace Gram979.Poisson

/-- The original STVA217 packet with an optional second logarithm. -/
def extra : Order → ℝ → ℝ
  | .first, _ => 1
  | .second, x => Real.log x

def powLog (i : Order) (x : ℝ) := Real.log x ^ i.n
def cut (i : Order) (T : ℝ) (m : ℕ) :=
  dco (Xtr T) m * extra i m

theorem cut_eq (i : Order) (T : ℝ) (m : ℕ) :
    cut i T m = powLog i m * vcut ((m:ℝ) / Xtr T) := by
  cases i <;> simp only [cut, dco, extra, powLog, Order.n] <;> ring

@[simp] theorem powLog_zero (i : Order) : powLog i 0 = 0 := by
  cases i <;> simp [powLog, Order.n]

@[simp] theorem cut_zero (i : Order) (T : ℝ) : cut i T 0 = 0 := by
  simp [cut_eq]

theorem cut_eq_zero (i : Order) {T : ℝ} (hT : 0 < T) {m : ℕ}
    (hm : m ∉ Mrange (Xtr T)) : cut i T m = 0 := by
  rw [cut, dco_eq_zero_of_notMem (Xtr_pos hT) hm, zero_mul]

def freq (h k m n l : ℕ) := Real.log ((n:ℝ) * m * h / (l * k))
def kernel (w : Weight) (T : ℝ) (h k m n l : ℕ) : ℂ :=
  ((1 / Real.sqrt ((m:ℝ) * h * l * k * n):ℝ):ℂ) *
    ((T:ℂ) * w.k (T * freq h k m n l))

def packet (j : Order) (w : Weight) (T : ℝ) (h k m n : ℕ) : ℂ :=
  ∑ l ∈ Mrange (Xtr T), (cut j T l:ℂ) * kernel w T h k m n l

theorem packet_first (w : Weight) {T : ℝ} (hT : 1 ≤ T)
    {h k m n : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    packet .first w T h k m n = ∑' j : ℤ, Iterm2 w T h k m n j := by
  simpa only [packet, kernel, cut, extra, mul_one, freq] using
    (S2main_inner w hT hh hk hm hn).2

theorem freq_eq (h k m n l : ℕ) :
    freq h k m n l = Real.log (Aof h k m n / l) := by
  unfold freq Aof
  congr 1
  ring

theorem abs_k_le (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖w.k x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -w.kappa) (b := w.kappa)).exists_bound_of_continuousOn
    w.k_contDiff.continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  by_cases h : w.k x = 0
  · rw [h, norm_zero]; exact abs_nonneg _
  · exact (hC x (abs_le.mp (w.k_supp x h))).trans (le_abs_self _)

/-- A set of integers of diameter at most D has at most D + 1 elements. -/
theorem card_le {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a:ℝ) - b ≤ D) : (S.card:ℝ) ≤ D + 1 := by
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := S.min'_mem hS
    have hs : S ⊆ Finset.Icc a (⌊D⌋₊ + a) := by
      intro b hb
      refine Finset.mem_Icc.mpr ⟨S.min'_le _ hb, ?_⟩
      have hba : a ≤ b := S.min'_le _ hb
      have hb' : b-a ≤ ⌊D⌋₊ := Nat.le_floor (by
        rw [Nat.cast_sub hba]
        exact h b hb a ha)
      omega
    have hcard := Finset.card_le_card hs
    rw [Nat.card_Icc] at hcard
    have hb : S.card ≤ ⌊D⌋₊ + 1 := by omega
    exact (show (S.card:ℝ) ≤ (⌊D⌋₊:ℝ) + 1 by exact_mod_cast hb).trans
      (add_le_add_left (Nat.floor_le hD) _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

theorem support_bounds {A l κ T X : ℝ}
    (ha : 0 < A) (hl : 0 < l) (hlX : l ≤ 2 * X) (hκ : 0 < κ) (hT : 2 * κ ≤ T)
    (hk : |T * Real.log (A / l)| ≤ κ) :
    |Real.log (A / l)| ≤ κ/T ∧ A ≤ 2*l ∧
    A-l ≤ 4*X*κ/T ∧ l-A ≤ 4*X*κ/T := by
  have hT0 : 0 < T := by linarith
  have hX : 0 < X := by linarith
  rw [abs_mul, abs_of_pos hT0, mul_comm T, ← le_div_iff₀ hT0] at hk
  have he : κ/T ≤ 1/2 := by rw [div_le_iff₀ hT0]; linarith
  have h₁ : 1-κ/T ≤ l/A := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < l/A by positivity)
    rw [← inv_div, Real.log_inv, inv_div] at ht
    linarith only [ht, (abs_le.mp hk).2]
  have h₂ : 1-κ/T ≤ A/l := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < A/l by positivity)
    linarith only [ht, (abs_le.mp hk).1]
  have hA : A ≤ 2*l := by
    have ht : 1/2 ≤ l/A := by linarith
    rw [le_div_iff₀ ha] at ht
    linarith
  refine ⟨hk, hA, ?_, ?_⟩
  · rw [le_div_iff₀ ha] at h₁
    calc A-l ≤ A * (κ/T) := by linarith
      _ ≤ 4*X * (κ/T) := by gcongr; linarith
      _ = _ := by ring
  · rw [le_div_iff₀ hl] at h₂
    calc l-A ≤ l * (κ/T) := by linarith
      _ ≤ 4*X * (κ/T) := by gcongr; linarith
      _ = _ := by ring

theorem denom_le {h k m n l : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hl : Aof h k m n ≤ 2 * l) :
    1 / Real.sqrt ((m:ℝ)*h*l*k*n) ≤ 2 / (Aof h k m n * k) := by
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he : Aof h k m n * k = (n:ℝ)*m*h := div_mul_cancel₀ _ hk'.ne'
  have hprod : ((Aof h k m n * k)/2)^2 ≤ (m:ℝ)*h*l*k*n := by
    calc ((Aof h k m n * k)/2)^2
        = (Aof h k m n*k) * (Aof h k m n/4) * k := by ring
      _ ≤ (Aof h k m n*k) * (l:ℝ) * k := by gcongr; linarith
      _ = _ := by rw [he]; ring
  have hs : Aof h k m n * k/2 ≤ Real.sqrt ((m:ℝ)*h*l*k*n) :=
    Real.le_sqrt (by positivity) (by positivity) |>.mpr hprod
  have hs0 : 0 < Real.sqrt ((m:ℝ)*h*l*k*n) := lt_of_lt_of_le (by positivity) hs
  rw [div_le_div_iff₀ hs0 (by positivity)]
  linarith

theorem xtr_ge {T : ℝ} (hT : 1 ≤ T) : T ≤ Xtr T := by
  simpa only [Xtr, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (show (1:ℝ) ≤ 3/2 by norm_num)

theorem weighted_kernel_le (w : Weight) {T C : ℝ} (hT : 2*w.kappa ≤ T)
    (hC0 : 0 ≤ C) (hC : ∀ x, ‖w.k x‖ ≤ C)
    {h k m n l : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hl : l ∈ Mrange (Xtr T)) (hkl : w.k (T * freq h k m n l) ≠ 0) :
    ‖(dco (Xtr T) l:ℂ) * kernel w T h k m n l *
      ((Real.log l:ℂ) - (Real.log (Aof h k m n):ℂ))‖ ≤
    (|Real.log (Aof h k m n)| + 1) * (2 / (Aof h k m n * k)) * C * w.kappa := by
  have hκ := w.kappa_pos
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  have hl0 : (0:ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
  have hkl' := w.k_supp _ hkl
  rw [freq_eq] at hkl'
  obtain ⟨h₁,h₂,_⟩ := support_bounds ha hl0 (mem_Mrange_le hX.le hl) hκ hT hkl'
  rw [Real.log_div ha.ne' hl0.ne', abs_sub_comm] at h₁
  have h₃ : dco (Xtr T) l ≤ |Real.log (Aof h k m n)| + 1 := by
    have he : w.kappa / T ≤ 1 := (div_le_iff₀ hT0).mpr (by linarith)
    exact (dco_le_log _ _).trans (by
      linarith only [he, (abs_le.mp h₁).2, le_abs_self (Real.log (Aof h k m n))])
  unfold kernel
  simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dco_nonneg _ _), abs_of_pos hT0,
    abs_of_nonneg (show 0 ≤ 1 / Real.sqrt ((m:ℝ)*h*l*k*n) by positivity)]
  calc _ ≤ (|Real.log (Aof h k m n)| + 1) *
        (2/(Aof h k m n*k) * (T * C)) * (w.kappa/T) := by
          exact mul_le_mul (mul_le_mul h₃ (mul_le_mul (denom_le hh hk hm hn h₂)
            (mul_le_mul_of_nonneg_left (hC _) hT0.le) (by positivity) (by positivity))
            (by positivity) (by positivity)) h₁ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp

theorem packet_sub_le (w : Weight) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → 2*w.kappa ≤ T → ∀ h k m n : ℕ,
      1 ≤ h → 1 ≤ k → 1 ≤ m → 1 ≤ n →
      ‖packet .second w T h k m n -
        (Real.log (Aof h k m n):ℂ) * packet .first w T h k m n‖ ≤
      D / (k*T) * (|Real.log (Aof h k m n)| + 1) * (Xtr T / Aof h k m n) := by
  obtain ⟨C,hC0,hC⟩ := abs_k_le w
  have hκ := w.kappa_pos
  refine ⟨(8*w.kappa+1)*2*C*w.kappa, by positivity, fun T hT1 hT h k m n hh hk hm hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let S := (Mrange (Xtr T)).filter fun l => w.k (T * freq h k m n l) ≠ 0
  have hb : ∀ l ∈ S, Aof h k m n - l ≤ 4 * Xtr T * w.kappa/T ∧
      (l:ℝ) - Aof h k m n ≤ 4 * Xtr T * w.kappa/T := by
    intro l hl
    obtain ⟨hl,hkl⟩ := Finset.mem_filter.mp hl
    have hl0 : (0:ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    have hw := w.k_supp _ hkl
    rw [freq_eq] at hw
    exact (support_bounds ha hl0 (mem_Mrange_le hX.le hl) hκ hT hw).2.2
  have hs : (S.card:ℝ) ≤ (8*w.kappa+1)*(Xtr T/T) := by
    have hc : (S.card:ℝ) ≤ 8 * Xtr T * w.kappa/T + 1 := by
      refine card_le (by positivity) (fun a ha b hb' => ?_)
      rw [show 8 * Xtr T * w.kappa/T = 2*(4 * Xtr T * w.kappa/T) by ring]
      linarith only [(hb a ha).2, (hb b hb').1]
    have ht : 1 ≤ Xtr T/T := (one_le_div hT0).mpr (xtr_ge hT1)
    rw [show (8*w.kappa+1)*(Xtr T/T) = 8 * Xtr T * w.kappa/T + (Xtr T/T) by ring]
    exact hc.trans (add_le_add le_rfl ht)
  let F := fun l => (dco (Xtr T) l:ℂ) * kernel w T h k m n l *
      ((Real.log l:ℂ) - (Real.log (Aof h k m n):ℂ))
  have he : packet .second w T h k m n -
      (Real.log (Aof h k m n):ℂ) * packet .first w T h k m n = ∑ l ∈ S, F l := by
    unfold packet
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hs' : ∑ l ∈ S, F l = ∑ l ∈ Mrange (Xtr T), F l := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hl' => ?_
      have h0 : w.k (T * freq h k m n l) = 0 := by
        by_contra hne
        exact hl' (Finset.mem_filter.mpr ⟨hl,hne⟩)
      simp only [F,kernel,h0,mul_zero,zero_mul]
    rw [hs']
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [F,cut,extra,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  rw [he]
  let V := (|Real.log (Aof h k m n)| + 1) * (2 / (Aof h k m n * k)) * C * w.kappa
  have hV : 0 ≤ V := by unfold V; positivity
  calc ‖∑ l ∈ S, F l‖ ≤ ∑ l ∈ S, V := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        obtain ⟨hl,hkl⟩ := Finset.mem_filter.mp hl
        exact weighted_kernel_le w hT hC0 hC hh hk hm hn hl hkl
    _ = (S.card:ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8*w.kappa+1)*(Xtr T/T) * V := mul_le_mul_of_nonneg_right hs hV
    _ = _ := by unfold V; ring

theorem packet_zero (j : Order) (w : Weight) {T : ℝ} (hT : 2*w.kappa ≤ T)
    {h k m n : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : 4*Xtr T < Aof h k m n) : packet j w T h k m n = 0 := by
  have hT0 : 0 < T := by linarith only [hT, w.kappa_pos]
  have hX := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  refine Finset.sum_eq_zero fun l hl => ?_
  have h0 : w.k (T * freq h k m n l) = 0 := by
    by_contra e
    have hw := w.k_supp _ e
    rw [freq_eq] at hw
    have hl0 : (0:ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    have hl' := mem_Mrange_le hX.le hl
    have hA := (support_bounds ha hl0 hl' w.kappa_pos hT hw).2.1
    linarith
  simp only [kernel,h0,mul_zero]

end Gram979.Poisson
end

end

section


/- Poisson linearization with a single majorant for both derivative orders. -/

noncomputable section
open Filter Topology Complex BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 800000
namespace Gram979.Poisson

def side (w : Weight) (T : ℝ) (h k m n : ℕ) : ℂ :=
  ∑' r : ℤ, if r = 0 then 0 else Lterm2 w T h k m n r

def target (j : Order) (w : Weight) (T : ℝ) (h k m n : ℕ) : ℂ :=
  (extra j (Aof h k m n):ℂ) * side w T h k m n

theorem xtr_est {T A ε : ℝ} (hT : 1 ≤ T) (hA : 0 < A) (hε : 0 < ε) :
    T ^ (-(1/2):ℝ) * (A/T) ^ (-(1+ε)) ≤ (Xtr T / A) ^ (1+ε) / T := by
  have ht : 0 < T := by linarith
  rw [Real.rpow_neg (show 0 ≤ A/T by positivity), Real.div_rpow hA.le ht.le,
    inv_div, Real.div_rpow (Xtr_pos ht).le hA.le, Xtr, ← Real.rpow_mul ht.le,
    ← mul_div_assoc, ← Real.rpow_add ht, div_right_comm, ← Real.rpow_sub_one ht.ne']
  gcongr
  linarith

theorem near_est {T A ε : ℝ} (hT : 0 < T) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (h : A ≤ 4*Xtr T) :
    1 ≤ 16*(Xtr T / A) ^ (1+ε) ∧ Xtr T / A ≤ 16*(Xtr T / A) ^ (1+ε) := by
  have hx := Xtr_pos hT
  have hy : 1 ≤ 4 * (Xtr T / A) := by rw [← mul_div_assoc, one_le_div hA]; exact h
  have hp : 4 * (Xtr T / A) ≤ 16 * (Xtr T / A) ^ (1+ε) := by
    calc 4 * (Xtr T / A) ≤ (4 * (Xtr T / A)) ^ (1+ε) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy
            (show (1:ℝ) ≤ 1+ε by linarith)
      _ = (4:ℝ)^(1+ε) * (Xtr T / A) ^ (1+ε) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 16 * (Xtr T / A) ^ (1+ε) := by
        have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
          (show 1+ε ≤ (2:ℕ) by norm_num; linarith)
        norm_num at h4
        gcongr
  exact ⟨hy.trans hp, by linarith⟩

theorem packet_extra_le (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → 2*w.kappa ≤ T → ∀ h k m n : ℕ,
      1 ≤ h → 1 ≤ k → 1 ≤ m → 1 ≤ n → ∀ j : Order,
      ‖packet j w T h k m n -
        (extra j (Aof h k m n):ℂ) * packet .first w T h k m n‖ ≤
      D / (k*T) * (|Real.log (Aof h k m n)| + 1) * (Xtr T / Aof h k m n) ^ (1+ε) := by
  obtain ⟨C,hC0,hC⟩ := packet_sub_le w
  refine ⟨16*C,by positivity,fun T hT hκ h k m n hh hk hm hn j => ?_⟩
  have hT0 : 0 < T := by linarith
  have hx := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  cases j with
  | first =>
    rw [extra, Complex.ofReal_one, one_mul, sub_self, norm_zero]; positivity
  | second =>
    by_cases hf : 4 * Xtr T < Aof h k m n
    · simp only [packet_zero _ w hκ hh hk hm hn hf, mul_zero, sub_zero, norm_zero]
      positivity
    · refine (hC T hT hκ h k m n hh hk hm hn).trans ?_
      calc _ ≤ C / (k*T) * (|Real.log (Aof h k m n)| + 1) *
            (16 * (Xtr T / Aof h k m n) ^ (1+ε)) := by
              gcongr; exact (near_est hT0 ha hε hε' (le_of_not_gt hf)).2
        _ = _ := by ring

theorem packet_zeromode (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ D T₀ : ℝ, 0 ≤ D ∧ ∀ T : ℝ, T₀ ≤ T → 1 ≤ T → ∀ h k m n : ℕ,
      1 ≤ h → 1 ≤ k → 1 ≤ m → 1 ≤ n →
      ‖Iterm2 w T h k m n 0‖ ≤
      D / (k*T) * (|Real.log (Aof h k m n)| + 1) * (Xtr T / Aof h k m n) ^ (1+ε) := by
  obtain ⟨C,T₁,hC⟩ := norm_Iterm2_zero_le w
  obtain ⟨T₂,h₂⟩ := Iterm2_eq_zero w
  refine ⟨16*|C|,max T₁ T₂,by positivity,fun T hT hT1 h k m n hh hk hm hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hx := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  by_cases hf : 4 * Xtr T < Aof h k m n
  · rw [h₂ T ((le_max_right _ _).trans hT) h k m n hf 0, norm_zero]
    positivity
  refine (hC T ((le_max_left _ _).trans hT) h k m n hh hk hm hn).trans ?_
  calc _ ≤ |C| / (k*T) * (|Real.log (Aof h k m n)| + 1) := by gcongr; exact le_abs_self _
    _ ≤ |C| / (k*T) * (|Real.log (Aof h k m n)| + 1) *
          (16 * (Xtr T / Aof h k m n) ^ (1+ε)) :=
        le_mul_of_one_le_right (by positivity) (near_est hT0 ha hε hε' (le_of_not_gt hf)).1
    _ = _ := by ring

theorem packet_nonzero (w : Weight) {θ ε : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ D T₀ : ℝ, 0 ≤ D ∧ ∀ T : ℝ, T₀ ≤ T → 1 ≤ T → ∀ h k m n : ℕ,
      1 ≤ h → 1 ≤ k → (k:ℝ) ≤ T ^ θ → 1 ≤ m → 1 ≤ n →
      ‖(vcut ((m:ℝ) / Xtr T):ℂ) * (∑' r : ℤ, if r = 0 then 0 else Iterm2 w T h k m n r) -
        side w T h k m n‖ ≤
      D / (k*T) * (|Real.log (Aof h k m n)| + 1) * (Xtr T / Aof h k m n) ^ (1+ε) := by
  obtain ⟨C,T₁,hC⟩ := Iterm2_sub_Lterm2_le w hθ hθ'
  obtain ⟨D,hD0,hD⟩ := Lin2Aux.tsum_major_int hε hε'
  refine ⟨|C| * D,T₁,by positivity,fun T hT hT1 h k m n hh hk hkT hm hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  have hsI := summable_Iterm2 w hT1 hh hk hm hn
  have hsL := (tsum_Lterm2 w hT0 hh hk hm hn).1
  obtain ⟨hsM,hM⟩ := hD (Aof h k m n / T) (by positivity)
  simp only [← mul_div_assoc] at hsM hM
  have hb : ∀ r : ℤ, r ≠ 0 →
      ‖(vcut ((m:ℝ) / Xtr T):ℂ) * Iterm2 w T h k m n r - Lterm2 w T h k m n r‖ ≤
      (|C| / k * (|Real.log (Aof h k m n)| + 1) * T ^ (-(1/2):ℝ)) *
      (1 + |(r:ℝ)| * Aof h k m n / T) ^ (-(3/2):ℝ) := by
    intro r hr
    refine (hC T hT h k m n hh hk hkT hm hn r hr).trans ?_
    have hrA : 0 ≤ |(r:ℝ)| * Aof h k m n / T := by positivity
    gcongr; exact le_abs_self _
  refine (Lin2Aux.norm_tsum_int_sub_le (v := (vcut ((m:ℝ) / Xtr T):ℂ)) hsI hsL hsM hb).trans ?_
  calc _ ≤ (|C| / k * (|Real.log (Aof h k m n)| + 1) * T ^ (-(1/2):ℝ)) *
          (D * (Aof h k m n / T) ^ (-(1+ε))) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (|C| * D / k * (|Real.log (Aof h k m n)| + 1)) *
          (T ^ (-(1/2):ℝ) * (Aof h k m n / T) ^ (-(1+ε))) := by ring
    _ ≤ (|C| * D / k * (|Real.log (Aof h k m n)| + 1)) *
          ((Xtr T/Aof h k m n) ^ (1+ε) / T) :=
        mul_le_mul_of_nonneg_left (xtr_est hT1 ha hε) (by positivity)
    _ = _ := by ring

theorem abs_extra (j : Order) (A : ℝ) : |extra j A| ≤ |Real.log A| + 1 := by
  cases j <;> simp [extra, abs_nonneg]

theorem norm_vcut_mul (x : ℝ) (z : ℂ) : ‖(vcut x:ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vcut_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (vcut_le_one _)

theorem packet_linearization (w : Weight) {θ ε : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ D T₀ : ℝ, 0 ≤ D ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ h k m n : ℕ,
      1 ≤ h → 1 ≤ k → (k:ℝ) ≤ T ^ θ → 1 ≤ m → 1 ≤ n → ∀ j : Order,
      ‖(vcut ((m:ℝ) / Xtr T):ℂ) * packet j w T h k m n - target j w T h k m n‖ ≤
      D / (k*T) * (|Real.log (Aof h k m n)| + 1)^2 * (Xtr T / Aof h k m n) ^ (1+ε) := by
  obtain ⟨C,hC0,hC⟩ := packet_extra_le w hε hε'
  obtain ⟨D,T₁,hD0,hD⟩ := packet_zeromode w hε hε'
  obtain ⟨E,T₂,hE0,hE⟩ := packet_nonzero w hθ hθ' hε hε'
  let T₀ := max (max T₁ T₂) (max 1 (2*w.kappa))
  have h₀ : 1 ≤ T₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C+D+E,T₀,by positivity,h₀,fun T hT h k m n hh hk hkT hm hn j => ?_⟩
  have ht := h₀.trans hT
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have ha := Lin2Aux.Aof_pos hh hk hm hn
  have hκ : 2*w.kappa ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have ht₁ : T₁ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have ht₂ : T₂ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  let V := vcut ((m:ℝ)/Xtr T)
  let B := |Real.log (Aof h k m n)|+1
  let Z := (Xtr T / Aof h k m n) ^ (1+ε)
  have hB : 1 ≤ B := by unfold B; simp [abs_nonneg]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hS : ‖(V:ℂ) * packet .first w T h k m n - side w T h k m n‖ ≤
      (D+E) / (k*T) * B * Z := by
    rw [packet_first w ht hh hk hm hn, (summable_Iterm2 w ht hh hk hm hn).tsum_eq_add_tsum_ite 0,
      mul_add, add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    have hd := (norm_vcut_mul ((m:ℝ) / Xtr T) _).trans (hD T ht₁ ht h k m n hh hk hm hn)
    have he := hE T ht₂ ht h k m n hh hk hkT hm hn
    exact (add_le_add hd he).trans (by unfold B Z; exact le_of_eq (by ring))
  have he : (V:ℂ) * packet j w T h k m n - target j w T h k m n =
      (V:ℂ) * (packet j w T h k m n -
        (extra j (Aof h k m n):ℂ) * packet .first w T h k m n) +
      (extra j (Aof h k m n):ℂ) * ((V:ℂ) * packet .first w T h k m n - side w T h k m n) := by
    unfold target
    ring
  change ‖(V:ℂ) * _ - _‖ ≤ _ * B^2 * Z
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (extra j (Aof h k m n):ℂ),Complex.norm_real,Real.norm_eq_abs]
  have hc := (norm_vcut_mul ((m:ℝ) / Xtr T) _).trans (hC T ht hκ h k m n hh hk hm hn j)
  have hs := mul_le_mul (abs_extra j (Aof h k m n)) hS (norm_nonneg _) hB0
  refine (add_le_add hc hs).trans ?_
  change C/(k*T)*B*Z + B*((D+E)/(k*T)*B*Z) ≤ _
  calc _ ≤ C/(k*T)*B^2*Z + B*((D+E)/(k*T)*B*Z) := by
        gcongr; exact le_self_pow₀ hB (by decide)
    _ = _ := by ring

end Gram979.Poisson
end

end

section


/- One summable majorant for the three normalized bilinear terms. -/

noncomputable section
open Filter Topology Complex BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 800000
namespace Gram979.Poisson

def weight (d n : ℕ) : ℝ :=
  if d = 0 then (if n = 1 then 1 else 0) else Λ n

@[simp] theorem weight_zero (d : ℕ) : weight d 0 = 0 := by simp [weight]

def amp (i : Order) (d m n : ℕ) := powLog i m * weight d n

theorem weight_le (d n : ℕ) : |weight d n| ≤ (1+Real.log n)^2 := by
  have h := Real.log_natCast_nonneg n
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hΛ' := ArithmeticFunction.vonMangoldt_le_log (n := n)
  unfold weight
  split_ifs <;> simp only [abs_of_nonneg hΛ, abs_zero,abs_one] <;> nlinarith

theorem powLog_le (i : Order) (x : ℝ) :
    |powLog i x| ≤ (|Real.log x|+1)^2 := by
  have h := abs_nonneg (Real.log x)
  cases i <;> simp only [powLog,Order.n,abs_pow,pow_one] <;> nlinarith

theorem amp_le (i : Order) (d : ℕ) {T : ℝ} (hT : 1 ≤ T)
    {h k m n : ℕ} (hh : 1 ≤ h) (hhT : (h:ℝ) ≤ T) (hk : 1 ≤ k)
    (hkT : (k:ℝ) ≤ T) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |amp i d m n| * (|Real.log (Aof h k m n)|+1)^2 ≤
      (1+Real.log m)^4 * (1+Real.log n)^4 * (1+Real.log T)^2 := by
  have h₁ := Real.log_natCast_nonneg m
  have h₂ := Real.log_natCast_nonneg n
  have h₃ := Real.log_nonneg hT
  have h₄ := Lin2Aux.abs_log_Aof_le hh hhT hk hkT hm hn
  have h₅ : |Real.log (Aof h k m n)|+1 ≤ (1+Real.log m)*(1+Real.log n)*(1+Real.log T) := by
    linarith only [h₄, mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃,
      mul_nonneg (mul_nonneg h₁ h₂) h₃]
  have h₆ : |powLog i m| ≤ (1+Real.log m)^2 := by
    simpa only [abs_of_nonneg h₁,add_comm (Real.log m) 1] using powLog_le i m
  rw [amp,abs_mul]
  calc _ ≤ (1+Real.log m)^2 * (1+Real.log n)^2 *
        ((1+Real.log m)*(1+Real.log n)*(1+Real.log T))^2 := by
          gcongr
          exact weight_le d n
    _ = _ := by ring

def env (ε : ℝ) (m : ℕ) := (1+Real.log m)^4 * (m:ℝ)^(-(1+ε))

theorem env_pos (ε : ℝ) (m : ℕ) : 0 ≤ env ε m := by
  unfold env; positivity

theorem summable_env {ε : ℝ} (hε : 0 < ε) : Summable (env ε) := by
  have hs : Summable (fun m : ℕ => (1+1/(ε/8))^4 * (m:ℝ)^(-(1+ε/2))) :=
    (Real.summable_nat_rpow.mpr (by linarith only [hε])).mul_left _
  refine Summable.of_nonneg_of_le (env_pos ε) (fun m => ?_) hs
  unfold env
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1+ε) ≠ 0), mul_zero]
    positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hl : 1+Real.log m ≤ (1+1/(ε/8)) * (m:ℝ)^(ε/8) := by
    have h₁ := Real.log_le_rpow_div hm0.le (show 0 < ε/8 by positivity)
    have h₂ := Real.one_le_rpow hm' (show 0 ≤ ε/8 by positivity)
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add h₂ h₁
  have hlog := Real.log_natCast_nonneg m
  calc _ ≤ ((1+1/(ε/8)) * (m:ℝ)^(ε/8))^4 * (m:ℝ)^(-(1+ε)) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hm0.le, mul_assoc, ← Real.rpow_add hm0]
      congr 2
      push_cast
      ring

theorem summable_env2 {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : ℕ × ℕ => env ε p.1 * env ε p.2) :=
  Summable.mul_of_nonneg (summable_env hε) (summable_env hε) (env_pos _) (env_pos _)

theorem kernel_summable (w : Weight) {T : ℝ} (hT : 0 < T)
    {h k m l : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (a : ℕ → ℂ) : Summable (fun n => a n * kernel w T h k m n l) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hmh := one_le_mul_of_one_le_of_one_le hm' hh'
  apply summable_of_ne_finset_zero
    (s := Finset.range (⌊(l:ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hn' : (l:ℝ) * k * Real.exp (w.kappa / T) < n :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn'
  have hz : w.k (T * freq h k m n l) = 0 := by
    unfold freq
    refine PO.bump_log_eq_zero (Bump.ofWeight w) hT (by positivity) (Or.inr ?_)
    rw [lt_div_iff₀ (by positivity)]
    calc Real.exp ((Bump.ofWeight w).kappa / T) * ((l:ℝ) * k)
        = (l:ℝ) * k * Real.exp (w.kappa / T) := by rw [mul_comm]; rfl
      _ < (n:ℝ) * 1 := by rw [mul_one]; exact hn'
      _ ≤ (n:ℝ) * ((m:ℝ) * h) := mul_le_mul_of_nonneg_left hmh hn0.le
      _ = _ := by ring
  simp only [kernel,hz,mul_zero]

theorem sum_packet (j : Order) (w : Weight) {T : ℝ} (hT : 0 < T)
    {h k m : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (a : ℕ → ℂ) :
    Summable (fun n => a n * packet j w T h k m n) ∧
    ∑' n, a n * packet j w T h k m n =
      ∑ l ∈ Mrange (Xtr T), (cut j T l:ℂ) * ∑' n, a n * kernel w T h k m n l := by
  let F := fun l n => (cut j T l:ℂ) * (a n * kernel w T h k m n l)
  have hF : ∀ l ∈ Mrange (Xtr T), Summable (F l) := fun l hl =>
    (kernel_summable w hT hh hk hm (Finset.mem_Icc.mp hl).1 a).mul_left _
  have he : (fun n => a n * packet j w T h k m n) =
      (fun n => ∑ l ∈ Mrange (Xtr T), F l n) := by
    funext n
    rw [packet,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold F; ring
  rw [he]
  refine ⟨summable_sum hF, ?_⟩
  rw [Summable.tsum_finsetSum hF]
  exact Finset.sum_congr rfl fun l _ => tsum_mul_left

def lcoef (i j : Order) (d h k m n : ℕ) : ℂ :=
  ((amp i d m n * powLog j (Aof h k m n):ℝ):ℂ)

@[simp] theorem lcoef_zero (i j : Order) (d h k m : ℕ) : lcoef i j d h k m 0 = 0 := by
  simp [lcoef,amp]

@[simp] theorem lcoef_zero_left (i j : Order) (d h k n : ℕ) : lcoef i j d h k 0 n = 0 := by
  simp [lcoef,amp]

theorem summable_triple (i j : Order) (d : ℕ) (w : Weight)
    {T : ℝ} (hT : 0 < T) {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    Summable (fun p : ℕ × ℕ × ℕ => ‖lcoef i j d h k p.1 p.2.1‖ *
      ‖wtwo w.h T ((((p.2.2+1) * (p.1*p.2.1) : ℕ):ℝ) * h / k)‖) := by
  obtain ⟨C,hC0,hC⟩ := Lin2Aux.norm_wtwo_le w 2
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let c := 2 * π * h / (k*T)
  have hc : 0 < c := by unfold c; positivity
  let U := (h:ℝ)+k
  have hU : 1 ≤ U := by unfold U; linarith
  let K := C / c^2 * (1+Real.log U)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : Summable (fun m : ℕ => 1 / (m : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hu' : Summable (fun l : ℕ => 1 / ((l:ℝ)+1)^2) := by
    have hs := (summable_nat_add_iff 1).mpr hu
    refine hs.congr fun l => ?_
    push_cast
    rfl
  have hv := summable_env (show (0:ℝ) < 1 by norm_num)
  have hd : Summable (fun p : ℕ × ℕ × ℕ =>
      K * (env 1 p.1 * (env 1 p.2.1 * (1/((p.2.2:ℝ)+1)^2)))) :=
    (Summable.mul_of_nonneg hv
      (Summable.mul_of_nonneg hv hu' (env_pos _) (fun _ => by positivity))
      (env_pos _) (fun p => mul_nonneg (env_pos _ _) (by positivity))).mul_left K
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hd
  obtain ⟨m,n,l⟩ := p
  simp only
  have hb := mul_nonneg hK
    (mul_nonneg (env_pos 1 m) (mul_nonneg (env_pos 1 n) (show 0 ≤ 1/((l:ℝ)+1)^2 by positivity)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [lcoef_zero_left,norm_zero,zero_mul]; exact hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lcoef_zero,norm_zero,zero_mul]; exact hb
  have hx : 2 * π * ((((l+1) * (m*n) : ℕ):ℝ)*h/k) / T = c * (((l:ℝ)+1)*(m*n)) := by
    unfold c; push_cast; ring
  have hw : ‖wtwo w.h T ((((l+1) * (m*n) : ℕ):ℝ)*h/k)‖ ≤ C / (c * (((l:ℝ)+1)*(m*n)))^2 := by
    refine (hC T _).trans ?_
    rw [hx]
    have hp : 0 < c * (((l:ℝ)+1)*(m*n)) := by positivity
    rw [abs_of_pos hp]
    exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hp.le (by linarith) 2)
  have hf : ‖lcoef i j d h k m n‖ ≤ (1+Real.log m)^4 * (1+Real.log n)^4 * (1+Real.log U)^2 := by
    rw [lcoef,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (powLog_le j _) (abs_nonneg _)).trans ?_
    exact amp_le i d hU hh (by unfold U; linarith) hk (by unfold U; linarith) hm hn
  refine (mul_le_mul hf hw (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold K env
  simp only [Real.rpow_neg (Nat.cast_nonneg _), show (1:ℝ)+1 = (2:ℕ) by norm_num,
    Real.rpow_natCast]
  field_simp

end Gram979.Poisson
end

end

section



/- Joint asymptotics for a pair of fixed mollifier indices.
   The summation identities use Knausgård STVA217, part 15. -/

noncomputable section
open Filter Topology Complex BHB BHB.Red Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1100000
namespace Gram979.Poisson

def front (i j : Order) (d : ℕ) (w : Weight) (T : ℝ) (h k : ℕ) : ℂ :=
  ∑ m ∈ Mrange (Xtr T), (cut i T m:ℂ) *
    ∑' n, (weight d n:ℂ) * packet j w T h k m n

def back (i j : Order) (d : ℕ) (w : Weight) (T : ℝ) (h k : ℕ) : ℂ :=
  ∑' m : ℕ, (powLog i m:ℂ) * ∑' n, (weight d n:ℂ) * target j w T h k m n

theorem raw_eq (i j : Order) {d : ℕ} (hd : d ≤ 1) (h k M : ℕ) :
    raw i.n j.n d h k M =
      ∑ r ∈ M.divisors, ∑ n ∈ r.divisors, lcoef i j d h k (r/n) n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · rw [raw_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hr).ne')]
    · simp [lcoef, amp, powLog, weight,Aof]
    · intro n _ hn
      simp [lcoef,amp,weight,hn]
  · rw [raw_one]
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
    have he : Aof h k (r/n) n = (r:ℝ) * h / k := by
      rw [Aof,Nat.cast_div (Nat.dvd_of_mem_divisors hn) hn',mul_div_cancel₀ _ hn']
    rw [lcoef,amp,he,Nat.cast_div (Nat.dvd_of_mem_divisors hn) hn']
    simp [powLog,weight]

theorem powLog_eq (i : Order) (x : ℝ) : powLog i x = Real.log x * extra i x := by
  cases i <;> simp [powLog,extra,Order.n,pow_two]

theorem back_eq (i j : Order) {d : ℕ} (hd : d ≤ 1) (w : Weight)
    {T : ℝ} (hT : 0 < T) {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    (starRingEnd ℂ) (back i j d w T h k) =
      ((1/(k:ℝ):ℝ):ℂ) * dualInner false w T (fun _ => raw i.n j.n d) h k := by
  have ht := tsum_divisors_divisors_mul (c := lcoef i j d h k)
    (W := fun M => wtwo w.h T ((M:ℝ)*h/k)) (lcoef_zero i j d h k)
    (lcoef_zero_left i j d h k) (summable_triple i j d w hT hh hk)
  have hM : dualInner false w T (fun _ => raw i.n j.n d) h k =
      ∑' m : ℕ, ∑' n : ℕ, lcoef i j d h k m n *
        ∑' l : ℕ, wtwo w.h T ((((l+1)*(m*n):ℕ):ℝ)*h/k) := by
    rw [← ht]; simp only [dualInner,phase,Bool.false_eq_true,if_false,Nat.cast_mul,raw_eq i j hd]
  rw [hM, back, Complex.conj_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [target,map_mul,Complex.conj_ofReal,map_mul,Complex.conj_ofReal,side,
    (tsum_Lterm2 w hT hh hk hm hn).2,lcoef,amp,powLog_eq j]
  push_cast; ring

theorem rpow_Aof {T ε : ℝ} (hT : 0 < T)
    {h k m n : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Xtr T/Aof h k m n)^(1+ε) =
      ((k:ℝ)*Xtr T/h)^(1+ε) * ((m:ℝ)^(-(1+ε)) * (n:ℝ)^(-(1+ε))) := by
  have hx := Xtr_pos hT
  have he : Xtr T/Aof h k m n = ((k:ℝ)*Xtr T/h) * (((m:ℝ)*n)⁻¹) := by unfold Aof; field_simp
  rw [he,Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity)]

theorem pair_estimate (w : Weight) {θ ε : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ h k : ℕ,
      1 ≤ h → (h:ℝ) ≤ T ^ θ → 1 ≤ k → (k:ℝ) ≤ T ^ θ →
      ∀ i j : Order, ∀ d : ℕ,
      ‖front i j d w T h k - back i j d w T h k‖ ≤
      C / (k*T) * ((k:ℝ)*Xtr T/h)^(1+ε) * (1+Real.log T)^2 := by
  obtain ⟨D,T₀,hD,h₀,hlin⟩ := packet_linearization w hθ hθ' hε hε'
  let V := fun p : ℕ × ℕ => env ε p.1 * env ε p.2
  have hV : Summable V := summable_env2 hε
  have hv : 0 ≤ ∑' p, V p := tsum_nonneg (fun _ => mul_nonneg (env_pos _ _) (env_pos _ _))
  refine ⟨D*(∑' p, V p),T₀,by positivity,h₀,fun T hT h k hh hhT hk hkT i j d => ?_⟩
  have ht := h₀.trans hT
  have hT0 : 0 < T := by linarith
  have hx := Xtr_pos hT0
  have hθT : T^θ ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht (show θ ≤ 1 by linarith)
  let D₀ := D / (k*T) * ((k:ℝ)*Xtr T/h)^(1+ε) * (1+Real.log T)^2
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  let P := fun m n => (weight d n:ℂ) * packet j w T h k m n
  let Q := fun m n => (weight d n:ℂ) * target j w T h k m n
  let F := fun p : ℕ × ℕ => (cut i T p.1:ℂ) * P p.1 p.2 - (powLog i p.1:ℂ) * Q p.1 p.2
  have hpt : ∀ p, ‖F p‖ ≤ D₀ * V p := by
    rintro ⟨m,n⟩
    have hv0 : 0 ≤ D₀ * V (m,n) := mul_nonneg hD₀ (mul_nonneg (env_pos _ _) (env_pos _ _))
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [F] using hv0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [F,P,Q] using hv0
    have he : F (m,n) = (amp i d m n:ℂ) *
        ((vcut ((m:ℝ)/Xtr T):ℂ) * packet j w T h k m n - target j w T h k m n) := by
      simp only [F,P,Q,amp,cut_eq,Complex.ofReal_mul]
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hlin T hT h k m n hh hk hkT hm hn j) (abs_nonneg _)).trans ?_
    rw [rpow_Aof hT0 hh hk hm hn]
    let R := D / (k*T) * (((k:ℝ)*Xtr T/h)^(1+ε) *
      ((m:ℝ)^(-(1+ε)) * (n:ℝ)^(-(1+ε))))
    have hr : 0 ≤ R := by unfold R; positivity
    calc _ = |amp i d m n| * (|Real.log (Aof h k m n)| + 1)^2 * R := by unfold R; ring
      _ ≤ (1+Real.log m)^4 * (1+Real.log n)^4 * (1+Real.log T)^2 * R :=
        mul_le_mul_of_nonneg_right (amp_le i d ht hh (hhT.trans hθT) hk (hkT.trans hθT) hm hn) hr
      _ = _ := by simp only [D₀,V,R,env]; ring
  have hs : Summable (fun p => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hV.mul_left _)
  have hre := Lin2Aux.tsum_sub_rearrange (s := Mrange (Xtr T))
    (α := fun m => (cut i T m:ℂ)) (β := fun m => (powLog i m:ℂ)) (P := P) (Q := Q)
    (fun m hm => by rw [cut_eq_zero i hT0 hm,Complex.ofReal_zero])
    (by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact (sum_packet j w hT0 hh hk hm (fun n => (weight d n:ℂ))).1.mul_left _)
    hs.of_norm
  change ‖(∑ m ∈ Mrange (Xtr T), (cut i T m:ℂ) * ∑' n, P m n) -
    ∑' m : ℕ, (powLog i m:ℂ) * ∑' n, Q m n‖ ≤ _
  rw [hre]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hpt (hV.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  unfold D₀
  exact le_of_eq (by ring)
end Gram979.Poisson
end

end

section



/- SPDX-License-Identifier: Apache-2.0
   The unweighted gamma integral gives a second copy of the prime kernel
   with the point mass at n = 1. Integrability and distribution of the
   finite sums adapt the corresponding gamma lemmas of STVA217 part 15. -/

noncomputable section
open MeasureTheory Filter Topology Complex BHB BHB.Red BHB.Red.S2DAux Distinct67.MarkedGram
open scoped BigOperators ArithmeticFunction Real
set_option maxHeartbeats 1200000

namespace Gram979.EF
open Poisson

def main (d : ℕ) (A B : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) :=
  ∑ h ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ k ∈ Krange θ T, ∑ l ∈ Mrange (Xtr T),
    ((A h m * B k l : ℝ):ℂ) * ∑' n, (weight d n:ℂ) * kernel w T h k m n l

theorem main_one (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) :
    main 1 A A w θ T = gen_S2main A w θ T := by
  unfold main gen_S2main
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  refine tsum_congr fun n => ?_
  simp only [kernel,weight,one_ne_zero,if_false,freq]
  push_cast
  ring

def plain (A : ℕ → ℕ → ℝ) (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ r : ℝ, h (r / T) * ‖gen_Ztr A θ T (1/2 + (r:ℂ)*I)‖^2

def flat (w : Weight) (T x : ℝ) : ℂ :=
  (1/(2*π):ℂ) * ∫ r : ℝ, (w.h (r/T):ℂ) * cexp (-(I * (r:ℂ) * (Real.log x:ℂ)))

theorem integrable_flat (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun r : ℝ => (w.h (r/T):ℂ) * cexp (-(I * (r:ℂ) * (Real.log x:ℂ)))) := by
  refine (w.h_int.comp_div hT.ne').ofReal.mul_bdd (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r => ?_)
  simp [Complex.norm_exp]

theorem flat_eq (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    flat w T x = (T:ℂ) * w.k (T * Real.log x) := by
  have h := w.inv (-(T*Real.log x))
  rw [neg_neg] at h
  have hs := Measure.integral_comp_div (fun s : ℝ => (w.h s:ℂ) * cexp
    (I * (s:ℂ) * ((-(T*Real.log x):ℝ):ℂ))) T
  rw [abs_of_pos hT,Complex.real_smul] at hs
  rw [flat,← h,mul_left_comm (T:ℂ),← hs]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div]
  congr 2
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

theorem plain_integrand_eq (A : ℕ → ℕ → ℝ) (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((w.h (r / T) * ‖gen_Ztr A θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((w.h (r / T) : ℂ)
            * cexp (-(I * (r : ℂ) * (Real.log (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)))
           ) := by
  rw [Complex.ofReal_mul, gen_normSq_Ztr_eq A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [cpow_mul_conj_line (one_le_mul_of_mem hk₁ hm₁) (one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring
theorem plain_sum (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((A k₁ m₁ * A k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * flat w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = (plain A w.h θ T : ℂ) := by
  unfold plain
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [plain_integrand_eq A]
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((w.h (r / T) : ℂ)
      * cexp (-(I * (r : ℂ) * (Real.log x : ℂ))))) :=
    fun c x => (integrable_flat w hT x).const_mul c
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [integral_const_mul]
  unfold flat
  push_cast
  ring


theorem main_zero (A : ℕ → ℕ → ℝ) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    main 0 A A w θ T = (plain A w.h θ T:ℂ) := by
  rw [← plain_sum A w θ hT]
  unfold main
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [tsum_eq_single 1]
  · rw [flat_eq w hT]
    simp only [kernel,freq,weight,if_true, Nat.cast_one,one_mul,mul_one,
      Nat.cast_mul, mul_assoc]
    push_cast
    ring
  · intro n hn
    simp [weight,hn]

end Gram979.EF
end

end

#print axioms Gram979.weightedCoefficients_limit
#print axioms Gram979.logHeight_dev_bound
#print axioms Gram979.dual_scaledRaw_limit
#print axioms Gram979.EF.gen_S2D_eq
#print axioms Gram979.Poisson.pair_estimate
#print axioms Gram979.EF.main_zero
