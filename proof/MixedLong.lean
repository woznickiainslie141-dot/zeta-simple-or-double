/-
SPDX-License-Identifier: Apache-2.0
Long-label estimates for the cubic divisor coefficient κ₃ = (Λ log²) * 1.
Adapted from Kristian Muri Knausgård's STVA217, commit
b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b, HighPrime.reduced_kap2_DB and
Distinct67.WPD.LongDev. The new local bound uses DB 3 instead of DB 2.
The decay exponent is 8, the log loss is 3+6 and the required dyadic
saving parameter is A+B+11. The exceptional-set exponent is B+14.
-/
import Mathlib.Analysis.BoundedVariation
import MixedArithmetic
import Low90.Third

noncomputable section
set_option maxHeartbeats 2500000
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace HighPrime
open BHB.Arith

theorem cube_log_nonneg (m : ℕ) : 0 ≤ (1+Real.log m)^3 :=
  pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) _
theorem reduced_kap3_DB {g : ℕ} (hg : 1 ≤ g) (r : ℕ) :
    DB 3 ((1+Real.log g)^3) (rd (Mixed979.kap 2) g r) := by
  intro n
  have hg₀ : (g:ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hglog := Real.log_natCast_nonneg g
  have hnlog := Real.log_natCast_nonneg n
  by_cases hn : n = 0
  · subst n
    simp [rd,Mixed979.kap,dtau]
  unfold rd
  split_ifs
  · have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (Mixed979.kap_nonneg 2 _)]
    have hk := Mixed979.kap_le 2 (g*n)
    rw [Nat.cast_mul,Real.log_mul hg₀ hn₀] at hk
    have hu : Real.log g+Real.log n ≤ (1+Real.log g)*(1+Real.log n) := by
      nlinarith only [hglog, hnlog, mul_nonneg hglog hnlog]
    have hs := pow_le_pow_left₀ (add_nonneg hglog hnlog) hu 3
    rw [mul_pow] at hs
    exact (hk.trans hs).trans (le_mul_of_one_le_right (by positivity) (one_le_dtau (by decide) hn))
  · rw [abs_zero]
    positivity [dtau_nonneg 3 n]
end HighPrime
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
theorem lcu_gen3 {θ' : ℝ} (hθ0 : 0 < θ') (hθ1 : θ' < 1 / 2) {H : ℝ → ℝ} (hH : Adm H) {θ₁ h : ℝ}
    (hcut : θ' + 5 * eps θ' ≤ θ₁) (hh : h ≤ 1 - 3 * eps θ') :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop, ∀ (v : ℕ → ℝ) (M : ℝ), 0 ≤ M → v 0 = 0 →
      (∀ n, |v n| ≤ M) → SuppGt (T ^ θ₁) v → SuppLe (T ^ h) v →
      LCU θ' H T (dconv v (Mixed979.kap 2)) (C * M * Real.log T ^ c) := by
  obtain ⟨C, T₀, c, hC, hband⟩ := D9.large_conductor_band_V hθ0 hθ1 H hH 3
  refine ⟨16 * C, c + 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  intro v M hM hv0 hvb hlowv hupv
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith only [hθ0, hθ1, hL])
  have hX0 : X0 θ' T ≤ A0 θ' T * T ^ θ₁ := by
    unfold X0 A0
    rw [← Real.rpow_add hTpos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hcut])
  have hupA : SuppLe (A0 θ' T) v := D9.LargeCondAux.suppLe_mono hupv
    (Real.rpow_le_rpow_of_exponent_le hT1 hh)
  intro g r Q hg hr hQ hcap
  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith only [hθ0, hθ1, hg1]) hgT
  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd v g₁ (r * (g / g₁))) (rd (Mixed979.kap 2) (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 3 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap3_DB h2 r) hM (HighPrime.cube_log_nonneg (g/g₁))⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ' H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ θ₁ / g) (rd v g₁ (r * (g / g₁))) := by
      apply BHB.Arith.T2.suppGt_mono (hlowv.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ' T) (rd v g₁ (r * (g / g₁))) := by
      apply D9.LargeCondAux.suppLe_mono (hupA.rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    have := hband T hT₀ g (T ^ θ₁) M _ _ _ hg hM (HighPrime.cube_log_nonneg (g/g₁)) hX0
      ((D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁ _).mono (by decide) le_rfl hM)
      (HighPrime.reduced_kap3_DB h2 r) hlow hupp
    simpa [K, b, mul_comm, mul_assoc, mul_left_comm] using this
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv v (Mixed979.kap 2)) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv v (Mixed979.kap 2) hg r
  rw [hrd]
  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (16 * C * M * Real.log T ^ (c + 3)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 8 * C * M * Real.log T ^ (c + 3) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 3 ≤ 8 * Real.log T ^ 3 := by
        have hstep : 1 + Real.log (g / g₁ : ℕ) ≤ 2 * Real.log T := by linarith only [hL,hl]
        exact (pow_le_pow_left₀ (by positivity) hstep 3).trans_eq (by ring)
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith only [hθ0, hθ1, hL]) c
      calc K g₁ = C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 3 * Real.log T ^ c := rfl
        _ ≤ C * M * (8 * Real.log T ^ 3) * Real.log T ^ c := by gcongr
        _ = 8 * C * M * Real.log T ^ (c + 3) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 8 * C * M * Real.log T ^ (c + 3) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (8 * C * M * Real.log T ^ (c + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 3)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ wt g r * (16 * C * M * Real.log T ^ (c + 3)) := by
          have hw : 0 ≤ wt g r := by unfold wt; positivity
          have : 8 * C * M * Real.log T ^ (c + 3) ≤ 16 * C * M * Real.log T ^ (c + 3) := by
            have : 0 ≤ C * M * Real.log T ^ (c + 3) := by positivity
            nlinarith only [this]
          exact mul_le_mul_of_nonneg_left this hw
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')))
      ≤ (wt g r * (16 * C * M * Real.log T ^ (c + 3))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 16 * C * M * Real.log T ^ (c + 3) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) := by ring
end LongDev
open ReflectedSmall
namespace SCU
theorem taper_series_gen3 (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
        Summable (fun j : ℕ => (rd (Mixed979.kap 2) g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd (Mixed979.kap 2) g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*Mw*(1+Real.log g)^3*(X*Y)/Real.log X^P*(1+Real.log Y)^6 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad_gen P 8 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 3
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY w Mw hMw hwb hvar
  have hx : 0 < X := by linarith only [hX₀, hX]
  have hlog := Real.log_pos (show 1 < X by linarith only [hX₀, hX])
  have hy : 0 < Y := by linarith only [hY]
  let z := rd (Mixed979.kap 2) g r
  have hz := HighPrime.reduced_kap3_DB hg r
  let B := C*Mw*(X/Real.log X^P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^8) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 8))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^8) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity) w Mw hMw
      hwb hvar
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^3) z (HighPrime.cube_log_nonneg g) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)
def blk3 (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd (Mixed979.kap 2) g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (w (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n
theorem add_blk3 (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk3 H χ g r Dm w D S a c j = blk3 H χ g r Dm w D S a b j + blk3 H χ g r Dm w D S b c j := by
  unfold blk3
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]
theorem blocks3 (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk3 H χ g r Dm w D S a u) ∧ ‖∑' j, blk3 H χ g r Dm w D S a u j‖ ≤ E) :
    Summable (blk3 H χ g r Dm w D S b U) ∧
      ‖∑' j, blk3 H χ g r Dm w D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk3 H χ g r Dm w D S b x=0 := by
    funext j; simp [blk3,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk3 H χ g r Dm w D S b x) ∧ ‖∑' j, blk3 H χ g r Dm w D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk3 H χ g r Dm w D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))
theorem window_gen3 (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (blk3 H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, blk3 H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ (B+1) := by
  let P := A+B+11
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series_gen3 P hP H hH
  let κ : ℝ := max 1 (1 / c)
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκc : 1 ≤ κ * c := by
    have : 1 / c ≤ κ := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith only [this]
  let K₀ := 5832*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (6*κ^2)),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro w Mw hMw hwb hvar g r Dm q χ S b₀ U hg hgT hDm hDmT hq hqL hχ hb₀ hUS hUT hS0 hST
  let L := Real.log T
  have hT₀ : 0 < T := by linarith only [hT₁]
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 6*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith only [hL]
  have hX₀T : X₀ ≤ T^c := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^c := (le_max_right _ _).trans hx
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith only [hX₀, hb₀, hX₀T])
  by_cases hUb : U ≤ b₀
  · have hz : blk3 H χ g r Dm w L S b₀ U = 0 := by
      funext j; simp [blk3, Finset.Ioc_eq_empty_of_le hUb]
    rw [hz]
    refine ⟨summable_zero, ?_⟩
    simp only [Pi.zero_apply, tsum_zero, norm_zero]
    positivity
  have hUb' : b₀ < U := lt_of_not_ge hUb
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by exact_mod_cast (hb.trans hUb')
    linarith only [hUS, this]
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := D9.L3.natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith only [hL, this]
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 6*L := by
    have hT3 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ hT₁.le
    have h := D9.L3.natLog_le hT3 hDmT
    rw [Real.log_pow] at h
    push_cast at h; dsimp [L]; linarith only [h]
  let E := K₀*Mw*S/L^(B+2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk3 H χ g r Dm w L S a u) ∧ ‖∑' j, blk3 H χ g r Dm w L S a u j‖ ≤ E := by
    have hax : T^c ≤ (a:ℝ) := hb₀.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith only [hX₀, hX₀T, hax]
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by
      have : κ * (c * L) ≤ κ * Real.log a := mul_le_mul_of_nonneg_left hla (by linarith only [hκ])
      dsimp [L] at this ⊢; nlinarith only [this, hκc, hκ2]
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith only [hL, hl]
      exact pos_of_mul_pos_right this (by linarith only [hκ])
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 6*L*κ^2 ≤ L^2 := by nlinarith only [hκ2]
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 6*L ≤ Real.log a^2 := by
        have : 6*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith only [h1, h2]
        exact le_of_mul_le_mul_right this (by positivity)
      linarith only [hDmlog, h3]
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu w Mw hMw hwb hvar
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith only [hL, this]
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith only [hL, hz]
    have hden : L^(B+11) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+11) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ = C*Mw*(1+Real.log g)^3*(S/Real.log a^P)*(1+Real.log (S/a))^6 := by ring
      _ ≤ C*Mw*(2*L)^3*(κ^P*S/L^(B+11))*(3*L)^6 := by
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 3) (by positivity))
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 6)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+11 = (B+2)+9 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks3 H χ g r Dm w L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*Mw*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp
theorem bad_part3 {H : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₀ / (1 + x) ^ 8) {Kd : ℝ}
    (hkd : ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB 3 B a → ∀ X : ℝ, 1 ≤ X →
      ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * 3 + 2) ≤ Kd * B * X * (1 + Real.log X) ^ (2 * 3))
    {κ : ℕ → ℝ} {Bk : ℝ} (hBk : 0 ≤ Bk) (hκ : DB 3 Bk κ) {S : ℝ} (hS : 0 < S) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (Bset : Finset ℕ) (u : ℕ → ℝ) (hB1 : ∀ m ∈ Bset, 1 ≤ m)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) :
    Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) ∧
    ‖∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤
      ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 6)) := by
  have hC₀0 : 0 ≤ C₀ := by
    have := hC₀ 0 le_rfl
    have h1 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 8 := (abs_nonneg _).trans this
    simpa using h1
  have hone : ∀ m ∈ Bset, Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))) ∧
      ∑' j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))‖ ≤
        |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 6)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hB1 m hm
    set X := π * S / m with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith only [hm1])]; linarith [hBS m hm]
    have hX0 : 0 < X := by linarith
    have hs₂ := hκ.summable_decay (c := 1 / X) (by positivity)
    have hs : Summable (fun j : ℕ => |κ j| / (1 + j / X) ^ 8) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
      intro j
      have hbase : 1 ≤ 1 + (j : ℝ) / X := le_add_of_nonneg_right (by positivity)
      rw [show 1 + 1 / X * (j : ℝ) = 1 + j / X by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_right₀ hbase (by decide : 2 ≤ 8))
    have hmaj : ∀ j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) *
        (H (1 / S * j * m) : ℂ))‖ ≤ (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 8) := by
      intro j
      have hj0 : 0 ≤ 1 / S * j * m := by positivity
      have hH := hC₀ _ hj0
      have hcmp : 1 + (j : ℝ) / X ≤ 1 + 1 / S * j * m := by
        have : (j : ℝ) / X ≤ 1 / S * j * m := by
          rw [hX, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          have : (0 : ℝ) ≤ j * m := by positivity
          field_simp
          nlinarith only [hπ1]
        linarith only [this]
      have hH' : |H (1 / S * j * m)| ≤ C₀ / (1 + j / X) ^ 8 :=
        hH.trans (div_le_div_of_nonneg_left hC₀0 (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 8))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hχ1 := χ.norm_le_one (j : ZMod q)
      have hχ2 := χ.norm_le_one (m : ZMod q)
      calc |κ j| * ‖χ (j : ZMod q)‖ * (|u m| * ‖χ (m : ZMod q)‖ * |H (1 / S * j * m)|)
          ≤ |κ j| * 1 * (|u m| * 1 * (C₀ / (1 + j / X) ^ 8)) := by gcongr
        _ = (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 8) := by ring
    have hsn := (hs.mul_left (|u m| * C₀))
    have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmaj hsn
    refine ⟨hn.of_norm, (hn.tsum_le_tsum hmaj hsn).trans ?_⟩
    rw [tsum_mul_left]
    have hb := hkd Bk κ hBk hκ X hX1
    norm_num at hb
    calc |u m| * C₀ * ∑' j : ℕ, |κ j| / (1 + j / X) ^ 8 ≤ |u m| * C₀ * (Kd * Bk * X * (1 + Real.log X) ^ 6) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hsum : Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    have := summable_sum (s := Bset) fun m hm => (hone m hm).1
    convert this using 2 with j
    rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  have heq : ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ m ∈ Bset, ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    rw [← Summable.tsum_finsetSum fun m hm => (hone m hm).1]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact (norm_tsum_le_tsum_norm (hone m hm).1.norm).trans (hone m hm).2
end SCU
namespace LongDev
theorem bad_final3 {T L S Mb C₀ Kd Bk τ : ℝ} {B : ℕ} {d Z N : ℕ} (u : ℕ → ℝ) (Bset : Finset ℕ)
    (hT1 : 1 < T) (hLdef : L = Real.log T) (hL3 : 3 ≤ L) (hLC : Mb * |C₀| * Kd * (58320 * π) + 3 ≤ L)
    (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hMb : 0 ≤ Mb) (hBk0 : 0 ≤ Bk) (hBk : Bk ≤ (1 + L) ^ 3)
    (hS : 0 < S) (hS2 : S ≤ T ^ 2) (hNT : (N : ℝ) ≤ T) (hBF : Bset ⊆ Finset.Icc 1 N)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) (hu : ∀ m ∈ Bset, |u m| ≤ Mb)
    (hstruct : ∀ m ∈ Bset, u m ≠ 0 → SCU.B1 d Z m ∨ SCU.B2 Z m)
    (hZ1 : 1 ≤ Z) (hτ1 : 1 ≤ τ) (hτZ : τ ≤ (Z : ℝ)) (hτs : τ ≤ Real.sqrt Z)
    (hω : (d.primeFactors.card : ℝ) ≤ 2 * L) (hpow : τ⁻¹ * L ^ (B + 14) ≤ 1) :
    ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 6)) ≤
      S / L ^ (B + 2) := by
  classical
  have hT0 : 0 < T := by linarith only [hT1]
  have hL0 : 0 < L := by linarith only [hL3]
  set Q := Mb * C₀ * Kd * (1 + L) ^ 3 * π * (3 * L) ^ 6 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hstep : ∀ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 6)) ≤
      if SCU.B1 d Z m ∨ SCU.B2 Z m then Q * S * (1 / m) else 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp (hBF hm)).1
    have hX1 : 1 ≤ π * S / m := by rw [le_div_iff₀ (by linarith only [hm1])]; linarith only [hBS, hm, hBS m hm]
    have hlog0 : 0 ≤ Real.log (π * S / m) := Real.log_nonneg hX1
    have hlogX : 1 + Real.log (π * S / m) ≤ 3 * L := by
      have h1 : Real.log (π * S / m) ≤ Real.log (4 * T ^ 2) :=
        Real.log_le_log (by linarith only [hX1]) ((div_le_self (by positivity) hm1).trans
          (mul_le_mul Real.pi_le_four hS2 hS.le (by norm_num)))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h4 : Real.log 4 < 1.4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith only [this]
      rw [hLdef]; push_cast at h1; linarith only [hLdef, hL3, h1, h4]
    by_cases hu0 : u m = 0
    · rw [hu0, abs_zero, zero_mul]; split_ifs <;> positivity
    rw [if_pos (hstruct m hm hu0)]
    have hY : (1 + Real.log (π * S / m)) ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ (by linarith only [hlog0]) hlogX 6
    calc |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 6))
        ≤ Mb * (C₀ * (Kd * (1 + L) ^ 3 * (π * S / m) * (3 * L) ^ 6)) := by
          gcongr
          · exact hu m hm
      _ = Q * S * (1 / m) := by rw [hQ]; field_simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_filter]
  have hsub : Bset.filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) ⊆
      (Finset.Icc 1 N).filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) := Finset.filter_subset_filter _ hBF
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (SCU.bad_sum_le hZ1 N) (by positivity)).trans ?_
  have hlogN : 1 + Real.log N ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hL3]
    · have := Real.log_le_log (by exact_mod_cast h0) hNT; rw [hLdef]; linarith only [hLdef, hL3, this]
  have hτ0 : 0 < τ := by linarith only [hτ1]
  have hZ0 : (0 : ℝ) < Z := by linarith only [hτ1, hτZ]
  have hsq0 : 0 < Real.sqrt Z := by linarith only [hτ1, hτs]
  have hfrac : (d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z ≤ 3 * L * τ⁻¹ := by
    have h1 : (d.primeFactors.card : ℝ) / Z ≤ 2 * L * τ⁻¹ := by
      rw [div_le_iff₀ hZ0]
      calc (d.primeFactors.card : ℝ) ≤ 2 * L := hω
        _ ≤ 2 * L * τ⁻¹ * Z := by
            rw [mul_assoc]; refine le_mul_of_one_le_right (by positivity) ?_
            rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith only [hτZ]
    have h2 : 3 / Real.sqrt Z ≤ 3 * τ⁻¹ := by
      rw [div_le_iff₀ hsq0, mul_assoc]
      refine le_mul_of_one_le_right (by norm_num) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith only [hτs]
    nlinarith only [h1, h2, hL3, hτ0, inv_pos.mpr hτ0]
  have hQb : Q ≤ Mb * |C₀| * Kd * (5832 * π) * L ^ 9 := by
    have h1 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
      have hstep : 1+L ≤ 2*L := by linarith only [hL3]
      exact (pow_le_pow_left₀ (by positivity) hstep 3).trans_eq (by ring)
    rw [hQ]
    have hc : C₀ ≤ |C₀| := le_abs_self _
    calc Mb * C₀ * Kd * (1 + L) ^ 3 * π * (3 * L) ^ 6 ≤ Mb * |C₀| * Kd * (8 * L ^ 3) * π * (3 * L) ^ 6 := by
          gcongr
      _ = Mb * |C₀| * Kd * (5832 * π) * L ^ 9 := by ring
  set P := Mb * |C₀| * Kd * (5832 * π) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPL : 6 * P ≤ L := by rw [hP]; nlinarith only [hL3, hLC, Real.pi_pos]
  calc Q * S * ((1 + Real.log N) * ((d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z))
      ≤ P * L ^ 9 * S * (2 * L * (3 * L * τ⁻¹)) := by
        gcongr
    _ = 6 * P * S * (τ⁻¹ * L ^ 11) := by ring
    _ ≤ 6 * P * S * (L ^ (B + 3))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hk : τ⁻¹ * L ^ 11 * L ^ (B + 3) ≤ 1 := by
          have : τ⁻¹ * L ^ 11 * L ^ (B + 3) = τ⁻¹ * L ^ (B + 14) := by ring
          rw [this]; exact hpow
        have hLp : 0 < L ^ (B + 3) := by positivity
        calc τ⁻¹ * L ^ 11 = (τ⁻¹ * L ^ 11 * L ^ (B + 3)) * (L ^ (B + 3))⁻¹ := by field_simp
          _ ≤ 1 * (L ^ (B + 3))⁻¹ := mul_le_mul_of_nonneg_right hk (by positivity)
          _ = (L ^ (B + 3))⁻¹ := one_mul _
    _ ≤ S / L ^ (B + 2) := by
        rw [show B + 3 = B + 2 + 1 by ring, pow_succ, mul_inv, div_eq_mul_inv]
        have : 6 * P * S * ((L ^ (B + 2))⁻¹ * L⁻¹) = S * (L ^ (B + 2))⁻¹ * (6 * P * L⁻¹) := by ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [mul_inv_le_iff₀ hL0]; linarith only [hL3, hLC]
set_option maxHeartbeats 4000000 in
theorem scu_gen3 {θ' θ₁ h : ℝ} (hθ0 : 0 < θ') (hθ'₁ : θ' < θ₁) (hθ₁ : θ₁ < 1 / 2) (hh : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      SCU θ' H T A (dconv (fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0) (Mixed979.kap 2))
        (C / Real.log T ^ B) := by
  classical
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hRR : R ≤ R' := le_max_left _ _
  have hR'0 : (0 : ℝ) < R' := by exact_mod_cast hR'1
  set c := (θ₁ - θ') / (2 * R') with hcdef
  have hc : 0 < c := div_pos (by linarith only [hθ'₁]) (by positivity)
  obtain ⟨K, hK, hwin⟩ := SCU.window_gen3 A (B + 1) hH hc
  obtain ⟨C₀, hC₀⟩ := hH.decay 8
  obtain ⟨Kd, hKd, hkd⟩ := DB.tsum_decay_le 3
  set Mb := |M| + 1 with hMb
  have hMb0 : 0 < Mb := by positivity
  set Cb := Mb * |C₀| * Kd * (58320 * π) + 3 with hCb
  obtain ⟨T₁, hT₁3, hpow⟩ := eventually_rpow_neg_mul_log_pow_le (half_pos hc) (B + 14)
  refine ⟨2 * (2 * K * Mb + 1), by positivity, ?_⟩
  have h1h : 0 < 1 - h := by linarith only [hh]
  filter_upwards [hwin, ha, eventually_ge_atTop T₁, eventually_ge_atTop (Real.exp Cb),
    (tendsto_rpow_atTop h1h).eventually_ge_atTop (2 * π), (tendsto_rpow_atTop hc).eventually_ge_atTop 2]
    with T hW hcT hTT₁ hTe hTh hTc
  intro g r q ψ hg hr hq hqA hcap hψ
  have hT3 : 3 ≤ T := hT₁3.trans hTT₁
  have hT0 : 0 < T := by linarith only [hθ0, hθ'₁, hθ₁, hT₁3, hTT₁]
  have hT1 : 1 < T := by linarith only [hθ0, hθ'₁, hθ₁, hT₁3, hTT₁]
  set L := Real.log T with hLdef
  have hLC : Cb ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hT0]; exact hTe
  have hL3 : 3 ≤ L := by
    have : 0 ≤ Mb * |C₀| * Kd * (58320 * π) := by positivity
    linarith only [hLC, this]
  have hL0 : 0 < L := by linarith only [hθ0, hθ'₁, hθ₁, hL3]
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  rw [Real.rpow_natCast] at hqA
  have hθ'1 : θ' ≤ 1 := by linarith only [hθ0, hθ'₁, hθ₁]
  have hθT : T ^ θ' ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1.le hθ'1).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ' := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h' : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h' : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr2 : (2:ℝ) ≤ (q:ℝ)*r := by
    have : 2 ≤ q * r := (show 2 ≤ q from hq).trans (Nat.le_mul_of_pos_right q hr)
    exact_mod_cast this
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hπ : 0 < 2 * π := by positivity
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith only [hθ0, hθ'₁, hθ₁, Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith only [hqr, hT0, mul_le_mul_of_nonneg_right hqr hT0.le])
  have hTS : T / π ≤ S := by
    rw [hSdef, div_le_div_iff₀ (by positivity) hπ]
    nlinarith only [hqr2, hT0, mul_nonneg (mul_nonneg (sub_nonneg.mpr hqr2) hT0.le) Real.pi_pos.le]
  have hTh' : T ^ h * (2 * π) ≤ T := by
    have he : T ^ h * T ^ (1 - h) = T := by rw [← Real.rpow_add hT0]; norm_num
    calc T ^ h * (2 * π) ≤ T ^ h * T ^ (1 - h) := mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = T := he
  have hThS : T ^ h ≤ S := by
    have : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact this.trans ((div_le_div_of_nonneg_left hT0.le (by positivity)
      (by linarith only [hπ, Real.pi_pos])).trans hTS)
  have hThT : T ^ h ≤ T := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact h2.trans (div_le_self hT0.le (by linarith only [hθ0, hθ'₁, hθ₁, Real.pi_gt_three]))
  set N := ⌊T⌋₊ with hNdef
  have hN : T ^ h ≤ (N : ℝ) := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    have h3 : T / (2 * π) ≤ T - 1 := by
      rw [div_le_iff₀ hπ]; nlinarith only [hθ0, hθ'₁, hθ₁, hT₁3, hTT₁, hπ, Real.pi_gt_three]
    exact h2.trans (h3.trans (Nat.sub_one_lt_floor T).le)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT0.le
  set Z := ⌈T ^ c⌉₊ with hZdef
  have hZc : T ^ c ≤ (Z : ℝ) := Nat.le_ceil _
  have hZ1 : 1 ≤ Z := by
    have : (1 : ℝ) ≤ Z := by linarith only [hθ0, hθ'₁, hθ₁, hTc, hZc]
    exact_mod_cast this
  have hZ2 : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R') := by
    have hc2 : (θ₁ - θ') / R' = c + c := by rw [hcdef]; field_simp; ring
    rw [hc2, Real.rpow_add hT0]
    have h1 : (Z : ℝ) ≤ T ^ c + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hT0.le c)).le
    have h2 : T ^ c + 1 ≤ T ^ c * T ^ c := by nlinarith only [hθ0, hθ'₁, hθ₁, hTc]
    linarith only [h1, h2]
  have hsqZ : T ^ (c / 2) ≤ Real.sqrt Z := by
    rw [show T ^ (c / 2) = Real.sqrt (T ^ c) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hZc
  have hTc2 : 1 ≤ T ^ (c / 2) := Real.one_le_rpow hT1.le (by linarith only [hc])
  set v : ℕ → ℝ := fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0 with hvdef
  have hM0 : 0 ≤ M := by
    have h1 := hcT.bdd 1
    rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hab : ∀ n, |a T n| ≤ |M| := by
    intro n
    by_cases han : a T n = 0
    · rw [han, abs_zero]; exact abs_nonneg _
    obtain ⟨hn1, hnT, -⟩ := hcT.supp n han
    have hp : ∀ p ∈ n.primeFactors, 0 ≤ un T p ∧ un T p ≤ 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL0.le, ?_⟩
      rw [un, div_le_one hL0]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) ((Nat.cast_le.mpr hpn).trans (hnT.trans hThT))
    have h0 : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p h => (hp p h).1
    have h1 : ∏ p ∈ n.primeFactors, un T p ≤ 1 :=
      Finset.prod_le_one₀ (fun p h => (hp p h).1) fun p h => (hp p h).2
    calc |a T n| ≤ M * ∏ p ∈ n.primeFactors, un T p := hcT.bdd n
      _ ≤ |M| * 1 := mul_le_mul (le_abs_self M) h1 h0 (abs_nonneg _)
      _ = |M| := mul_one _
  have hv0 : v 0 = 0 := by
    simp only [hvdef]; rw [if_neg (by push_cast; exact not_lt.mpr (Real.rpow_nonneg hT0.le _))]
  have hvb : ∀ n, |v n| ≤ Mb := by
    intro n; simp only [hvdef]; split_ifs
    · exact (hab n).trans (by linarith only [hθ0, hθ'₁, hθ₁])
    · simp; linarith only [hMb0]
  let Wt : ℕ → ℝ → ℝ := fun m => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0
  have hWt : ∀ m, 1 ≤ m → (∀ t, 0 ≤ t → |Wt m t| ≤ M) ∧
      eVariationOn (Wt m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * Wt m (un T p) := by
    intro m hm
    have hs := Classical.choose_spec (hcT.bv m hm)
    simp only [Wt, dif_pos hm]
    exact hs
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv v (Mixed979.kap 2) hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (Bd : ℝ),
      DB s Bd (dconv (rd v d (r*(g/d))) (rd (Mixed979.kap 2) (g/d) r)) := by
    intro d hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    exact BHB.Arith.SC9.exists_DB_dconv ⟨2, Mb, D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d _⟩
      ⟨3, _, HighPrime.reduced_kap3_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E := (2 * K * Mb + 1) * S / L ^ (B + 2) with hE
  have hper : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd v d (r*(g/d))) (rd (Mixed979.kap 2) (g/d) r)) (1/S) ψ‖ ≤ E := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    have hdT : (d:ℝ) ≤ T ^ θ' := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
    have hdT' : (d:ℝ) ≤ T := hdT.trans hθT
    set Dm := r * (g / d) with hDm
    have hDm1 : 1 ≤ Dm := Nat.mul_pos hr hgd
    have hDmT : (Dm:ℝ) ≤ T := by
      have : Dm ≤ r * g := Nat.mul_le_mul_left r (Nat.div_le_self g d)
      exact (show (Dm:ℝ) ≤ ((r*g:ℕ):ℝ) by exact_mod_cast this).trans hrgT
    have hgdT : ((g / d : ℕ) : ℝ) ≤ T :=
      (show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT
    have hu := D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d Dm
    have hκ := HighPrime.reduced_kap3_DB hgd r
    set F := Finset.Icc 1 N with hFdef
    have hF : ∀ m ∉ F, rd v d Dm m = 0 := by
      intro m hm
      unfold rd
      split_ifs with hcop
      · simp only [hvdef]
        split_ifs with hlow
        · by_contra hne
          obtain ⟨hn1, hnT, -⟩ := hcT.supp _ hne
          apply hm
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0, mul_zero] at hn1; omega
            · exact h0
          · have : ((m:ℕ):ℝ) ≤ ((d*m:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hd1
            exact Nat.le_floor (this.trans (hnT.trans hThT))
        · rfl
      · rfl
    rw [D9.L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ F hF]
    have hψmul : ∀ x y : ℕ, ψ ((x * y : ℕ) : ZMod q) = ψ (x : ZMod q) * ψ (y : ZMod q) := by
      intro x y; rw [Nat.cast_mul, map_mul]
    set Bset := F.filter (fun m => SCU.Qset d Z m = ∅) with hBset
    have hsplit : ∀ j : ℕ, (rd (Mixed979.kap 2) (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ F, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j +
        (rd (Mixed979.kap 2) (g / d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := by
      intro j
      have hs := SCU.split_sum (θ₁ := θ₁) hcT hT1 d Dm Z N hd1 hN Wt (fun m hm => (hWt m hm).2.2)
        (fun m => ψ (m : ZMod q)) hψmul (fun m => (H (1 / S * j * m) : ℂ))
      beta_reduce at hs
      have hs' : ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ m₀ ∈ F, (if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
            ∑ p ∈ SCU.prange T θ₁ h d Dm Z m₀, ((un T p * Wt (d * m₀) (un T p) : ℝ) : ℂ) *
              ψ (p : ZMod q) * (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) +
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := hs
      rw [hs', mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
      rw [SCU.prange_sum_eq hT1 hS ψ H (Wt (d * m₀)) d Dm Z m₀ j (Finset.mem_Icc.mp hm₀).1]
      unfold SCU.blk3
      ring
    have hwm₀ : ∀ m₀ ∈ F, Summable (SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧
        ‖∑' j, SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1) := by
      intro m₀ hm₀
      obtain ⟨hm₀1, hm₀N⟩ := Finset.mem_Icc.mp hm₀
      have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast hm₀1
      have hm₀1' : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀1
      have hm₀T : (m₀:ℝ) ≤ T := (show (m₀:ℝ) ≤ N by exact_mod_cast hm₀N).trans hNT
      have hdm1 : 1 ≤ d * m₀ := Nat.mul_pos hd1 hm₀1
      obtain ⟨hWb, hWv, -⟩ := hWt (d * m₀) hdm1
      have hdm0 : (0:ℝ) < ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast hdm1
      have hmask1 : 1 ≤ d * m₀ * Dm := Nat.mul_pos hdm1 hDm1
      have hmaskT : ((d * m₀ * Dm : ℕ) : ℝ) ≤ T ^ 3 := by
        push_cast
        have := mul_le_mul (mul_le_mul hdT' hm₀T (by positivity) hT0.le) hDmT (by positivity) (by positivity)
        nlinarith only [this]
      have hlo : T ^ c ≤ ((SCU.lo T θ₁ d Z m₀ : ℕ) : ℝ) :=
        hZc.trans (by exact_mod_cast le_max_left _ _)
      have hhi0 : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T ^ h / ((d * m₀ : ℕ) : ℝ) :=
        Nat.floor_le (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)
      have hhiS : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ S / m₀ := by
        refine hhi0.trans ?_
        rw [div_le_div_iff₀ hdm0 hm₀0]
        have : (m₀:ℝ) ≤ ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m₀ hd1
        nlinarith only [hThS, hS, this, Real.rpow_nonneg hT0.le h]
      have hhiT : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T := by
        refine hhi0.trans ((div_le_self (Real.rpow_nonneg hT0.le _) ?_).trans hThT)
        exact_mod_cast hdm1
      have hSm : S / m₀ ≤ T ^ 2 := (div_le_self hS.le hm₀1').trans hS₂
      exact hW (Wt (d * m₀)) M hM0 hWb hWv (g / d) r (d * m₀ * Dm) q ψ (S / m₀)
        (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) hgd hgdT hmask1 hmaskT (by omega) hqA hχ hlo
        hhiS hhiT (by positivity) hSm
    have hbad := SCU.bad_part3 hC₀ hkd (HighPrime.cube_log_nonneg (g/d)) hκ hS ψ Bset (rd v d Dm)
      (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => by
        have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
        have h2 : T ≤ π * S := by
          have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith only [this]
        linarith only [h1, h2])
    have hsumA : ∀ m₀ ∈ F, Summable (fun j => ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
        (1 / L : ℂ)) * SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j) :=
      fun m₀ hm₀ => (hwm₀ m₀ hm₀).1.mul_left _
    rw [tsum_congr hsplit, Summable.tsum_add (summable_sum hsumA) hbad.1,
      Summable.tsum_finsetSum hsumA]
    refine (norm_add_le _ _).trans ?_
    have hgood : ‖∑ m₀ ∈ F, ∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
        SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ 2 * K * Mb * S / L ^ (B + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m₀ ∈ F, ‖∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk3 H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * S / L ^ (B + 3) * (1 / m₀) := by
        intro m₀ hm₀
        have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast (Finset.mem_Icc.mp hm₀).1
        rw [tsum_mul_left, norm_mul]
        have hc' : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)‖ ≤ 1 / L := by
          rw [norm_mul]
          have h1 : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0)‖ ≤ 1 := by
            split_ifs
            · exact ψ.norm_le_one _
            · simp
          have h2 : ‖(1 / L : ℂ)‖ = 1 / L := by
            rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
          rw [h2]
          calc _ ≤ 1 * (1 / L) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 1 / L := one_mul _
        calc _ ≤ (1 / L) * (K * M * (S / m₀) / L ^ (B + 1 + 1)) :=
              mul_le_mul hc' (hwm₀ m₀ hm₀).2 (norm_nonneg _) (by positivity)
          _ = K * M * S / L ^ (B + 3) * (1 / m₀) := by
              rw [show B + 3 = (B + 1 + 1) + 1 by ring, pow_succ]; field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hH : ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ 2 * L := by
        refine (BHB.Arith.sum_Icc_one_div_le_one_add_log N).trans ?_
        have : Real.log N ≤ L := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hθ0, hθ'₁, hθ₁, hL3]
          · exact Real.log_le_log (by exact_mod_cast h0) hNT
        linarith only [hθ0, hθ'₁, hθ₁, hL3, this]
      have hMM : M ≤ Mb := by rw [hMb]; linarith only [hθ0, hθ'₁, hθ₁, le_abs_self M]
      calc K * M * S / L ^ (B + 3) * ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ K * M * S / L ^ (B + 3) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * K * M * S / L ^ (B + 2) := by rw [show B + 3 = B + 2 + 1 by ring, pow_succ]; field_simp
        _ ≤ 2 * K * Mb * S / L ^ (B + 2) := by gcongr
    have hbadb : ‖∑' j : ℕ, (rd (Mixed979.kap 2) (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤ S / L ^ (B + 2) := by
      refine hbad.2.trans ?_
      have hC₀0 : 0 ≤ C₀ := by
        have h1 := hC₀ 0 le_rfl
        have h2 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 8 := (abs_nonneg _).trans h1
        simpa using h2
      have hBk : (1 + Real.log (g / d : ℕ)) ^ 3 ≤ (1 + L) ^ 3 := by
        have h0 := Real.log_natCast_nonneg (g / d)
        have h1 : Real.log (g / d : ℕ) ≤ L := Real.log_le_log (by exact_mod_cast hgd) hgdT
        exact pow_le_pow_left₀ (by linarith only [hθ0, hθ'₁, hθ₁, h0]) (by linarith only [h1]) 3
      have hω : (d.primeFactors.card : ℝ) ≤ 2 * L :=
        (show (d.primeFactors.card : ℝ) ≤ Nat.log 2 d by
          exact_mod_cast D9.L3.card_primeFactors_le_log d).trans (D9.L3.natLog_le hT1.le hdT')
      have hpowT : (T ^ (c / 2))⁻¹ * L ^ (B + 14) ≤ 1 := by
        have := hpow T hTT₁
        rwa [Real.rpow_neg hT0.le] at this
      have hτZ : T ^ (c / 2) ≤ (Z : ℝ) := by
        refine le_trans ?_ hZc
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith only [hc])
      exact bad_final3 (rd v d Dm) Bset hT1 hLdef hL3 hLC hC₀0 hKd hMb0.le (HighPrime.cube_log_nonneg (g/d)) hBk hS hS₂ hNT
        (Finset.filter_subset _ _)
        (fun m hm => by
          have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
          have h2 : T ≤ π * S := by
            have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith only [this]
          linarith only [h1, h2])
        (fun m _ => by
          unfold rd; split_ifs
          · exact hvb _
          · simp; linarith only [hMb0])
        (fun m hm hum => SCU.bad_structure hcT hT1 hRR hR'1 hd1 hdT hZ2 hθ'₁.le
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 hum (Finset.mem_filter.mp hm).2)
        hZ1 hTc2 hτZ hsqZ hω hpowT
    calc _ ≤ 2 * K * Mb * S / L ^ (B + 2) + S / L ^ (B + 2) := add_le_add hgood hbadb
      _ = E := by rw [hE]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
    rw [← dtau_two]
    have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
    have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
    unfold wt
    calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
      _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one (by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hLB : L ^ B ≤ L ^ (B + 2) := pow_le_pow_right₀ (by linarith only [hθ0, hθ'₁, hθ₁, hL3]) (by omega)
  calc (g.divisors.card : ℝ) * E ≤ wt g r * E := mul_le_mul_of_nonneg_right hcard hE0
    _ ≤ wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by unfold wt; positivity)
        rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hS₁ hLB (by positivity) (by positivity)
        nlinarith only [this, hK, mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * K * Mb + 1 by positivity)]
    _ ≤ 2 * (2 * K * Mb + 1) / L ^ B * wt g r * ((q:ℝ) * r * T) := by
        have hw : 0 ≤ wt g r := by unfold wt; positivity
        have : (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B ≤ 2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith only [hK, hq, hr, hT3, show (0:ℝ) ≤ (2 * K * Mb + 1) * ((q:ℝ)*r*T) by positivity]
        calc wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B)
            ≤ wt g r * (2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := mul_le_mul_of_nonneg_left this hw
          _ = _ := by ring
end LongDev
end Distinct67.WPD
end





noncomputable section
open Distinct67 Distinct67.WPD BHB BHB.Red BHB.Arith Filter Complex
open scoped BigOperators ArithmeticFunction Real ENNReal
namespace Mixed979
set_option maxHeartbeats 600000

theorem clip_mul_var (c : ℝ) (hc : 0 ≤ c) (w : ℝ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ u, 0 ≤ u → |w u| ≤ M)
    (hv : eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal M) :
    eVariationOn (fun u => min (u+c) 1 * w u) (Set.Ici 0) ≤ ENNReal.ofReal (2*M) := by
  let g := fun u : ℝ => min (u+c) 1
  have hLip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |g x - g y| ≤ 1 * |x-y| := by
    intro x y _ _
    unfold g
    rw [one_mul]
    rcases le_total (x+c) 1 with hx | hx <;> rcases le_total (y+c) 1 with hy | hy
    · rw [min_eq_left hx,min_eq_left hy,add_sub_add_right_eq_sub]
    · rw [min_eq_left hx,min_eq_right hy,abs_of_nonpos (by linarith)]
      linarith only [hx,hy,neg_le_abs (x-y)]
    · rw [min_eq_right hx,min_eq_left hy,abs_of_nonneg (by linarith)]
      linarith only [hx,hy,le_abs_self (x-y)]
    · rw [min_eq_right hx,min_eq_right hy,sub_self,abs_zero]; exact abs_nonneg _
  have h1 (x : ℝ) (hx : 1 ≤ x) : g x = g 1 := by
    unfold g
    rw [min_eq_right (by linarith : 1 ≤ x+c),min_eq_right (by linarith : 1 ≤ 1+c)]
  have hvg : eVariationOn g (Set.Ici 0) ≤ 1 := by
    simpa using XuAux.eVariationOn_Ici_le zero_le_one zero_le_one hLip h1

  have hg : ∀ x ∈ Set.Ici (0:ℝ), ‖g x‖ₑ ≤ 1 := by
    intro x hx
    have h : 0 ≤ g x := le_min (add_nonneg hx hc) zero_le_one
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg h]
    exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
  have hw' : ∀ x ∈ Set.Ici (0:ℝ), ‖w x‖ₑ ≤ ENNReal.ofReal M := by
    intro x hx
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hw x hx)
  apply (eVariationOn_fun_mul_le hg hw').trans
  rw [one_mul, two_mul, ENNReal.ofReal_add hM hM]
  exact add_le_add hv ((mul_le_mul_of_nonneg_left hvg bot_le).trans_eq (mul_one _))

theorem normalized_label {h M T : ℝ} {R : ℕ} {a : ℕ → ℝ}
    (hh : h < 1) (hM : 0 ≤ M) (hT : 1 < T) (ha : CondN h R M T a) :
    CondN h R (2*M) T (fun n => un T n * a n) := by
  have hu₀ (n : ℕ) : 0 ≤ un T n :=
    div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos hT).le
  have hu₁ (n : ℕ) (hn : a n ≠ 0) : un T n ≤ 1 := by
    obtain ⟨hn1,hn2,_⟩ := ha.supp n hn
    have hnT := hn2.trans
      ((Real.rpow_le_rpow_of_exponent_le hT.le hh.le).trans_eq (Real.rpow_one T))
    exact (div_le_one (Real.log_pos hT)).mpr (Real.log_le_log (by exact_mod_cast hn1) hnT)

  refine ⟨fun n hn => ha.supp n (fun he => hn (by rw [he,mul_zero])),?_,?_⟩
  · intro n
    have h : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p _ => hu₀ p
    by_cases hn : a n=0
    · rw [hn,mul_zero,abs_zero]
      positivity
    rw [abs_mul,abs_of_nonneg (hu₀ n)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hu₁ n hn)).trans (ha.bdd n)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hM]) h)
  · intro m hm
    obtain ⟨w,hw,hv,he⟩ := ha.bv m hm
    refine ⟨fun x => min (x+un T m) 1 * w x,fun x hx => ?_,
      clip_mul_var _ (hu₀ m) w hM hw hv,fun p hp hpm => ?_⟩
    · rw [abs_mul,abs_of_nonneg (le_min (add_nonneg hx (hu₀ m)) zero_le_one)]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)).trans (hw x hx)).trans
        (by linarith only [hM])
    · have hmul : un T (p*m) = un T p + un T m := by
        unfold un
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
          (by exact_mod_cast Nat.ne_of_gt (show 0 < m from hm)), add_div]
      change un T (p*m) * a (p*m) = un T p * (min (un T p + un T m) 1 * w (un T p))
      rw [← hmul,mul_left_comm (un T p),← he p hp hpm]
      by_cases hpm' : a (p*m)=0
      · rw [hpm',mul_zero,mul_zero]
      · rw [min_eq_left (hu₁ _ hpm')]



theorem abs_label_le {h M T : ℝ} {R : ℕ} {a : ℕ → ℝ}
    (hh : h < 1) (hM : 0 ≤ M) (hT : 1 < T) (ha : CondN h R M T a)
    (n : ℕ) : |a n| ≤ M := by
  by_cases hn : a n = 0
  · rwa [hn, abs_zero]
  obtain ⟨hn1,hn2,_⟩ := ha.supp n hn
  have hnT := hn2.trans
    ((Real.rpow_le_rpow_of_exponent_le hT.le hh.le).trans_eq (Real.rpow_one T))
  exact (ha.bdd n).trans (mul_le_of_le_one_right hM
    (Distinct67.WPD.Asm.prod_un_le hT hn1 hnT).2)

theorem db_kap3 : DB 3 1 (kap 2) := by
  have hr : rd (kap 2) 1 1 = kap 2 := by funext m; simp [rd]
  simpa [hr] using HighPrime.reduced_kap3_DB (g:=1) (by decide) 1

theorem db_bounded {M : ℝ} {a : ℕ → ℝ} (hM : 0 ≤ M) (ha : a 0 = 0)
    (hb : ∀ n, |a n| ≤ M) : DB 2 M a := by
  have hr : rd a 1 1 = a := by funext m; simp [rd]
  simpa [hr] using D9.LargeCondAux.DB_rd_of_bdd hM ha hb 1 1

def high (θ₁ : ℝ) (a : ℝ → ℕ → ℝ) (T : ℝ) : ℕ → ℝ :=
  fun n => if T^θ₁ < (n:ℝ) then a T n else 0


/-- Both longitudinal coefficients satisfy the same O(T) deviation estimate.
    The conductor assembly follows the proof of Distinct67.WPD.NData.dev_long
    by Kristian Muri Knausgård, STVA217, with no mollifier in the input. -/
theorem dev_high (w : Weight) {θ h : ℝ} (hθ0 : 0 < θ) (hθ12 : θ < 1/2) (hh1 : h < 1)
    {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T))
    {G : ℕ → ℝ} (hG : G=BHB.MT.kap2 ∨ G=kap 2)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      DevSum w.h (thetaP θ h) T (dconv (high (cutθ θ h) a T) G) s ≤ C*T := by
  set θ' := thetaP θ h
  set θ₁ := cutθ θ h
  have hθθ' : θ ≤ θ' := le_thetaP θ h
  have hθ'0 : 0 < θ' := hθ0.trans_le hθθ'
  have hθ'1 : θ' < 1 / 2 := thetaP_lt hθ12 hh1
  have hh' : h - 1 / 2 ≤ θ' := le_max_right _ _
  have hθ₁ : θ₁ = (1 + 2 * θ') / 4 := rfl
  have hcut : θ' + 5 * eps θ' ≤ θ₁ := by rw [hθ₁]; unfold eps; linarith only [hθ'1]
  have hhA : h ≤ 1 - 3 * eps θ' := by unfold eps; linarith only [hh1, hh']
  have hθ'θ₁ : θ' < θ₁ := by rw [hθ₁]; linarith only [hθ'1]
  have hθ₁12 : θ₁ < 1 / 2 := by rw [hθ₁]; linarith only [hθ'1]
  have hH := adm_hside w hs
  obtain ⟨M0, T₀, j, hM0, hdev⟩ := DevSum_le_of_SCU_LCU w hθ'0 hθ'1 hs
  have hlarge : ∃ (V : ℝ) (c : ℕ), 0 < V ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℕ → ℝ) (N : ℝ), 0 ≤ N → v 0=0 → (∀ n, |v n| ≤ N) →
      SuppGt (T^θ₁) v → SuppLe (T^h) v →
      LCU θ' (hside w.h s) T (dconv v G) (V*N*Real.log T^c) := by
    rcases hG with rfl | rfl
    · exact LongDev.lcu_gen hθ'0 hθ'1 hH hcut hhA
    · exact LongDev.lcu_gen3 hθ'0 hθ'1 hH hcut hhA
  obtain ⟨V,c,hV,hlarge⟩ := hlarge
  let n := j+c+1
  let A := 2*n
  let B := 2*A+j
  have hsmall : ∃ U : ℝ, 0 < U ∧ ∀ᶠ T : ℝ in atTop,
      SCU θ' (hside w.h s) T A (dconv (high θ₁ a T) G) (U/Real.log T^B) := by
    rcases hG with rfl | rfl
    · exact LongDev.scu_gen hθ'0 hθ'θ₁ hθ₁12 hh1 hH R M a ha A B
    · exact LongDev.scu_gen3 hθ'0 hθ'θ₁ hθ₁12 hh1 hH R M a ha A B
  obtain ⟨U,hU,hsmall⟩ := hsmall

  have hε : 0 < eps θ' := by unfold eps; linarith only [hθ'1]
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M0 * (U + 2 * (V * M)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₀,
    eventually_ge_atTop T₁, hlarge, hsmall, ha] with T he ht hT₁ hl hsT haT
  let L := Real.log T
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hL₀ : 0 < L := by linarith only [hL]
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp hL₀
  let v := high θ₁ a T
  have hTθ : 0 < T ^ θ₁ := by positivity
  have hv0 : v 0 = 0 := by unfold v high; simp [hTθ.not_gt]
  have hvb (m : ℕ) : |v m| ≤ M := by
    unfold v high
    split_ifs
    · exact abs_label_le hh1 hM hT1 haT m
    · rwa [abs_zero]
  have hlow : SuppGt (T^θ₁) v := by
    intro m hm
    exact ite_eq_right (not_lt.mpr hm)
  have hup : SuppLe (T^h) v := by
    intro m hm
    have hzero : a T m=0 := by
      by_contra hne
      exact hm.not_ge (haT.supp m hne).2.1
    simp [v,high,hzero]
  have hlT := hl v M hM hv0 hvb hlow hup
  have hdbG : ∃ i : ℕ, DB i 1 G := by
    rcases hG with rfl | rfl
    · exact ⟨2,D9.LongDevAux.DB_kap2⟩
    · exact ⟨3,db_kap3⟩
  obtain ⟨i,hi⟩ := hdbG
  have hdb := (db_bounded hM hv0 hvb).dconv hi hM (by norm_num)

  have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have he' := hdev T ht _ _ _ A (U / L ^ B) (V * M * L ^ c) hdb hA (by positivity)
    (by positivity) hsT hlT
  apply he'.trans
  have hxp : L ^ (2 * (A : ℝ)) = L ^ (2 * A) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L ^ (-((A : ℝ) / 2)) = (L ^ n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le, show (A : ℝ) / 2 = n by dsimp [A]; push_cast; ring, Real.rpow_natCast]
  have he₁ : L ^ j * (U / L ^ B * L ^ (2 * A)) = U := by
    dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L ^ j * (V * M * L ^ c * (L ^ n)⁻¹) = V * M / L := by
    dsimp only [n]; rw [pow_succ, pow_add]; field_simp
  have he₃ : L ^ j * (V * M * L ^ c * (T ^ (-eps θ') * L)) = V * M * (T ^ (-eps θ') * L ^ n) := by
    dsimp only [n]; rw [pow_succ, pow_add]; ring
  change M0 * T * L ^ j * (U / L ^ B * L ^ (2 * (A : ℝ)) +
    V * M * L ^ c * (L ^ (-((A : ℝ) / 2)) + T ^ (-eps θ') * L)) ≤ _
  rw [hxp, hxn]
  have hVM : 0 ≤ V * M := by positivity
  calc
    _ = M0 * T * (L ^ j * (U / L ^ B * L ^ (2 * A)) + L ^ j * (V * M * L ^ c * (L ^ n)⁻¹) +
          L ^ j * (V * M * L ^ c * (T ^ (-eps θ') * L))) := by ring
    _ = M0 * T * (U + V * M / L + V * M * (T ^ (-eps θ') * L ^ n)) := by rw [he₁, he₂, he₃]
    _ ≤ M0 * T * (U + V * M + V * M) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hVM hL))
        (mul_le_of_le_one_right hVM (hpow T hT₁))) (by positivity)
    _ = _ := by ring

end Mixed979
end
