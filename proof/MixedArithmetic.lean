/-
SPDX-License-Identifier: Apache-2.0
The prime-power recurrences generalize the first-log lemmas of
Kristian Muri Knausgård, STVA217, section Src_BHB_MainT1_Rearrange.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
This file treats both first and second derivatives and arbitrary log powers.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Mixed979
open scoped BigOperators ArithmeticFunction

/-- The unnormalized prime-power divisor sum L^(k+1) A_k. -/
def kap (k m : ℕ) : ℝ := ∑ q ∈ m.divisors, Λ q * Real.log q ^ k

theorem kap_zero (m : ℕ) : kap 0 m = Real.log m := by
  simp [kap, ArithmeticFunction.vonMangoldt_sum]

theorem kap_nonneg (k m : ℕ) : 0 ≤ kap k m :=
  Finset.sum_nonneg fun q _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (pow_nonneg (Real.log_natCast_nonneg q) k)

theorem kap_le (k m : ℕ) : kap k m ≤ Real.log m ^ (k+1) := by
  calc
    _ ≤ ∑ q ∈ m.divisors, Λ q * Real.log m ^ k := by
      refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_
        ArithmeticFunction.vonMangoldt_nonneg
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg q)
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors hq)
          (by exact_mod_cast Nat.divisor_le hq)) k
    _ = _ := by rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum, pow_succ, mul_comm]

theorem kap_coprime (k : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    kap k (a*b) = kap k a + kap k b := by
  have red (n : ℕ) : kap k n =
      ∑ d ∈ n.divisors.filter IsPrimePow, Λ d * Real.log d ^ k := by
    rw [kap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd, zero_mul]
  rw [red, red, red, Nat.mul_divisors_filter_prime_pow h, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow h)]

theorem kap_prime_step (k : ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    kap k (p^(n+1)) = kap k (p^n) + ((n:ℝ)+1)^k * Real.log p ^ (k+1) := by
  unfold kap
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ _ (n+1)]
  congr 1
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero n),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow, mul_pow, pow_succ]
  push_cast
  ring

theorem kap_prime_mul (k : ℕ) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    kap k (p*m) = kap k m + ((padicValNat p m:ℝ)+1)^k * Real.log p ^ (k+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  generalize hn : padicValNat p m = n
  obtain ⟨u, hu⟩ : p^n ∣ m := hn ▸ pow_padicValNat_dvd
  have hcop : Nat.Coprime p u := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hx : p^(n+1) ∣ m := by
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    have := (padicValNat_dvd_iff_le hm).mp hx
    omega
  have hpum : p*m = p^(n+1)*u := by rw [hu, pow_succ]; ring
  rw [hpum, hu, kap_coprime k (hcop.pow_left (n+1)), kap_coprime k (hcop.pow_left n),
    kap_prime_step k hp]
  ring

theorem kap_prod_mul (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {m : ℕ} (hm : m ≠ 0) :
    kap k ((∏ p ∈ S, p)*m) =
      kap k m + ∑ p ∈ S, ((padicValNat p m:ℝ)+1)^k * Real.log p ^ (k+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpr := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hpos : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).ne_zero
    have hnd : ¬ p ∣ ∏ q ∈ S, q := by
      intro hd
      obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hpr (hS' q hq)).mp hdiv
      exact hp (he ▸ hq)
    let _ : Fact p.Prime := ⟨hpr⟩
    rw [Finset.prod_insert hp, Finset.sum_insert hp, mul_assoc,
      kap_prime_mul k hpr (mul_ne_zero hpos hm), ih hS', padicValNat.mul hpos hm,
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
    ring

theorem kap_sqfree_mul (k : ℕ) {l m : ℕ} (hl : Squarefree l) (hm : m ≠ 0) :
    kap k (l*m) =
      kap k m + ∑ p ∈ l.primeFactors, ((padicValNat p m:ℝ)+1)^k * Real.log p ^ (k+1) := by
  have H := kap_prod_mul k l.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hm
  rwa [Nat.prod_primeFactors_of_squarefree hl] at H

/-- Move the extra logarithm off the von Mangoldt factor. -/
theorem kap_two_transfer (m : ℕ) :
    kap 2 m = Real.log m * kap 1 m -
      ∑ q ∈ m.divisors, Λ q * Real.log q * Real.log (m / q : ℕ) := by
  rw [kap, kap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := Nat.pos_of_mem_divisors hq
  have hm0 := (Nat.mem_divisors.mp hq).2
  rw [Nat.cast_div (Nat.mem_divisors.mp hq).1 (by exact_mod_cast hq0.ne'),
    Real.log_div (by exact_mod_cast hm0) (by exact_mod_cast hq0.ne')]
  ring

/-- Signed Poisson brackets prior to extracting the smooth part. -/
def dual (i m : ℕ) (D : ℝ) : ℝ :=
  -(∑ q ∈ m.divisors, Λ q * (D - Real.log q)^i)

theorem dual_one (m : ℕ) (D : ℝ) :
    dual 1 m D = -D^2 + kap 1 m - D * (Real.log m - D) := by
  have H : dual 1 m D = kap 1 m - D * Real.log m := by
    rw [dual, kap, ← ArithmeticFunction.vonMangoldt_sum (n := m),
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [H]
  ring

theorem dual_two (m : ℕ) (D : ℝ) :
    dual 2 m D = -D^3 + 2 * D * kap 1 m - kap 2 m - D^2 * (Real.log m - D) := by
  have H : dual 2 m D = 2 * D * kap 1 m - kap 2 m - D^2 * Real.log m := by
    rw [dual, kap, kap, ← ArithmeticFunction.vonMangoldt_sum (n := m),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [H]
  ring

theorem forward_two {α : Type*} (s : Finset α) (x : α → ℝ) (u : ℝ)
    (hs : ∑ i ∈ s, x i = u) :
    -(∑ i ∈ s, x i * (u - x i)^2) =
      -u^3 + 2*u * (∑ i ∈ s, (x i)^2) - ∑ i ∈ s, (x i)^3 := by
  calc
    _ = -(u^2 * (∑ i ∈ s, x i) - 2*u * (∑ i ∈ s, (x i)^2) + ∑ i ∈ s, (x i)^3) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by rw [hs]; ring

end Mixed979
end
