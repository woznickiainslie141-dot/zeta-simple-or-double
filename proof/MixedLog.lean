/-
SPDX-License-Identifier: Apache-2.0
Reduction of the short contribution to the original one-prime-log class.
-/
import MixedArithmetic

noncomputable section
namespace Mixed979
open scoped BigOperators ArithmeticFunction

/-- A reduction leaving the smooth weight untouched. In particular both short
    convolutions are allowed by DevSum_seqA_le in the original proof. -/
theorem kap_two_short (m : ℕ) :
    kap 2 m = Real.log m ^ 3 -
      ∑ q ∈ m.divisors, Λ q * Real.log (m / q : ℕ) ^ 2 -
      2 * ∑ q ∈ m.divisors, Λ q * Real.log q * Real.log (m / q : ℕ) := by
  have h : Real.log m ^ 3 = ∑ q ∈ m.divisors, Λ q * Real.log m ^ 2 := by
    rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum]
    ring
  rw [kap, h, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := Nat.pos_of_mem_divisors hq
  have hm0 := (Nat.mem_divisors.mp hq).2
  rw [Nat.cast_div (Nat.mem_divisors.mp hq).1 (by exact_mod_cast hq0.ne'),
    Real.log_div (by exact_mod_cast hm0) (by exact_mod_cast hq0.ne')]
  ring

/-- Counting complete residue classes without requiring k to be prime. -/
theorem range_dvd {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) (c : ℝ) :
    (∑ m ∈ Finset.range k, if d ∣ m then c else 0) = (k/d:ℕ) * c := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hk
  rw [← Finset.sum_filter]
  have hEq : (Finset.range k).filter (d ∣ ·) =
      (Finset.range (k/d)).image (fun i => d*i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm,i,rfl⟩
      refine ⟨i,?_,rfl⟩
      rw [← Nat.mul_lt_mul_left hd0, Nat.mul_div_cancel' hd]
      exact hm
    · rintro ⟨i,hi,rfl⟩
      rw [← Nat.mul_lt_mul_left hd0,Nat.mul_div_cancel' hd] at hi
      exact ⟨hi,dvd_mul_right _ _⟩
  rw [hEq, Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injective,
    Finset.card_range]
  exact fun i j h => Nat.eq_of_mul_eq_mul_left hd0 h

/-- A periodic sequence with zero complete sum on every period has a bounded
    incomplete sum. This lemma uses only the absolute bound on the remainder. -/
theorem periodic_short (f : ℕ → ℝ) (k : ℕ) (hk : 0 < k)
    (hper : ∀ m, f (m+k) = f m) (hzero : ∑ m ∈ Finset.range k, f m = 0)
    (hbd : ∀ m, |f m| ≤ 1) (M : ℕ) :
    |∑ m ∈ Finset.range M, f m| ≤ k := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h : M < k
    · refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
        fun m _ => hbd m).trans ?_)
      simpa using (show (M:ℝ) ≤ k by exact_mod_cast h.le)
    · rw [← Nat.add_sub_of_le (le_of_not_gt h), Finset.sum_range_add, hzero, zero_add]
      simp_rw [Nat.add_comm k, hper]
      exact ih _ (Nat.sub_lt (by omega) hk)

end Mixed979
end
