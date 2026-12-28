/-
SPDX-License-Identifier: Apache-2.0
A second logarithm in a Fourier packet can be evaluated at the packet centre.
All estimates are absolute, before applying Poisson summation.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Mixed979
open scoped BigOperators

/-- The real variable N here is the product n q. -/
def packetLoss (T k N m : ℝ) : ℝ :=
  T * |Real.log m - Real.log (N/k)| / Real.sqrt (m*k*N)

theorem near_packet {T K k N m : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hTK : 2*K ≤ T)
    (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    (hs : |T * Real.log (m*k/N)| ≤ K) :
    N ≤ 2*m*k ∧ |m-N/k| ≤ 2*K*(N/k)/T ∧ packetLoss T k N m ≤ 2*K/N := by
  let B := N/k
  have hB : 0 < B := div_pos hN hk
  have he : m*k/N = m/B := by dsimp [B]; field_simp
  rw [he, abs_mul, abs_of_pos hT] at hs
  have ha : |Real.log (m/B)| ≤ K/T := (le_div_iff₀' hT).mpr hs
  have h1 : B - m ≤ B * (K/T) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hB)
    have h' : 1 - K/T ≤ m/B := by linarith only [h, (abs_le.mp ha).1]
    have := (le_div_iff₀ hB).mp h'
    linarith
  have h2 : m - B ≤ m * (K/T) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hB hm)
    rw [← inv_div, Real.log_inv, inv_div] at h
    have h' : 1 - K/T ≤ B/m := by linarith only [h, (abs_le.mp ha).2]
    have := (le_div_iff₀ hm).mp h'
    linarith
  have hsmall : K/T ≤ 1/2 := (div_le_iff₀ hT).mpr (by linarith)
  have h3 : B ≤ 2*m := by linarith only [h1, mul_le_mul_of_nonneg_left hsmall hB.le]
  have h4 : m ≤ 2*B := by linarith only [h2, mul_le_mul_of_nonneg_left hsmall hm.le]
  have h5 := (div_le_iff₀ hk).mp (show N/k ≤ 2*m from h3)
  refine ⟨h5, ?_, ?_⟩
  · change |m-B| ≤ 2*K*B/T
    rw [show 2*K*B/T = 2*B*(K/T) by ring]
    have hkt : 0 ≤ K/T := div_nonneg hK hT.le
    exact abs_le.mpr ⟨by linarith only [h1, mul_nonneg hB.le hkt],
      h2.trans (mul_le_mul_of_nonneg_right h4 hkt)⟩
  · have hlow : N/2 ≤ Real.sqrt (m*k*N) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h5 hN.le, sq_nonneg N]
    have hsqrt : 0 < Real.sqrt (m*k*N) := by positivity
    rw [Real.log_div hm.ne' hB.ne'] at hs
    unfold packetLoss
    apply (div_le_div_iff₀ hsqrt hN).mpr
    change T * |Real.log m - Real.log B| * N ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs hN.le, mul_le_mul_of_nonneg_left hlow hK]

theorem card_near (S : Finset ℕ) (B R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ m ∈ S, |(m:ℝ)-B| ≤ R) :
    (S.card:ℝ) ≤ 1 + 2*R := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    have hsub : S ⊆ Finset.Icc a b := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem S h)
    have hcount := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcount
    have hc : (S.card:ℝ) + a ≤ (b:ℝ)+1 := by
      exact_mod_cast (show S.card + a ≤ b+1 from by omega)
    have ha := (abs_le.mp (hs a (Finset.min'_mem S h))).1
    have hb := (abs_le.mp (hs b (Finset.max'_mem S h))).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The weighted factors besides the second logarithm need only a uniform bound C. -/
theorem packet_sum {T K k N C : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hTK : 2*K ≤ T)
    (hk : 0 < k) (hN : 0 < N) (hC : 0 ≤ C)
    (M : Finset ℕ) (a : ℕ → ℝ) (hm : ∀ m ∈ M, 0 < m)
    (hs : ∀ m ∈ M, a m ≠ 0 → |T * Real.log (m*k/N)| ≤ K)
    (hb : ∀ m ∈ M, a m ≠ 0 → a m ≤ C * packetLoss T k N m) :
    ∑ m ∈ M, a m ≤ 2*C*K/N + 8*C*K^2/(k*T) := by
  classical
  let S := M.filter (fun m => a m ≠ 0)
  have hrestrict : ∑ m ∈ M, a m = ∑ m ∈ S, a m := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hmem hnot
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hmem,hn⟩)
  have hnear (m : ℕ) (hmem : m ∈ S) :
      |(m:ℝ)-N/k| ≤ 2*K*(N/k)/T ∧ a m ≤ C*(2*K/N) := by
    obtain ⟨hmM, hne⟩ := Finset.mem_filter.mp hmem
    obtain ⟨_,h1,h2⟩ := near_packet hT hK hTK hk hN
      (show (0:ℝ) < m by exact_mod_cast hm m hmM) (hs m hmM hne)
    exact ⟨h1, (hb m hmM hne).trans (mul_le_mul_of_nonneg_left h2 hC)⟩
  have hcard := card_near S (N/k) (2*K*(N/k)/T) (by positivity) fun m h => (hnear m h).1
  rw [hrestrict]
  calc
    _ ≤ ∑ _m ∈ S, C*(2*K/N) := Finset.sum_le_sum fun m h => (hnear m h).2
    _ = (S.card:ℝ) * (C*(2*K/N)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2*(2*K*(N/k)/T)) * (C*(2*K/N)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring


theorem card_cap (S : Finset ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ B) : (S.card:ℝ) ≤ B := by
  by_cases h : S.Nonempty
  · let b := S.max' h
    have hsub : S ⊆ Finset.Icc 1 b := by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨(hs m hm).1, Finset.le_max' _ _ hm⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (show (S.card:ℝ) ≤ b by exact_mod_cast hc).trans (hs b (Finset.max'_mem S h)).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    exact hB

/-- Aggregate bound at fixed h=k and n. A single power of the harmonic sum and
    Y/T remain after summing all possible prime powers q. -/
theorem packet_label {T K k n C Y : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hTK : 2*K ≤ T)
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (Q M : Finset ℕ) (a : ℕ → ℕ → ℝ) (hq : ∀ q ∈ Q, 0 < q)
    (hm : ∀ m ∈ M, 0 < m ∧ (m:ℝ) ≤ Y)
    (hs : ∀ q ∈ Q, ∀ m ∈ M, a q m ≠ 0 → |T * Real.log (m*k/(n*q))| ≤ K)
    (hb : ∀ q ∈ Q, ∀ m ∈ M, a q m ≠ 0 → a q m ≤ C * packetLoss T k (n*q) m) :
    (∑ q ∈ Q, ∑ m ∈ M, a q m) ≤
      2*C*K/n * ((∑ q ∈ Q, 1/(q:ℝ)) + 8*K*Y/T) := by
  classical
  let S := Q.filter (fun q => ∃ m ∈ M, a q m ≠ 0)
  have hsub : S ⊆ Q := Finset.filter_subset _ _
  have hrestrict : (∑ q ∈ Q, ∑ m ∈ M, a q m) = ∑ q ∈ S, ∑ m ∈ M, a q m := by
    refine (Finset.sum_subset hsub ?_).symm
    intro q hmem hnot
    refine Finset.sum_eq_zero fun m hmm => ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hmem,m,hmm,hne⟩)
  have hcap : (S.card:ℝ) ≤ 2*Y*k/n := by
    refine card_cap S _ (by positivity) ?_
    intro q hmem
    obtain ⟨hqQ, m, hmM, hne⟩ := Finset.mem_filter.mp hmem
    have hq' : (0:ℝ) < q := by exact_mod_cast hq q hqQ
    have hm' : (0:ℝ) < m := by exact_mod_cast (hm m hmM).1
    have hnear := (near_packet hT hK hTK hk (mul_pos hn hq') hm' (hs q hqQ m hmM hne)).1
    refine ⟨hq q hqQ, (le_div_iff₀' hn).mpr ?_⟩
    exact hnear.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm m hmM).2 (by norm_num)) hk.le)
  have hsum : (∑ q ∈ S, 1/(q:ℝ)) ≤ ∑ q ∈ Q, 1/(q:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by positivity
  rw [hrestrict]
  calc
    _ ≤ ∑ q ∈ S, (2*C*K/n * (1/(q:ℝ)) + 8*C*K^2/(k*T)) := by
      refine Finset.sum_le_sum fun q hmem => ?_
      have hqQ := hsub hmem
      have hq' : (0:ℝ) < q := by exact_mod_cast hq q hqQ
      have H := packet_sum hT hK hTK hk (mul_pos hn hq') hC M (a q)
        (fun m h => (hm m h).1) (hs q hqQ) (hb q hqQ)
      rw [show 2*C*K/(n*q) = 2*C*K/n*(1/(q:ℝ)) by ring] at H
      exact H
    _ = 2*C*K/n * (∑ q ∈ S, 1/(q:ℝ)) + (S.card:ℝ) * (8*C*K^2/(k*T)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ 2*C*K/n * (∑ q ∈ Q, 1/(q:ℝ)) + 2*Y*k/n * (8*C*K^2/(k*T)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_right hcap (by positivity))
    _ = _ := by rw [mul_add (2*C*K/n)]; field_simp

end Mixed979
end
