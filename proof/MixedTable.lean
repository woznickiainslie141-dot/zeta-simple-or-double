/-
SPDX-License-Identifier: Apache-2.0
Finite differences for the principal term of the first and second mixed moments.
The sign includes the outer Möbius coefficient.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Mixed979
noncomputable section
open scoped BigOperators
variable {α : Type*}

def delta (S : Finset α) (w : α → ℝ) (Q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-1:ℝ)^S.card * ∑ s ∈ S.powerset, (-1:ℝ)^s.card * Q (t + ∑ a ∈ s, w a)

theorem delta_insert [DecidableEq α] {S : Finset α} {a : α} (ha : a ∉ S)
    (w : α → ℝ) (Q : ℝ → ℝ) (t : ℝ) :
    delta (insert a S) w Q t = delta S w Q (t + w a) - delta S w Q t := by
  unfold delta
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha,
      ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
  rw [Finset.card_insert_of_notMem has, Finset.sum_insert has, pow_succ, pow_succ]
  rw [← add_assoc t]
  ring

theorem signs [DecidableEq α] (S : Finset α) :
    (∑ s ∈ S.powerset, (-1:ℝ)^s.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [ite_eq_right (Finset.insert_ne_empty a S), Finset.sum_powerset_insert ha,
        ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
    rw [Finset.card_insert_of_notMem has, pow_succ]
    ring
/-- The signed sum of an additive correction is concentrated on one prime. -/
theorem additive_sum (S : Finset α) (b : α → ℝ) :
    (∑ s ∈ S.powerset, (-1:ℝ)^s.card * ∑ a ∈ s, b a) =
      if S.card = 1 then -(∑ a ∈ S, b a) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have aux : (∑ s ∈ (insert a S).powerset, (-1:ℝ)^s.card * ∑ i ∈ s, b i) =
        -(b a) * ∑ s ∈ S.powerset, (-1:ℝ)^s.card := by
      rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      rw [Finset.card_insert_of_notMem has, Finset.sum_insert has, pow_succ]
      ring
    rw [aux, Finset.card_insert_of_notMem ha]
    by_cases h : S = ∅
    · subst S
      simp
    · have hc := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      have hv : (∑ s ∈ S.powerset, (-1:ℝ)^s.card) = 0 := by
        simpa [h] using signs S
      rw [hv, mul_zero, ite_eq_right (by omega)]

/-- Divided by the product of the logarithmic increments. This definition is
    polynomial even if some increments vanish. -/
def qdiff (b c t v : ℝ) : ℕ → ℝ
  | 0 => t^2/2 + b*t + c
  | 1 => t + v/2 + b
  | 2 => 1
  | _ => 0

def cdiff (a b c t v : ℝ) : ℕ → ℝ
  | 0 => t^3/3 + a*t^2 + b*t + c
  | 1 => t^2 + t*v + v^2/3 + a*(2*t+v) + b
  | 2 => 2*t + v + 2*a
  | 3 => 2
  | _ => 0

theorem delta_quadratic (S : Finset α) (w : α → ℝ) (b c t : ℝ) :
    delta S w (fun x => x^2/2 + b*x + c) t =
      (∏ i ∈ S, w i) * qdiff b c t (∑ i ∈ S, w i) S.card := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simp [delta, qdiff]
  | insert i S hi ih =>
    rw [delta_insert hi, ih, ih, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Finset.sum_insert hi]
    generalize hn : S.card = n
    rcases n with _|_|_|n
    · rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
      simp only [qdiff]
      ring
    all_goals simp only [qdiff]; ring

theorem delta_cubic (S : Finset α) (w : α → ℝ) (a b c t : ℝ) :
    delta S w (fun x => x^3/3 + a*x^2 + b*x + c) t =
      (∏ i ∈ S, w i) * cdiff a b c t (∑ i ∈ S, w i) S.card := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simp [delta, cdiff]
  | insert i S hi ih =>
    rw [delta_insert hi, ih, ih, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Finset.sum_insert hi]
    generalize hn : S.card = n
    rcases n with _|_|_|_|n
    · rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
      simp only [cdiff]
      ring
    all_goals simp only [cdiff]; ring

def row1 (u v : ℝ) : ℕ → ℝ
  | 0 => 1/2 - u - u^2/2
  | 1 => 1 - u - v/2
  | 2 => 1
  | _ => 0

def row2 (u v : ℝ) : ℕ → ℝ
  | 0 => u^2 + u^3/3 - 1/3
  | 1 => u^2 - 1 + v - v^2/3
  | 2 => v - 2
  | 3 => -2
  | _ => 0

def localQ (S : Finset α) (w : α → ℝ) (u : ℝ) : ℝ :=
  delta S w (fun x => x^2 / 2) (1-u) +
    ∑ s ∈ S.powerset, (-1:ℝ)^s.card * ∑ i ∈ s, w i ^ 2

def localC (S : Finset α) (w : α → ℝ) (u : ℝ) : ℝ :=
  delta S w (fun x => x^3 / 3) (1-u) +
    ∑ s ∈ S.powerset, (-1:ℝ)^s.card * ∑ i ∈ s, w i ^ 3

/-- Both columns of the local table, for arbitrary finite prime sets. -/
theorem principal_table (S : Finset α) (w : α → ℝ) (u : ℝ) :
    let D := (∑ i ∈ S, w i) - u
    let v := ∑ i ∈ S, w i
    ((if S.card = 0 then -D^2 else 0) + localQ S w u =
      (∏ i ∈ S, w i) * row1 u v S.card) ∧
    ((if S.card = 0 then -D^3 else 0) + 2*D*localQ S w u - localC S w u =
      (∏ i ∈ S, w i) * row2 u v S.card) := by
  have hq := delta_quadratic S w 0 0 (1-u)
  have hc := delta_cubic S w 0 0 0 (1-u)
  simp only [zero_mul, add_zero] at hq hc
  dsimp only
  unfold localQ localC
  rw [hq, hc, additive_sum S (fun i => w i ^ 2), additive_sum S (fun i => w i ^ 3)]
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    simp [qdiff, cdiff, row1, row2]
    constructor <;> ring
  by_cases h1 : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    simp [qdiff, cdiff, row1, row2]
    constructor <;> ring
  simp only [ite_eq_right h0, ite_eq_right h1]
  generalize hn : S.card = n
  rcases n with _|_|_|_|n
  · exact (h0 hn).elim
  · exact (h1 hn).elim
  all_goals constructor <;> simp only [qdiff, cdiff, row1, row2] <;> ring

theorem total_unmarked (u v : ℝ) :
    (row1 u v 1 + v/2 * row1 u v 2 + v^2/12 * row1 u v 3 = 1-u) ∧
    (row2 u v 1 + v/2 * row2 u v 2 + v^2/12 * row2 u v 3 = u^2-1) := by
  constructor <;> simp only [row1, row2] <;> ring

theorem total_marked (u v : ℝ) (r : ℕ) :
    (v^r * row1 u v 1 + v^(r+1)/(r+1:ℝ) * row1 u v 2 +
      v^(r+2)/(2*(r+1:ℝ)*(r+2:ℝ)) * row1 u v 3 =
       (1-u)*v^r - ((r:ℝ)-1)/(2*(r+1:ℝ)) * v^(r+1)) ∧
    (v^r * row2 u v 1 + v^(r+1)/(r+1:ℝ) * row2 u v 2 +
      v^(r+2)/(2*(r+1:ℝ)*(r+2:ℝ)) * row2 u v 3 =
      (u^2-1)*v^r + ((r:ℝ)-1)/(r+1:ℝ)*v^(r+1) -
        ((r:ℝ)-1)/(3*(r+2:ℝ))*v^(r+2)) := by
  have h1 : (r:ℝ)+1 ≠ 0 := by positivity
  have h2 : (r:ℝ)+2 ≠ 0 := by positivity
  constructor <;> simp only [row1, row2, pow_succ] <;> field_simp <;> ring

end
end Mixed979
