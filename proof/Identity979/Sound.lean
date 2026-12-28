import Identity979.Covers
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Fin

namespace Finite979.Cert
noncomputable section

def weight (F : Nat → ℝ) (t : Term) : ℝ := (t.2 : ℝ) * F t.1

def value (F : Nat → ℝ) (p : Packet) : ℝ :=
  ∑ i ∈ Finset.range p.size, weight F (p.term i)

theorem block_zero (F : Nat → ℝ) (f : Nat → Term) (u : List Nat)
    (h : groupOK f u = true) : (u.map fun i => weight F (f i)).sum = 0 := by
  simp only [groupOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, beq_iff_eq] at h
  set k := (f (u.headD 0)).1 with hk
  have aux (t : List Nat) (ht : ∀ i ∈ t, (f i).1 = k) :
      (t.map fun i => weight F (f i)).sum =
        ((t.foldr (fun i s => Int.add (f i).2 s) 0 : Int) : ℝ) * F k := by
    induction t with
    | nil => simp
    | cons a t ih =>
      have ha : (f a).1 = k := ht a (by simp)
      have hh : ∀ i ∈ t, (f i).1 = k := fun i hi => ht i (by simp [hi])
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih hh]
      change ((f a).2 : ℝ) * F (f a).1 + _ = (((f a).2 + _ : Int) : ℝ) * _
      rw [ha, Int.cast_add, add_mul]
  rw [aux u h.1, h.2, Int.cast_zero, zero_mul]

theorem sound (F : Nat → ℝ) {p : Packet} {gs : Groups}
    (hm : witness p gs = true) (hc : check p gs = true) : value F p = 0 := by
  have hsum (xs : Groups) (h : check p xs = true) :
      (xs.flatten.map fun i => weight F (p.term i)).sum = 0 := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [check, List.all_cons, Bool.and_eq_true] at h
      simp only [List.flatten_cons, List.map_append, List.sum_append,
        block_zero F p.term a h.1, ih h.2, zero_add]
  have hr (n : Nat) : ((List.range n).map fun i => weight F (p.term i)).sum =
      ∑ i ∈ Finset.range n, weight F (p.term i) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
  rw [value, ← hr p.size, ((covers hm).map (fun i => weight F (p.term i))).sum_eq]
  exact hsum gs hc

theorem value_join (F : Nat → ℝ) (p q : Packet) :
    value F (join p q) = value F p + value F q := by
  simp only [value, join, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem blocks (n k : Nat) (g : Nat → ℝ) :
    (∑ u ∈ Finset.range (n*k), g u) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range k, g (i*k+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem dmod (i j n : Nat) (hj : j < n) :
    (i*n+j)/n = i ∧ (i*n+j)%n = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

def bilinear (n : Nat) (inds : List Row) (T : Table) (g : Row → Row → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
     ((sym T i.val j.val : ℝ) / (T.den : ℝ)) *
       g (atD (0,0) inds i.val) (atD (0,0) inds j.val)

def Realizes (F : Nat → ℝ) (k d : Nat) (p : Entry) (g : Row → Row → ℝ) : Prop :=
  ∀ (a b : Row) (c : Int), (∑ r ∈ Finset.range k, weight F (p a b c r)) =
    (c : ℝ) * (d : ℝ) * g a b

theorem factor_exact {d : Nat} {T : Table} (h : valid T d = true) :
    (factor T d : ℝ) * (T.den : ℝ) * (d : ℝ) = (unit : ℝ) := by
  have he : unit / (T.den*d) * (T.den*d) = unit := by
    simpa only [valid, Nat.beq_eq] using h
  change (((unit / (T.den*d) : Nat) : Int) : ℝ) * _ * _ = _
  rw [Int.cast_natCast, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, he]

theorem value_rows {F : Nat → ℝ} {n d k : Nat} {inds : List Row} {T : Table}
    {p : Entry} {g : Row → Row → ℝ} (h : valid T d = true) (hg : Realizes F k d p g) :
    value F (rows n inds T d k p) = (unit : ℝ) * bilinear n inds T g := by
  have hd : (T.den : ℝ) ≠ 0 := by
    intro h0
    have hx := factor_exact h
    rw [h0, mul_zero, zero_mul] at hx
    exact (by decide : (0 : Nat) ≠ unit) (Nat.cast_injective (R := ℝ) (by simpa using hx))
  simp only [value, rows, bilinear]
  rw [blocks (n*n) k, blocks n n]
  simp only [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := dmod i.val j.val n j.isLt
  rw [Finset.sum_congr rfl (g := fun r => weight F (p (atD (0,0) inds i.val)
    (atD (0,0) inds j.val) (Int.mul (factor T d) (sym T i.val j.val)) r)) (by
      intro r hr
      have ht := dmod (i.val*n+j.val) r k (Finset.mem_range.mp hr)
      rw [ht.1, ht.2, hs.1, hs.2])]
  rw [hg]
  change (((factor T d) * (sym T i.val j.val) : Int) : ℝ) * _ * _ = _
  rw [Int.cast_mul, ← factor_exact h]
  simp only [div_eq_mul_inv]
  calc
    _ = ((factor T d : ℝ) * (d : ℝ)) * ((sym T i.val j.val : ℝ) *
          g (atD (0,0) inds i.val) (atD (0,0) inds j.val)) := by ac_rfl
    _ = _ := by
      conv_lhs => rw [← one_mul ((factor T d : ℝ) * (d : ℝ)), ← mul_inv_cancel₀ hd]
      ac_rfl
end
end Finite979.Cert
