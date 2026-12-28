import Identity979.Packet

namespace Finite979.Cert

theorem mask_append (xs ys : List Nat) :
    mask (xs ++ ys) = mask xs ||| mask ys := by
  induction xs with
  | nil => simp [mask]
  | cons a as ih => simp [mask, ih, Nat.or_assoc]

theorem mask_mem (xs : List Nat) (n : Nat) : (mask xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons a as ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a)]

theorem perm_sub {l r : List Nat} (hu : l.Nodup) (hs : l ⊆ r)
    (hl : l.length = r.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have he : r = [] := List.eq_nil_of_length_eq_zero hl.symm
    rw [he]
  | cons a t ih =>
    rw [List.nodup_cons] at hu
    have ha : a ∈ r := hs (List.mem_cons_self ..)
    have sub : t ⊆ r.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hu.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs (List.mem_cons_of_mem _ hx))
    refine List.Perm.trans (List.Perm.cons a (ih hu.2 sub ?_)) (List.perm_cons_erase ha).symm
    rw [List.length_erase]
    simp only [List.length_cons] at hl
    simp [ha, ← hl]

theorem covers {p : Packet} {gs : Groups} (h : witness p gs = true) :
    (List.range p.size).Perm gs.flatten := by
  simp only [witness, Bool.and_eq_true, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
  apply perm_sub List.nodup_range _ (by rw [List.length_range, h.1])
  intro n hn
  rw [← mask_mem, show mask gs.flatten = 2^p.size-1 by rw [← h.2, Nat.add_sub_cancel],
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact List.mem_range.mp hn

def Marked (gs : Groups) (n b : Nat) : Prop :=
  gs.flatten.length = n ∧ mask gs.flatten = b

instance markedDec (gs : Groups) (n b : Nat) : Decidable (Marked gs n b) := by
  unfold Marked
  infer_instance

theorem Marked.join {gs hs : Groups} {a b c d : Nat}
    (g : Marked gs a b) (h : Marked hs c d) :
    Marked (gs ++ hs) (a + c) (b ||| d) := by
  simp only [Marked, List.flatten_append, mask_append, List.length_append, g.1, h.1, g.2, h.2, and_self]

theorem witness_of_marked {p : Packet} {gs : Groups} {n b : Nat}
    (h : Marked gs n b) (e : n = p.size ∧ b + 1 = (1 <<< p.size)) :
    witness p gs = true := by
  simp only [witness, h.1, h.2, Bool.and_eq_true, beq_iff_eq, e.1, e.2, and_self]

end Finite979.Cert
