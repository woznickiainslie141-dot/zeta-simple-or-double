import Finite979.Raw

namespace Finite979

theorem dot_comm (x y : List Int) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      change a * b + dot x y = b * a + dot y x
      rw [Int.mul_comm, ih]

theorem goodRow_correct {s e : Nat} {x : List Int} {as : List Int} {ys : List (List Int)}
    (h : goodRow s e x as ys = true) (j : Nat) (hj : j < ys.length) :
    (s * as.getD j 0 - dot x (ys.getD j [])).natAbs ≤ e := by
  induction as generalizing ys j with
  | nil => cases ys <;> simp [goodRow] at h hj
  | cons a as ih =>
    cases ys with
    | nil => simp at hj
    | cons y ys =>
      simp only [goodRow, Bool.and_eq_true, Nat.ble_eq] at h
      cases j with
      | zero => exact h.1
      | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem goodData_correct {s e : Nat} {rows xs : List (List Int)}
    (h : goodData s e rows xs = true) (i j : Nat) (hij : i ≤ j) (hj : j < xs.length) :
    (s * ((rows.getD i []).getD (j - i) 0 - if i = j then (1 : Int) else 0) -
      dot (xs.getD i []) (xs.getD j [])).natAbs ≤ e := by
  induction rows generalizing xs i j with
  | nil => cases xs <;> simp [goodData] at h hj
  | cons row rows ih =>
    cases xs with
    | nil => simp at hj
    | cons x xs =>
      cases row with
      | nil => simp [goodData] at h
      | cons a as =>
        simp only [goodData, Bool.and_eq_true, Nat.ble_eq] at h
        cases i with
        | zero =>
          cases j with
          | zero => exact h.1.1
          | succ j =>
            simpa using goodRow_correct h.1.2 j (Nat.lt_of_succ_lt_succ hj)
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            simpa using ih h.2 i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem check_correct {T : Table} {n s e : Nat} {xs : List (List Int)}
    (h : check T n s e xs = true) :
    T.den ≠ 0 ∧ n * e < s ∧
      ∀ i j : Fin n, (s * (T.numer i.val j.val - if i = j then (1 : Int) else 0) -
        dot (xs.getD i.val []) (xs.getD j.val [])).natAbs ≤ e := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨hd, hx⟩, hs⟩, hg⟩ := h
  refine ⟨hd,hs,fun i j => ?_⟩
  unfold Table.numer
  simp only [Fin.ext_iff]
  rcases Nat.le_total i.val j.val with hij | hji
  · rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
    exact goodData_correct hg _ _ hij (hx.symm ▸ j.isLt)
  · rw [Nat.min_eq_right hji, Nat.max_eq_left hji, dot_comm]
    simp only [eq_comm (a := i.val)]
    exact goodData_correct hg _ _ hji (hx.symm ▸ i.isLt)

end Finite979
