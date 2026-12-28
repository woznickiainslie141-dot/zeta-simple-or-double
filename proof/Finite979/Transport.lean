import Finite979.TransportChecks
import Finite979.TransportProof

namespace Finite979.Transport
open Distinct67.WPF
noncomputable section

theorem row_bound (a : Fin 70) (p : ℤ × ℕ) (hp : p ∈ row a) : p.2 < 227 := by
  have h := isAll_of_true index_checked a
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)

private theorem O_eq_of_le (a b : Fin 70) (h : b.val ≤ a.val) :
    O.real 70 a b = linear (row a) (fun i => linear (row b)
      (fun j => Raw.oVal (min i j) (max i j))) := by
  apply pair_of_check
  exact isAll_of_true (pairs_checked a) ⟨b.val, Nat.lt_succ_of_le h⟩

/-- The Gram matrix of all 70 words is obtained by the same sparse linear map
on both legs of the published symmetric 227-column raw table. -/
theorem O_eq (a b : Fin 70) :
    O.real 70 a b = linear (row a) (fun i => linear (row b)
      (fun j => Raw.oVal (min i j) (max i j))) := by
  rcases le_total b.val a.val with h | h
  · exact O_eq_of_le a b h
  have hsym : O.real 70 a b = O.real 70 b a := by
    simp only [Table.real, Matrix.of_apply, Table.numer]
    rw [min_comm, max_comm]
  rw [hsym, O_eq_of_le b a h,
    linear_comm (row b) (row a) (fun i j => Raw.oVal (min i j) (max i j))]
  simp only [min_comm, max_comm]

/-- Only the first 15 taps correspond to rows from the public raw table.
The normalization is undone by the integral scale in front of the sum. -/
theorem B_eq (t : Fin 15) (a : Fin 70) :
    B.real 22 70 (Fin.castLE (by decide) t) a =
      (invScale t.val : ℝ) * linear (row a) (Raw.lVal t.val) := by
  apply tap_of_check
  exact isAll_of_true (isAll_of_true (f := fun t => isAll (checkTap t) 70)
    taps_checked t) a

end
end Finite979.Transport

#print axioms Finite979.Transport.row_bound
#print axioms Finite979.Transport.O_eq
#print axioms Finite979.Transport.B_eq
