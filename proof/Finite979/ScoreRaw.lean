import Finite979.Raw

namespace Finite979

def atD {α : Type} (d : α) : List α → Nat → α
| [], _ => d
| x :: _, 0 => x
| _ :: xs, n+1 => atD d xs n

def sym (t : Table) (i j : Nat) : Int :=
  atD 0 (atD [] t.rows (Nat.min i j)) (Nat.max i j - Nat.min i j)
/-- A matrix of rational entries with a common denominator, stored by columns. -/
structure Rect where
  den : Nat
  cols : List (List Int)

def Rect.numer (b : Rect) (i j : Nat) : Int :=
  atD 0 (atD [] b.cols j) i

noncomputable def isAll (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n b => b && f n)

noncomputable def sumN (f : Nat → Int) : Nat → Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun n a => Int.add a (f n))

/-- Integer numerator of 2B - H X. -/
noncomputable def residual (k : Nat) (h : Table) (b x : Rect) (i a : Nat) : Int :=
  (2 * h.den * x.den : Nat) * b.numer i a -
  b.den * sumN (fun j => sym h i j * x.numer j a) k

noncomputable def checkColumn (k : Nat) (h : Table) (b x : Rect) (r : List (List Int))
    (a : Nat) : Bool :=
  Nat.ble (atD [] x.cols a).length k &&
    isAll (fun i => atD 0 (atD [] r a) i == residual k h b x i a) k

noncomputable def gainRow (n : Nat) (z : Table) (x : Rect) (r : List (List Int))
    (a : Nat) : Int :=
  sumN (fun b => sym z a b * dot (atD [] x.cols a) (atD [] r b)) n

noncomputable def costRow (n : Nat) (w o : Table) (a : Nat) : Int :=
  sumN (fun b => sym w a b * sym o a b) n

noncomputable def allPart (f : Nat → Bool) (lo n : Nat) : Bool :=
  isAll (fun i => f (i + lo)) n

noncomputable def sumPart (f : Nat → Int) (lo n : Nat) : Int :=
  sumN (fun i => f (i + lo)) n

theorem allPart_add {f : Nat → Bool} {lo n m : Nat} :
    allPart f lo (n+m) = (allPart f lo n && allPart f (lo+n) m) := by
  induction m with
  | zero => exact (Bool.and_true _).symm
  | succ m ih =>
    change (allPart f lo (n+m) && f (n+m+lo)) =
      (allPart f lo n && (allPart f (lo+n) m && f (m+(lo+n))))
    rw [ih, Bool.and_assoc, show n+m+lo=m+(lo+n) by omega]

theorem sumPart_add {f : Nat → Int} {lo n m : Nat} :
    sumPart f lo (n+m) = sumPart f lo n + sumPart f (lo+n) m := by
  induction m with
  | zero => exact (Int.add_zero _).symm
  | succ m ih =>
    change sumPart f lo (n+m) + f (n+m+lo) =
      sumPart f lo n + (sumPart f (lo+n) m + f (m+(lo+n)))
    rw [ih, Int.add_assoc, show n+m+lo=m+(lo+n) by omega]

theorem all_join {f : Nat → Bool} {lo n m : Nat} (h1 : allPart f lo n = true)
    (h2 : allPart f (lo+n) m = true) : allPart f lo (n+m) = true := by
  rw [allPart_add, h1, h2]
  rfl

theorem sum_join {f : Nat → Int} {lo n m : Nat} {x y : Int} (h1 : sumPart f lo n = x)
    (h2 : sumPart f (lo+n) m = y) : sumPart f lo (n+m) = x + y := by
  rw [sumPart_add, h1, h2]

end Finite979
