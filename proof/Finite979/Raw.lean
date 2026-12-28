import Init

namespace Finite979

structure Table where
  den : Nat
  rows : List (List Int)

def Table.numer (a : Table) (i j : Nat) : Int :=
  (a.rows.getD (min i j) []).getD (max i j - min i j) 0

def dot : List Int → List Int → Int
| [], _ => 0
| _, [] => 0
| x :: xs, y :: ys => Int.add (Int.mul x y) (dot xs ys)

def goodRow (s e : Nat) (x : List Int) :
    List Int → List (List Int) → Bool
| [], [] => true
| a :: as, y :: ys =>
    (Int.sub (Int.mul s a) (dot x y)).natAbs.ble e &&
    goodRow s e x as ys
| _, _ => false

def goodData (s e : Nat) : List (List Int) → List (List Int) → Bool
| [], [] => true
| (a :: as) :: arr, x :: xs =>
    (Int.sub (Int.mul s (Int.sub a 1)) (dot x x)).natAbs.ble e &&
    goodRow s e x as xs && goodData s e arr xs
| _, _ => false

def check (T : Table) (n s e : Nat) (xs : List (List Int)) : Bool :=
  T.den != 0 && xs.length == n && Nat.blt (n*e) s &&
  goodData s e T.rows xs

end Finite979
