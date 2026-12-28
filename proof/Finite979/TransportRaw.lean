import Finite979.TransportData
import Finite979.ScoreData
import Raw979.OTable
import Raw979.LTable

namespace Finite979.Transport

noncomputable def atFast {α : Type} (d : α) (xs : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun x _ go n => Nat.casesOn n x go) xs

def force (n : Nat) (f : Nat → Int) : Int :=
  Nat.casesOn n (f 0) (fun m => f m.succ)


def oD : Nat := 31591290156152078318174208000000000000000000000000000000000000000
def lD : Nat := 91577575229127907030566174720000000000000000000

def expand (z : Int × Nat) : Int := Int.mul z.1 (Int.ofNat (Nat.pow 2 z.2))

noncomputable def oInt (i j : Nat) : Int :=
  force (Nat.min i j) fun lo => force (Nat.max i j - lo) fun d =>
  expand (atFast (0,0) (atFast [] BoardSource.data0 lo) d)

noncomputable def lInt (i j : Nat) : Int :=
  force j fun j => expand (atFast (0,0) (atFast [] BoardSource.data1985 i) j)

noncomputable def lin (r : Row) (f : Nat → Int) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun p _ a => Int.add (Int.mul p.1 (f p.2)) a) r

noncomputable def checkPair (a b : Nat) : Bool :=
  Int.mul (Int.ofNat O.den)
    (lin (atFast [] rows a) (fun i => lin (atFast [] rows b) (oInt i))) ==
    Int.mul (Int.ofNat (oD * 400 * 400)) (sym O a b)

noncomputable def checkTap (t a : Nat) : Bool :=
  Int.mul (Int.mul (invScale t) (Int.ofNat B.den))
    (lin (atFast [] rows a) (lInt t)) ==
    Int.mul (Int.ofNat (lD * 400)) (B.numer t a)

end Finite979.Transport
