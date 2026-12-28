/-
The 17 input letters as combinations of the raw letters.  In singleRow,
index 0 denotes the scalar 1.  A positive index j represents raw letter j-1.
The denominator is 20.  Products are checked against the 70 rows with
denominator 400 after collecting equal unordered pairs.
-/
import Finite979.TransportData
import Identity979.Blocks
import Raw979.Values

namespace Finite979.Transport
open Distinct67.WPF
noncomputable section

def hat9 : Row := [(10,1), (-20,2), (-10,9), (-9,10), (-8,11), (-7,12), (-6,13),
  (-5,14), (-4,15), (-3,16), (-2,17)]

def fine (k : ℕ) : Row :=
  if k = 9 then hat9 else [(1, if k < 9 then 9 + k else 8 + k)]

def singleRow (i : ℕ) : Row :=
  if i < 7 then
    [(20, if i = 0 then 0 else if i = 3 then 5 else if i = 4 then 7
           else if i = 5 then 6 else 2)]
  else
    let d := i - 7
    (if d = 0 then [] else fine (2*d-1)) ++
      (fine (2*d)).map (fun p => (2*p.1, p.2)) ++ fine (2*d+1)

abbrev Term := ℤ × ℕ × ℕ

def term (p q : ℤ × ℕ) : Term := (p.1*q.1, min p.2 q.2, max p.2 q.2)

def cross (x y : Row) : List Term := x.flatMap fun p => y.map (term p)

def key : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | [a] => (0,a+1)
  | a :: b :: _ => (a+1,b+1)

def negateRaw (p : ℤ × ℕ) : Term := (-p.1, key (Raw.word p.2))

def put (p : Term) : List Term → List Term
  | [] => [p]
  | q :: r =>
    if p.2 = q.2 then (p.1 + q.1, p.2) :: r else q :: put p r

def collect (r : List Term) := r.foldr put []

def terms (a : Fin 70) : List Term :=
  let w := atD (0,0) Cert.words a.val
  cross (singleRow w.1) (singleRow w.2) ++ (row a).map negateRaw

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem raw_short (i : Fin 227) : (Raw.word i.val).length ≤ 2 :=
  (by decide +kernel : ∀ j : Fin 227, (Raw.word j.val).length ≤ 2) i

theorem terms_zero (a : Fin 70) : (collect (terms a)).all (fun p => decide (p.1 = 0)) = true :=
  (by decide +kernel : ∀ b : Fin 70, (collect (terms b)).all (fun p => decide (p.1 = 0)) = true) a

end
end Finite979.Transport
