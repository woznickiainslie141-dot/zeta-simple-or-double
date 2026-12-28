import Finite979.ScoreRaw

/- Sparse real polynomial identities for two occurrence classes.
   An arbitrary list of groups is checked twice. The bit mask and length
   establish that it partitions the input slots. Each group has one
   monomial key, with total coefficient zero. -/
namespace Finite979.Cert
abbrev Row := Nat × Nat
abbrev Term := Nat × Int
abbrev Groups := List (List Nat)

def code (i j : Nat) : Nat :=
  if i < j then j*j+j+i else i*i+i+j
def atom (i j k l : Nat) (c : Int) : Term :=
  (code (code i j) (code k l), c)

def unit : Nat := 472236648286964521369600
def factor (T : Table) (d : Nat) : Int := Int.ofNat (unit / (T.den * d))
def valid (T : Table) (d : Nat) : Bool :=
  Nat.beq (unit / (T.den * d) * (T.den * d)) unit

structure Packet where
  size : Nat
  term : Nat → Term

def join (f g : Packet) : Packet :=
  ⟨f.size + g.size, fun i => if i < f.size then f.term i else g.term (i-f.size)⟩

abbrev Entry := Row → Row → Int → Nat → Term

def rows (n : Nat) (inds : List Row) (T : Table) (d k : Nat) (p : Entry) : Packet :=
  ⟨n*n*k, fun u =>
    let i := u/k/n
    let j := u/k%n
    let c := Int.mul (factor T d) (sym T i j)
    p (atD (0,0) inds i) (atD (0,0) inds j) c (u%k)⟩

def word (s : Int) : Entry := fun a b c _ =>
  atom a.1 a.2 b.1 b.2 (Int.mul s c)
def iv (s : Int) : Entry := fun a b c l =>
  if l == 0 then atom a.1 b.2 a.2 b.1 c
  else atom a.1 b.1 a.2 b.2 (Int.mul s c)

def box : Entry := fun a b c l =>
  if l == 0 then atom a.2 0 b.2 0 (Int.mul (if a.1 == b.1 then 7 else -3) c)
  else if l == 1 then atom a.2 (7+(a.1-b.1)) b.2 0 (if b.1 ≤ a.1 then Int.mul (-100) c else 0)
  else atom a.2 0 b.2 (7+(b.1-a.1)) (if a.1 ≤ b.1 then Int.mul (-100) c else 0)

def reflect (s : Int) : Entry := fun a b c l =>
  if l < 3 then box a b c l else if l == 3 then atom a.2 b.2 0 0 (Int.mul (-3) (Int.mul s c))
  else atom a.2 b.2 (7+(9-a.1-b.1)) 0 (Int.mul (-100) (Int.mul s c))

def mask : List Nat → Nat
  | [] => 0
  | i::is => (1 <<< i) ||| mask is

def witness (p : Packet) (gs : Groups) : Bool :=
  gs.flatten.length == p.size && (mask gs.flatten + 1 == (1 <<< p.size))

def groupOK (f : Nat → Term) (u : List Nat) : Bool :=
  let k := (f (u.headD 0)).1
  (u.all fun i => Nat.beq (f i).1 k) &&
    ((u.foldr (fun i s => Int.add (f i).2 s) 0) == (0 : Int))

def check (p : Packet) (gs : Groups) : Bool := gs.all (groupOK p.term)

theorem check_join {p : Packet} {xs ys : Groups}
    (hx : check p xs = true) (hy : check p ys = true) :
    check p (xs ++ ys) = true := by
  simp only [check, List.all_append, Bool.and_eq_true] at *
  exact ⟨hx, hy⟩

end Finite979.Cert
