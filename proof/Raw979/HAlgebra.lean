/- Portions from Kristian Muri Knausgård, STVA217, 25 December 2026.
   Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
   SPDX-License-Identifier: Apache-2.0
   Extracted elementary arithmetic definitions from chunks 22 and 24 (fact through r2Of).
   Reworked endpoint arithmetic for Init-only kernel verification and the 22 taps.
-/
import Init

namespace Gram979.EndpointQ
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
def qpow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => q * qpow q n
def qdivNat (a b : Nat) : Rat :=
  (a : Rat) / (b : Rat)
def sumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n
def B_left (a p q : Nat) (th : Rat) : Rat :=
  let den := fact (a + p + q + 2)
  let s := sumRange (q + 1) fun m =>
    qdivNat (choose q m * fact (a + q - m) * fact (p + m)) den
  s * qpow th (a + p + q + 2)
def B_A1 (a b p q : Nat) (th : Rat) : Rat :=
  let den := fact (a + b + p + q + 3)
  let fb := fact b
  let s := sumRange (q + 1) fun m =>
    qdivNat (choose q m * fb * fact (q - m) * fact (a + b + q - m + 1) * fact (p + m))
            (fact (b + q - m + 1) * den)
  s * qpow th (a + b + p + q + 3)
def betaND (a b : Nat) : Nat × Nat := (fact a * fact b, fact (a + b + 1))
def simplexVecPowND : List Nat → Nat → Nat × Nat × Nat
  | [], P => (1, 1, P)
  | e :: rest, P =>
      let (n, d, Q) := simplexVecPowND rest P
      let (bn, bd) := betaND e Q
      (n * bn, d * bd, e + Q + 1)
def r1Of (L₁ : List Nat) (pa : Nat) : Option (Nat × Nat × Option Nat) :=
  match L₁ with
  | [] => if pa = 0 then some (1, 1, none) else none
  | [e] => some (1, 1, some (e + pa))
  | [e₁, e₂] => let (cn, cd) := betaND e₁ e₂; some (cn, cd, some (e₁ + e₂ + 1 + pa))
  | _ => none
def r2Of (L₂ : List Nat) (pb1 pb2 : Nat) : Option (Nat × Nat × Option Nat) :=
  match L₂ with
  | [] => if pb1 = 0 && pb2 = 0 then some (1, 1, none) else none
  | [f] => if pb2 = 0 then some (1, 1, some (f + pb1)) else none
  | [f₁, f₂] => let (cn, cd) := betaND (f₁ + pb1) (f₂ + pb2); some (cn, cd, some (f₁ + pb1 + f₂ + pb2 + 1))
  | _ => none

def hSlot (r : Nat) : List Nat := if r = 0 then [] else [r - 1]

def hIntegralQ (Ln : List Nat) (r s pa pb p q : Nat) : Rat :=
  match r1Of (hSlot r) pa, r2Of (hSlot s) pb 0 with
  | some (c1n, c1d, e1o), some (c2n, c2d, e2o) =>
    let deg1 := match e1o with | none => 0 | some e => e + 1
    let deg2 := match e2o with | none => 0 | some e => e + 1
    let (cnn, cnd, _) := simplexVecPowND Ln (deg1 + deg2 + p + q + 1)
    ((cnn : Rat) / (cnd : Rat)) * ((c1n : Rat) / (c1d : Rat)) * ((c2n : Rat) / (c2d : Rat)) *
      match e1o, e2o with
      | none, none => (1 : Rat) / ((p + q + 1 : Nat) : Rat)
      | some e1, none => B_left e1 p q 1
      | none, some e2 => B_left e2 q p 1
      | some e1, some e2 => B_A1 e1 e2 p q 1 + B_A1 e2 e1 q p 1
  | _, _ => 0

def hConfigs (r s : Nat) : List (Rat × List Nat × Nat × Nat) :=
  [(1, [], r, s)] ++
  (if r = 0 then [] else [(-1, [r-1], 0, s)]) ++
  (if s = 0 then [] else [(-1, [s-1], r, 0)]) ++
  (if r = 0 ∨ s = 0 then [] else [(1, [r-1,s-1], 0, 0), (1, [r+s-1], 0, 0)])

def hMoment (r s pa pb p q : Nat) : Rat :=
  ((hConfigs r s).map fun (sg, Ln, u, v) => sg * hIntegralQ Ln u v pa pb p q).sum

def hBin (P : Int) (j : Nat) : Rat :=
  if 0 ≤ P then (choose P.toNat j : Rat)
  else (-1 : Rat)^j * ((choose (j + (-P).toNat - 1) j : Nat) : Rat)

def hResidue (i j d E A B T K : Nat) : Rat :=
  let m := (i - A) + (d - T)
  let P : Int := (K : Int) - 1 - (m : Int)
  let n : Int := ((j - B : Nat) : Int) - P - (E : Int)
  if A ≤ i ∧ B ≤ j ∧ T ≤ d ∧ 0 ≤ n then
    (-1 : Rat)^m * hBin P (j-B) / (fact n.toNat : Rat)
  else 0

def hBranches (pb : Nat) : List (Rat × Nat × Nat × Nat × Nat) :=
  [(-1, 1,0,0,0), (1, 0,0,1,0), (-(0:Rat)^pb, 0,0,0,0),
    ((-1:Rat)^pb, 0,0,0,1), ((-1:Rat)^pb, 0,1,0,0)]

def hWeight (i j d k a t E h pa pb : Nat) : Rat :=
  ((hBranches pb).map fun (sc, x, y, z, w) =>
    sc * hResidue i j d E (a + y*pb) (z*pb) (t + w*pb) (k + pa + x*pb + h)).sum

abbrev Point := Rat × Nat × Nat

def singleton (i j d k a t E h pa pb : Nat) : List Point :=
  let w := hWeight i j d k a t E h pa pb
  if w = 0 then [] else [(w * ((-1:Rat)^pa / (2^(1+pa+pb) * (fact pa:Rat) * (fact pb:Rat))), pa, pb)]

def support (i j d k a t E h : Nat) : List Point :=
  (List.range 7).flatMap fun pa => (List.range 7).flatMap fun pb => singleton i j d k a t E h pa pb

def hGrid (i j d k a t p q r s h0 E h : Nat) : Rat :=
  ((support i j d k a t E h).map fun (c,pa,pb) => c * hMoment r s pa pb p (q+h0)).sum

def hInner (i j d k a t p q r s : Nat) : Rat :=
  hGrid i j d k a t p q r s 0 0 0 +
  ((List.range 7).map fun h =>
      ((fact q:Rat) / (2^(h+1) * (fact (q+(h+1)):Rat))) *
      hGrid i j d k a t p q r s (h+1) 1 h).sum

def hLeft (m : Nat) : List (Rat × Nat × Nat) := [(2*m, m-1, 0), (1,m,1)]

def hRight (n : Nat) : List (Rat × Nat × Nat × Nat) :=
  [(2*n, n-1, 0, 0), (1,n,1,0), (1,n,0,1), (1 / (2 * (n+1:Rat)), n+1,1,1)]

def hScale (r s : Nat) : Rat :=
  (-1:Rat)^((if r = 0 then 0 else 1 : Nat) + (if s = 0 then 0 else 1 : Nat)) / 2^(r+s)

def hPacket (i j d m n r s : Nat) : Rat :=
  hScale r s * ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) =>
      c * b * hInner i j d k a t p q r s).sum).sum

def hGram (i j m n r s : Nat) : Rat :=
  (fact i:Rat) * (fact j:Rat) *
   (hPacket i j 0 m n r s + hPacket i j 1 m n r s + hPacket j i 1 n m s r)

end Gram979.EndpointQ
