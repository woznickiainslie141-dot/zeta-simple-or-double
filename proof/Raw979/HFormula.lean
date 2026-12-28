import Low90.Core

/- Endpoint moment formula for the 22 tap rows. The standard taps have r = 0.
   This file uses the public Knausgård simplex and boundary formulas through Low90.Core.
   The two outer Taylor orders are i and j, d is the auxiliary coefficient order. -/
noncomputable section
namespace Gram979
open Distinct67.MarkedGram

def hSlot (r : ℕ) : List ℕ := if r = 0 then [] else [r - 1]

def hIntegralQ (Ln : List ℕ) (r s pa pb p q : ℕ) : ℚ :=
  match r1Of (hSlot r) pa, r2Of (hSlot s) pb 0 with
  | some (c1n, c1d, e1o), some (c2n, c2d, e2o) =>
    let deg1 := match e1o with | none => 0 | some e => e + 1
    let deg2 := match e2o with | none => 0 | some e => e + 1
    let (cnn, cnd, _) := simplexVecPowND Ln (deg1 + deg2 + p + q + 1)
    ((cnn : ℚ) / (cnd : ℚ)) * ((c1n : ℚ) / (c1d : ℚ)) * ((c2n : ℚ) / (c2d : ℚ)) *
      match e1o, e2o with
      | none, none => (1 : ℚ) / ((p + q + 1 : ℕ) : ℚ)
      | some e1, none => B_left e1 p q 1
      | none, some e2 => B_left e2 q p 1
      | some e1, some e2 => B_A1 e1 e2 p q 1 + B_A1 e2 e1 q p 1
  | _, _ => 0

def hIntegral (Ln : List ℕ) (r s pa pb p q : ℕ) : ℝ :=
  (hIntegralQ Ln r s pa pb p q : ℝ)

def hConfigs (r s : ℕ) : List (ℝ × List ℕ × ℕ × ℕ) :=
  [(1, [], r, s)] ++
  (if r = 0 then [] else [(-1, [r-1], 0, s)]) ++
  (if s = 0 then [] else [(-1, [s-1], r, 0)]) ++
  (if r = 0 ∨ s = 0 then [] else [(1, [r-1,s-1], 0, 0), (1, [r+s-1], 0, 0)])

def hMoment (r s pa pb p q : ℕ) : ℝ :=
  ((hConfigs r s).map fun (sg, Ln, u, v) => sg * hIntegral Ln u v pa pb p q).sum

def hBin (P : ℤ) (j : ℕ) : ℝ :=
  if 0 ≤ P then (P.toNat.choose j : ℝ)
  else (-1 : ℝ)^j * (((j + (-P).toNat - 1).choose j : ℕ) : ℝ)

def hResidue (i j d E A B T K : ℕ) : ℝ :=
  let m := (i - A) + (d - T)
  let P : ℤ := (K : ℤ) - 1 - (m : ℤ)
  let n : ℤ := ((j - B : ℕ) : ℤ) - P - (E : ℤ)
  if A ≤ i ∧ B ≤ j ∧ T ≤ d ∧ 0 ≤ n then
    (-1 : ℝ)^m * hBin P (j-B) / (n.toNat.factorial : ℝ)
  else 0

def hBranches (pb : ℕ) : List (ℝ × ℕ × ℕ × ℕ × ℕ) :=
  [(-1, 1,0,0,0), (1, 0,0,1,0), (-(0:ℝ)^pb, 0,0,0,0),
    ((-1:ℝ)^pb, 0,0,0,1), ((-1:ℝ)^pb, 0,1,0,0)]

def hWeight (i j d k a t E h pa pb : ℕ) : ℝ :=
  ((hBranches pb).map fun (sc, x, y, z, w) =>
    sc * hResidue i j d E (a + y*pb) (z*pb) (t + w*pb) (k + pa + x*pb + h)).sum

def hGrid (i j d k a t p q r s h0 E h : ℕ) : ℝ :=
  ((List.range 7).map fun pa =>
    ((List.range 7).map fun pb =>
      hWeight i j d k a t E h pa pb *
        ((-1:ℝ)^pa / (2^(1+pa+pb) * (pa.factorial:ℝ) * (pb.factorial:ℝ))) *
        hMoment r s pa pb p (q+h0)).sum).sum

def hInner (i j d k a t p q r s : ℕ) : ℝ :=
  hGrid i j d k a t p q r s 0 0 0 +
  ((List.range 7).map fun h =>
      ((q.factorial:ℝ) / (2^(h+1) * ((q+(h+1)).factorial:ℝ))) *
      hGrid i j d k a t p q r s (h+1) 1 h).sum

def hLeft (m : ℕ) : List (ℝ × ℕ × ℕ) := [(2*m, m-1, 0), (1,m,1)]

def hRight (n : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
  [(2*n, n-1, 0, 0), (1,n,1,0), (1,n,0,1), (1 / (2 * (n+1:ℝ)), n+1,1,1)]

def hScale (r s : ℕ) : ℝ :=
  (-1:ℝ)^((if r = 0 then 0 else 1 : ℕ) + (if s = 0 then 0 else 1 : ℕ)) / 2^(r+s)

def hPacket (i j d m n r s : ℕ) : ℝ :=
  hScale r s * ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) =>
      c * b * hInner i j d k a t p q r s).sum).sum

def hGram (i j m n r s : ℕ) : ℝ :=
  (i.factorial:ℝ) * (j.factorial:ℝ) *
   (hPacket i j 0 m n r s + hPacket i j 1 m n r s + hPacket j i 1 n m s r)

end Gram979
end
