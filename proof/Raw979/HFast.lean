import Raw979.HSparse

namespace Gram979.EndpointQ

def gridFast (i j d k a t p q r s h0 : Nat) : Rat :=
  ((sparse i j d k a t h0).map fun (c,pa,pb) => c * hMoment r s pa pb p (q+h0)).sum

def innerFast (i j d k a t p q r s : Nat) : Rat :=
  gridFast i j d k a t p q r s 0 +
  ((List.range 7).map fun h =>
      ((fact q:Rat) / (2^(h+1) * (fact (q+(h+1)):Rat))) *
      gridFast i j d k a t p q r s (h+1)).sum

def packetFast (i j d m n r s : Nat) : Rat :=
  hScale r s * ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) =>
      c * b * innerFast i j d k a t p q r s).sum).sum

def gramFast (i j m n r s : Nat) : Rat :=
  (fact i:Rat) * (fact j:Rat) *
   (packetFast i j 0 m n r s + packetFast i j 1 m n r s + packetFast j i 1 n m s r)


theorem gridFast_eq (i j d k a t p q r s h0 : Nat) :
    gridFast i j d k a t p q r s h0 =
      hGrid i j d k a t p q r s h0 (if h0 = 0 then 0 else 1) (h0-1) := by
  unfold gridFast
  rw [sparse_eq]
  rfl

theorem innerFast_eq (i j d k a t p q r s : Nat) :
    innerFast i j d k a t p q r s = hInner i j d k a t p q r s := by
  simp [innerFast, hInner, gridFast_eq]

theorem packetFast_eq (i j d m n r s : Nat) :
    packetFast i j d m n r s = hPacket i j d m n r s := by
  simp only [packetFast, hPacket, innerFast_eq]

theorem gramFast_eq (i j m n r s : Nat) :
    gramFast i j m n r s = hGram i j m n r s := by
  simp only [gramFast, hGram, packetFast_eq]

end Gram979.EndpointQ
