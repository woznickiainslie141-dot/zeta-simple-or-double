/- Cheng Huang. The rational kernel is unchanged. Each finite block retains
   both orientations so that common subexpressions can reduce together. -/
import Raw979.HPoint
namespace Gram979.EndpointQ
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
def now (n : Nat) (f : Nat → Rat) : Rat :=
  Nat.casesOn n (f 0) (fun m => f m.succ)

theorem now_eq (n : Nat) (f : Nat → Rat) : now n f = f n := by cases n <;> rfl
def momentC (r s pa pb p q : Nat) : Rat :=
  now r fun r => now s fun s => now pa fun pa => now pb fun pb =>
  now p fun p => now q fun q => hMoment r s pa pb p q

def gridC (i j d k a t p q r s h0 : Nat) : Rat :=
  ((sparse i j d k a t h0).map fun (c,pa,pb) => c * momentC r s pa pb p (q+h0)).sum

def innerC (i j d k a t p q r s : Nat) : Rat :=
  gridC i j d k a t p q r s 0 +
  ((List.range 7).map fun h =>
      ((fact q:Rat) / (2^(h+1) * (fact (q+(h+1)):Rat))) *
      gridC i j d k a t p q r s (h+1)).sum

def packet0 (i j d m n r s : Nat) : Rat :=
  hScale r s * ((hLeft m).map fun (c,p,k) =>
    ((hRight n).map fun (b,q,a,t) =>
      c * b * innerC i j d k a t p q r s).sum).sum

def packetC (i j d m n r s : Nat) : Rat :=
  now i fun i => now j fun j => now m fun m => now n fun n =>
  now r fun r => now s fun s => packet0 i j d m n r s

def gramC (i j m n r s : Nat) : Rat :=
  (fact i:Rat) * (fact j:Rat) *
   (packetC i j 0 m n r s + packetC i j 1 m n r s + packetC j i 1 n m s r)

noncomputable abbrev pointC (i j : Nat) : Prop :=
  gramC (orderAt i) (orderAt j) (powerAt i) (powerAt j) (markAt i) (markAt j) =
    (Finite979.H.numer i j : Rat) / (Finite979.H.den : Rat)

private theorem gramC_eq : gramC = gramFast := by
  have hm : momentC = hMoment := by
    funext r s x y u v
    simp only [momentC, now_eq]
  have hg : gridC = gridFast := by
    funext i j d k a t p q r s h
    unfold gridC gridFast
    rw [hm]
  have hp : packetC = packetFast := by
    funext i j d m n r s
    simp only [packetC, now_eq, packet0, packetFast, innerC, innerFast, hg]
  funext i j m n r s
  simp only [gramC, gramFast, hp]

private theorem unpack {i j : Nat} (h : pointC i j) : point i j := by
  unfold pointC at h
  unfold point
  rwa [gramC_eq] at h

private theorem group_0_0 :
    ((((pointC 0 0 ∧ pointC 0 1) ∧ (pointC 1 0 ∧ pointC 0 2)) ∧ ((pointC 2 0 ∧ pointC 0 3) ∧ (pointC 3 0 ∧ pointC 1 1))) ∧ (((pointC 1 2 ∧ pointC 2 1) ∧ (pointC 1 3 ∧ pointC 3 1)) ∧ ((pointC 2 2 ∧ pointC 2 3) ∧ (pointC 3 2 ∧ pointC 3 3)))) := by decide +kernel

private theorem group_0_1 :
    ((((pointC 0 4 ∧ (pointC 4 0 ∧ pointC 0 5)) ∧ (pointC 5 0 ∧ (pointC 0 15 ∧ pointC 15 0))) ∧ ((pointC 1 4 ∧ (pointC 4 1 ∧ pointC 1 5)) ∧ (pointC 5 1 ∧ (pointC 1 15 ∧ pointC 15 1)))) ∧ (((pointC 2 4 ∧ (pointC 4 2 ∧ pointC 2 5)) ∧ (pointC 5 2 ∧ (pointC 2 15 ∧ pointC 15 2))) ∧ ((pointC 3 4 ∧ (pointC 4 3 ∧ pointC 3 5)) ∧ (pointC 5 3 ∧ (pointC 3 15 ∧ pointC 15 3))))) := by decide +kernel

private theorem group_0_2 :
    ((((pointC 0 16 ∧ (pointC 16 0 ∧ pointC 0 17)) ∧ (pointC 17 0 ∧ (pointC 0 18 ∧ pointC 18 0))) ∧ ((pointC 1 16 ∧ (pointC 16 1 ∧ pointC 1 17)) ∧ (pointC 17 1 ∧ (pointC 1 18 ∧ pointC 18 1)))) ∧ (((pointC 2 16 ∧ (pointC 16 2 ∧ pointC 2 17)) ∧ (pointC 17 2 ∧ (pointC 2 18 ∧ pointC 18 2))) ∧ ((pointC 3 16 ∧ (pointC 16 3 ∧ pointC 3 17)) ∧ (pointC 17 3 ∧ (pointC 3 18 ∧ pointC 18 3))))) := by decide +kernel

private theorem group_0_3 :
    ((((pointC 0 6 ∧ (pointC 6 0 ∧ pointC 0 9)) ∧ (pointC 9 0 ∧ (pointC 0 12 ∧ pointC 12 0))) ∧ ((pointC 1 6 ∧ (pointC 6 1 ∧ pointC 1 9)) ∧ (pointC 9 1 ∧ (pointC 1 12 ∧ pointC 12 1)))) ∧ (((pointC 2 6 ∧ (pointC 6 2 ∧ pointC 2 9)) ∧ (pointC 9 2 ∧ (pointC 2 12 ∧ pointC 12 2))) ∧ ((pointC 3 6 ∧ (pointC 6 3 ∧ pointC 3 9)) ∧ (pointC 9 3 ∧ (pointC 3 12 ∧ pointC 12 3))))) := by decide +kernel

private theorem group_0_4 :
    ((((pointC 0 19 ∧ pointC 19 0) ∧ (pointC 0 21 ∧ pointC 21 0)) ∧ ((pointC 1 19 ∧ pointC 19 1) ∧ (pointC 1 21 ∧ pointC 21 1))) ∧ (((pointC 2 19 ∧ pointC 19 2) ∧ (pointC 2 21 ∧ pointC 21 2)) ∧ ((pointC 3 19 ∧ pointC 19 3) ∧ (pointC 3 21 ∧ pointC 21 3)))) := by decide +kernel

private theorem group_0_5 :
    ((((pointC 0 7 ∧ (pointC 7 0 ∧ pointC 0 10)) ∧ (pointC 10 0 ∧ (pointC 0 13 ∧ pointC 13 0))) ∧ ((pointC 1 7 ∧ (pointC 7 1 ∧ pointC 1 10)) ∧ (pointC 10 1 ∧ (pointC 1 13 ∧ pointC 13 1)))) ∧ (((pointC 2 7 ∧ (pointC 7 2 ∧ pointC 2 10)) ∧ (pointC 10 2 ∧ (pointC 2 13 ∧ pointC 13 2))) ∧ ((pointC 3 7 ∧ (pointC 7 3 ∧ pointC 3 10)) ∧ (pointC 10 3 ∧ (pointC 3 13 ∧ pointC 13 3))))) := by decide +kernel

private theorem group_0_6 :
    (((((pointC 0 8 ∧ pointC 8 0) ∧ (pointC 0 11 ∧ pointC 11 0)) ∧ ((pointC 0 14 ∧ pointC 14 0) ∧ (pointC 0 20 ∧ pointC 20 0))) ∧ (((pointC 1 8 ∧ pointC 8 1) ∧ (pointC 1 11 ∧ pointC 11 1)) ∧ ((pointC 1 14 ∧ pointC 14 1) ∧ (pointC 1 20 ∧ pointC 20 1)))) ∧ ((((pointC 2 8 ∧ pointC 8 2) ∧ (pointC 2 11 ∧ pointC 11 2)) ∧ ((pointC 2 14 ∧ pointC 14 2) ∧ (pointC 2 20 ∧ pointC 20 2))) ∧ (((pointC 3 8 ∧ pointC 8 3) ∧ (pointC 3 11 ∧ pointC 11 3)) ∧ ((pointC 3 14 ∧ pointC 14 3) ∧ (pointC 3 20 ∧ pointC 20 3))))) := by decide +kernel

private theorem group_1_1 :
    (((pointC 4 4 ∧ pointC 4 5) ∧ (pointC 5 4 ∧ pointC 4 15)) ∧ ((pointC 15 4 ∧ pointC 5 5) ∧ (pointC 5 15 ∧ (pointC 15 5 ∧ pointC 15 15)))) := by decide +kernel

private theorem group_1_2 :
    ((((pointC 4 16 ∧ pointC 16 4) ∧ (pointC 4 17 ∧ pointC 17 4)) ∧ ((pointC 4 18 ∧ pointC 18 4) ∧ (pointC 5 16 ∧ (pointC 16 5 ∧ pointC 5 17)))) ∧ (((pointC 17 5 ∧ pointC 5 18) ∧ (pointC 18 5 ∧ pointC 15 16)) ∧ ((pointC 16 15 ∧ pointC 15 17) ∧ (pointC 17 15 ∧ (pointC 15 18 ∧ pointC 18 15))))) := by decide +kernel

private theorem group_1_3 :
    ((((pointC 4 6 ∧ pointC 6 4) ∧ (pointC 4 9 ∧ pointC 9 4)) ∧ ((pointC 4 12 ∧ pointC 12 4) ∧ (pointC 5 6 ∧ (pointC 6 5 ∧ pointC 5 9)))) ∧ (((pointC 9 5 ∧ pointC 5 12) ∧ (pointC 12 5 ∧ pointC 15 6)) ∧ ((pointC 6 15 ∧ pointC 15 9) ∧ (pointC 9 15 ∧ (pointC 15 12 ∧ pointC 12 15))))) := by decide +kernel

private theorem group_1_4 :
    (((pointC 4 19 ∧ (pointC 19 4 ∧ pointC 4 21)) ∧ (pointC 21 4 ∧ (pointC 5 19 ∧ pointC 19 5))) ∧ ((pointC 5 21 ∧ (pointC 21 5 ∧ pointC 15 19)) ∧ (pointC 19 15 ∧ (pointC 15 21 ∧ pointC 21 15)))) := by decide +kernel

private theorem group_1_5 :
    ((((pointC 4 7 ∧ pointC 7 4) ∧ (pointC 4 10 ∧ pointC 10 4)) ∧ ((pointC 4 13 ∧ pointC 13 4) ∧ (pointC 5 7 ∧ (pointC 7 5 ∧ pointC 5 10)))) ∧ (((pointC 10 5 ∧ pointC 5 13) ∧ (pointC 13 5 ∧ pointC 15 7)) ∧ ((pointC 7 15 ∧ pointC 15 10) ∧ (pointC 10 15 ∧ (pointC 15 13 ∧ pointC 13 15))))) := by decide +kernel

private theorem group_1_6 :
    ((((pointC 4 8 ∧ (pointC 8 4 ∧ pointC 4 11)) ∧ (pointC 11 4 ∧ (pointC 4 14 ∧ pointC 14 4))) ∧ ((pointC 4 20 ∧ (pointC 20 4 ∧ pointC 5 8)) ∧ (pointC 8 5 ∧ (pointC 5 11 ∧ pointC 11 5)))) ∧ (((pointC 5 14 ∧ (pointC 14 5 ∧ pointC 5 20)) ∧ (pointC 20 5 ∧ (pointC 15 8 ∧ pointC 8 15))) ∧ ((pointC 15 11 ∧ (pointC 11 15 ∧ pointC 15 14)) ∧ (pointC 14 15 ∧ (pointC 15 20 ∧ pointC 20 15))))) := by decide +kernel

private theorem group_2_2 :
    (((pointC 16 16 ∧ pointC 16 17) ∧ (pointC 17 16 ∧ pointC 16 18)) ∧ ((pointC 18 16 ∧ pointC 17 17) ∧ (pointC 17 18 ∧ (pointC 18 17 ∧ pointC 18 18)))) := by decide +kernel

private theorem group_2_3 :
    ((((pointC 16 6 ∧ pointC 6 16) ∧ (pointC 16 9 ∧ pointC 9 16)) ∧ ((pointC 16 12 ∧ pointC 12 16) ∧ (pointC 17 6 ∧ (pointC 6 17 ∧ pointC 17 9)))) ∧ (((pointC 9 17 ∧ pointC 17 12) ∧ (pointC 12 17 ∧ pointC 18 6)) ∧ ((pointC 6 18 ∧ pointC 18 9) ∧ (pointC 9 18 ∧ (pointC 18 12 ∧ pointC 12 18))))) := by decide +kernel

private theorem group_2_4 :
    (((pointC 16 19 ∧ (pointC 19 16 ∧ pointC 16 21)) ∧ (pointC 21 16 ∧ (pointC 17 19 ∧ pointC 19 17))) ∧ ((pointC 17 21 ∧ (pointC 21 17 ∧ pointC 18 19)) ∧ (pointC 19 18 ∧ (pointC 18 21 ∧ pointC 21 18)))) := by decide +kernel

private theorem group_2_5 :
    ((((pointC 16 7 ∧ pointC 7 16) ∧ (pointC 16 10 ∧ pointC 10 16)) ∧ ((pointC 16 13 ∧ pointC 13 16) ∧ (pointC 17 7 ∧ (pointC 7 17 ∧ pointC 17 10)))) ∧ (((pointC 10 17 ∧ pointC 17 13) ∧ (pointC 13 17 ∧ pointC 18 7)) ∧ ((pointC 7 18 ∧ pointC 18 10) ∧ (pointC 10 18 ∧ (pointC 18 13 ∧ pointC 13 18))))) := by decide +kernel

private theorem group_2_6 :
    ((((pointC 16 8 ∧ (pointC 8 16 ∧ pointC 16 11)) ∧ (pointC 11 16 ∧ (pointC 16 14 ∧ pointC 14 16))) ∧ ((pointC 16 20 ∧ (pointC 20 16 ∧ pointC 17 8)) ∧ (pointC 8 17 ∧ (pointC 17 11 ∧ pointC 11 17)))) ∧ (((pointC 17 14 ∧ (pointC 14 17 ∧ pointC 17 20)) ∧ (pointC 20 17 ∧ (pointC 18 8 ∧ pointC 8 18))) ∧ ((pointC 18 11 ∧ (pointC 11 18 ∧ pointC 18 14)) ∧ (pointC 14 18 ∧ (pointC 18 20 ∧ pointC 20 18))))) := by decide +kernel

private theorem group_3_3 :
    (((pointC 6 6 ∧ pointC 6 9) ∧ (pointC 9 6 ∧ pointC 6 12)) ∧ ((pointC 12 6 ∧ pointC 9 9) ∧ (pointC 9 12 ∧ (pointC 12 9 ∧ pointC 12 12)))) := by decide +kernel

private theorem group_3_4 :
    (((pointC 6 19 ∧ (pointC 19 6 ∧ pointC 6 21)) ∧ (pointC 21 6 ∧ (pointC 9 19 ∧ pointC 19 9))) ∧ ((pointC 9 21 ∧ (pointC 21 9 ∧ pointC 12 19)) ∧ (pointC 19 12 ∧ (pointC 12 21 ∧ pointC 21 12)))) := by decide +kernel

private theorem group_3_5 :
    ((((pointC 6 7 ∧ pointC 7 6) ∧ (pointC 6 10 ∧ pointC 10 6)) ∧ ((pointC 6 13 ∧ pointC 13 6) ∧ (pointC 9 7 ∧ (pointC 7 9 ∧ pointC 9 10)))) ∧ (((pointC 10 9 ∧ pointC 9 13) ∧ (pointC 13 9 ∧ pointC 12 7)) ∧ ((pointC 7 12 ∧ pointC 12 10) ∧ (pointC 10 12 ∧ (pointC 12 13 ∧ pointC 13 12))))) := by decide +kernel

private theorem group_3_6 :
    ((((pointC 6 8 ∧ (pointC 8 6 ∧ pointC 6 11)) ∧ (pointC 11 6 ∧ (pointC 6 14 ∧ pointC 14 6))) ∧ ((pointC 6 20 ∧ (pointC 20 6 ∧ pointC 9 8)) ∧ (pointC 8 9 ∧ (pointC 9 11 ∧ pointC 11 9)))) ∧ (((pointC 9 14 ∧ (pointC 14 9 ∧ pointC 9 20)) ∧ (pointC 20 9 ∧ (pointC 12 8 ∧ pointC 8 12))) ∧ ((pointC 12 11 ∧ (pointC 11 12 ∧ pointC 12 14)) ∧ (pointC 14 12 ∧ (pointC 12 20 ∧ pointC 20 12))))) := by decide +kernel

private theorem group_4_4 :
    ((pointC 19 19 ∧ pointC 19 21) ∧ (pointC 21 19 ∧ pointC 21 21)) := by decide +kernel

private theorem group_4_5 :
    (((pointC 19 7 ∧ (pointC 7 19 ∧ pointC 19 10)) ∧ (pointC 10 19 ∧ (pointC 19 13 ∧ pointC 13 19))) ∧ ((pointC 21 7 ∧ (pointC 7 21 ∧ pointC 21 10)) ∧ (pointC 10 21 ∧ (pointC 21 13 ∧ pointC 13 21)))) := by decide +kernel

private theorem group_4_6 :
    ((((pointC 19 8 ∧ pointC 8 19) ∧ (pointC 19 11 ∧ pointC 11 19)) ∧ ((pointC 19 14 ∧ pointC 14 19) ∧ (pointC 19 20 ∧ pointC 20 19))) ∧ (((pointC 21 8 ∧ pointC 8 21) ∧ (pointC 21 11 ∧ pointC 11 21)) ∧ ((pointC 21 14 ∧ pointC 14 21) ∧ (pointC 21 20 ∧ pointC 20 21)))) := by decide +kernel

private theorem group_5_5 :
    (((pointC 7 7 ∧ pointC 7 10) ∧ (pointC 10 7 ∧ pointC 7 13)) ∧ ((pointC 13 7 ∧ pointC 10 10) ∧ (pointC 10 13 ∧ (pointC 13 10 ∧ pointC 13 13)))) := by decide +kernel

private theorem group_5_6 :
    ((((pointC 7 8 ∧ (pointC 8 7 ∧ pointC 7 11)) ∧ (pointC 11 7 ∧ (pointC 7 14 ∧ pointC 14 7))) ∧ ((pointC 7 20 ∧ (pointC 20 7 ∧ pointC 10 8)) ∧ (pointC 8 10 ∧ (pointC 10 11 ∧ pointC 11 10)))) ∧ (((pointC 10 14 ∧ (pointC 14 10 ∧ pointC 10 20)) ∧ (pointC 20 10 ∧ (pointC 13 8 ∧ pointC 8 13))) ∧ ((pointC 13 11 ∧ (pointC 11 13 ∧ pointC 13 14)) ∧ (pointC 14 13 ∧ (pointC 13 20 ∧ pointC 20 13))))) := by decide +kernel

private theorem group_6_6 :
    ((((pointC 8 8 ∧ pointC 8 11) ∧ (pointC 11 8 ∧ pointC 8 14)) ∧ ((pointC 14 8 ∧ pointC 8 20) ∧ (pointC 20 8 ∧ pointC 11 11))) ∧ (((pointC 11 14 ∧ pointC 14 11) ∧ (pointC 11 20 ∧ pointC 20 11)) ∧ ((pointC 14 14 ∧ pointC 14 20) ∧ (pointC 20 14 ∧ pointC 20 20)))) := by decide +kernel

private theorem certified_0 : ∀ j < 22, point 0 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_0.1.1.1.1
  | 1 => exact unpack group_0_0.1.1.1.2
  | 2 => exact unpack group_0_0.1.1.2.2
  | 3 => exact unpack group_0_0.1.2.1.2
  | 4 => exact unpack group_0_1.1.1.1.1
  | 5 => exact unpack group_0_1.1.1.1.2.2
  | 6 => exact unpack group_0_3.1.1.1.1
  | 7 => exact unpack group_0_5.1.1.1.1
  | 8 => exact unpack group_0_6.1.1.1.1.1
  | 9 => exact unpack group_0_3.1.1.1.2.2
  | 10 => exact unpack group_0_5.1.1.1.2.2
  | 11 => exact unpack group_0_6.1.1.1.2.1
  | 12 => exact unpack group_0_3.1.1.2.2.1
  | 13 => exact unpack group_0_5.1.1.2.2.1
  | 14 => exact unpack group_0_6.1.1.2.1.1
  | 15 => exact unpack group_0_1.1.1.2.2.1
  | 16 => exact unpack group_0_2.1.1.1.1
  | 17 => exact unpack group_0_2.1.1.1.2.2
  | 18 => exact unpack group_0_2.1.1.2.2.1
  | 19 => exact unpack group_0_4.1.1.1.1
  | 20 => exact unpack group_0_6.1.1.2.2.1
  | 21 => exact unpack group_0_4.1.1.2.1
  | n+22 => omega

private theorem certified_1 : ∀ j < 22, point 1 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_0.1.1.2.1
  | 1 => exact unpack group_0_0.1.2.2.2
  | 2 => exact unpack group_0_0.2.1.1.1
  | 3 => exact unpack group_0_0.2.1.2.1
  | 4 => exact unpack group_0_1.1.2.1.1
  | 5 => exact unpack group_0_1.1.2.1.2.2
  | 6 => exact unpack group_0_3.1.2.1.1
  | 7 => exact unpack group_0_5.1.2.1.1
  | 8 => exact unpack group_0_6.1.2.1.1.1
  | 9 => exact unpack group_0_3.1.2.1.2.2
  | 10 => exact unpack group_0_5.1.2.1.2.2
  | 11 => exact unpack group_0_6.1.2.1.2.1
  | 12 => exact unpack group_0_3.1.2.2.2.1
  | 13 => exact unpack group_0_5.1.2.2.2.1
  | 14 => exact unpack group_0_6.1.2.2.1.1
  | 15 => exact unpack group_0_1.1.2.2.2.1
  | 16 => exact unpack group_0_2.1.2.1.1
  | 17 => exact unpack group_0_2.1.2.1.2.2
  | 18 => exact unpack group_0_2.1.2.2.2.1
  | 19 => exact unpack group_0_4.1.2.1.1
  | 20 => exact unpack group_0_6.1.2.2.2.1
  | 21 => exact unpack group_0_4.1.2.2.1
  | n+22 => omega

private theorem certified_2 : ∀ j < 22, point 2 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_0.1.2.1.1
  | 1 => exact unpack group_0_0.2.1.1.2
  | 2 => exact unpack group_0_0.2.2.1.1
  | 3 => exact unpack group_0_0.2.2.1.2
  | 4 => exact unpack group_0_1.2.1.1.1
  | 5 => exact unpack group_0_1.2.1.1.2.2
  | 6 => exact unpack group_0_3.2.1.1.1
  | 7 => exact unpack group_0_5.2.1.1.1
  | 8 => exact unpack group_0_6.2.1.1.1.1
  | 9 => exact unpack group_0_3.2.1.1.2.2
  | 10 => exact unpack group_0_5.2.1.1.2.2
  | 11 => exact unpack group_0_6.2.1.1.2.1
  | 12 => exact unpack group_0_3.2.1.2.2.1
  | 13 => exact unpack group_0_5.2.1.2.2.1
  | 14 => exact unpack group_0_6.2.1.2.1.1
  | 15 => exact unpack group_0_1.2.1.2.2.1
  | 16 => exact unpack group_0_2.2.1.1.1
  | 17 => exact unpack group_0_2.2.1.1.2.2
  | 18 => exact unpack group_0_2.2.1.2.2.1
  | 19 => exact unpack group_0_4.2.1.1.1
  | 20 => exact unpack group_0_6.2.1.2.2.1
  | 21 => exact unpack group_0_4.2.1.2.1
  | n+22 => omega

private theorem certified_3 : ∀ j < 22, point 3 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_0.1.2.2.1
  | 1 => exact unpack group_0_0.2.1.2.2
  | 2 => exact unpack group_0_0.2.2.2.1
  | 3 => exact unpack group_0_0.2.2.2.2
  | 4 => exact unpack group_0_1.2.2.1.1
  | 5 => exact unpack group_0_1.2.2.1.2.2
  | 6 => exact unpack group_0_3.2.2.1.1
  | 7 => exact unpack group_0_5.2.2.1.1
  | 8 => exact unpack group_0_6.2.2.1.1.1
  | 9 => exact unpack group_0_3.2.2.1.2.2
  | 10 => exact unpack group_0_5.2.2.1.2.2
  | 11 => exact unpack group_0_6.2.2.1.2.1
  | 12 => exact unpack group_0_3.2.2.2.2.1
  | 13 => exact unpack group_0_5.2.2.2.2.1
  | 14 => exact unpack group_0_6.2.2.2.1.1
  | 15 => exact unpack group_0_1.2.2.2.2.1
  | 16 => exact unpack group_0_2.2.2.1.1
  | 17 => exact unpack group_0_2.2.2.1.2.2
  | 18 => exact unpack group_0_2.2.2.2.2.1
  | 19 => exact unpack group_0_4.2.2.1.1
  | 20 => exact unpack group_0_6.2.2.2.2.1
  | 21 => exact unpack group_0_4.2.2.2.1
  | n+22 => omega

private theorem certified_4 : ∀ j < 22, point 4 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_1.1.1.1.2.1
  | 1 => exact unpack group_0_1.1.2.1.2.1
  | 2 => exact unpack group_0_1.2.1.1.2.1
  | 3 => exact unpack group_0_1.2.2.1.2.1
  | 4 => exact unpack group_1_1.1.1.1
  | 5 => exact unpack group_1_1.1.1.2
  | 6 => exact unpack group_1_3.1.1.1.1
  | 7 => exact unpack group_1_5.1.1.1.1
  | 8 => exact unpack group_1_6.1.1.1.1
  | 9 => exact unpack group_1_3.1.1.2.1
  | 10 => exact unpack group_1_5.1.1.2.1
  | 11 => exact unpack group_1_6.1.1.1.2.2
  | 12 => exact unpack group_1_3.1.2.1.1
  | 13 => exact unpack group_1_5.1.2.1.1
  | 14 => exact unpack group_1_6.1.1.2.2.1
  | 15 => exact unpack group_1_1.1.2.2
  | 16 => exact unpack group_1_2.1.1.1.1
  | 17 => exact unpack group_1_2.1.1.2.1
  | 18 => exact unpack group_1_2.1.2.1.1
  | 19 => exact unpack group_1_4.1.1.1
  | 20 => exact unpack group_1_6.1.2.1.1
  | 21 => exact unpack group_1_4.1.1.2.2
  | n+22 => omega

private theorem certified_5 : ∀ j < 22, point 5 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_1.1.1.2.1
  | 1 => exact unpack group_0_1.1.2.2.1
  | 2 => exact unpack group_0_1.2.1.2.1
  | 3 => exact unpack group_0_1.2.2.2.1
  | 4 => exact unpack group_1_1.1.2.1
  | 5 => exact unpack group_1_1.2.1.2
  | 6 => exact unpack group_1_3.1.2.2.1
  | 7 => exact unpack group_1_5.1.2.2.1
  | 8 => exact unpack group_1_6.1.2.1.2.2
  | 9 => exact unpack group_1_3.1.2.2.2.2
  | 10 => exact unpack group_1_5.1.2.2.2.2
  | 11 => exact unpack group_1_6.1.2.2.2.1
  | 12 => exact unpack group_1_3.2.1.1.2
  | 13 => exact unpack group_1_5.2.1.1.2
  | 14 => exact unpack group_1_6.2.1.1.1
  | 15 => exact unpack group_1_1.2.2.1
  | 16 => exact unpack group_1_2.1.2.2.1
  | 17 => exact unpack group_1_2.1.2.2.2.2
  | 18 => exact unpack group_1_2.2.1.1.2
  | 19 => exact unpack group_1_4.1.2.2.1
  | 20 => exact unpack group_1_6.2.1.1.2.2
  | 21 => exact unpack group_1_4.2.1.1
  | n+22 => omega

private theorem certified_6 : ∀ j < 22, point 6 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_3.1.1.1.2.1
  | 1 => exact unpack group_0_3.1.2.1.2.1
  | 2 => exact unpack group_0_3.2.1.1.2.1
  | 3 => exact unpack group_0_3.2.2.1.2.1
  | 4 => exact unpack group_1_3.1.1.1.2
  | 5 => exact unpack group_1_3.1.2.2.2.1
  | 6 => exact unpack group_3_3.1.1.1
  | 7 => exact unpack group_3_5.1.1.1.1
  | 8 => exact unpack group_3_6.1.1.1.1
  | 9 => exact unpack group_3_3.1.1.2
  | 10 => exact unpack group_3_5.1.1.2.1
  | 11 => exact unpack group_3_6.1.1.1.2.2
  | 12 => exact unpack group_3_3.1.2.2
  | 13 => exact unpack group_3_5.1.2.1.1
  | 14 => exact unpack group_3_6.1.1.2.2.1
  | 15 => exact unpack group_1_3.2.2.1.1
  | 16 => exact unpack group_2_3.1.1.1.2
  | 17 => exact unpack group_2_3.1.2.2.2.1
  | 18 => exact unpack group_2_3.2.2.1.1
  | 19 => exact unpack group_3_4.1.1.1
  | 20 => exact unpack group_3_6.1.2.1.1
  | 21 => exact unpack group_3_4.1.1.2.2
  | n+22 => omega

private theorem certified_7 : ∀ j < 22, point 7 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_5.1.1.1.2.1
  | 1 => exact unpack group_0_5.1.2.1.2.1
  | 2 => exact unpack group_0_5.2.1.1.2.1
  | 3 => exact unpack group_0_5.2.2.1.2.1
  | 4 => exact unpack group_1_5.1.1.1.2
  | 5 => exact unpack group_1_5.1.2.2.2.1
  | 6 => exact unpack group_3_5.1.1.1.2
  | 7 => exact unpack group_5_5.1.1.1
  | 8 => exact unpack group_5_6.1.1.1.1
  | 9 => exact unpack group_3_5.1.2.2.2.1
  | 10 => exact unpack group_5_5.1.1.2
  | 11 => exact unpack group_5_6.1.1.1.2.2
  | 12 => exact unpack group_3_5.2.2.1.1
  | 13 => exact unpack group_5_5.1.2.2
  | 14 => exact unpack group_5_6.1.1.2.2.1
  | 15 => exact unpack group_1_5.2.2.1.1
  | 16 => exact unpack group_2_5.1.1.1.2
  | 17 => exact unpack group_2_5.1.2.2.2.1
  | 18 => exact unpack group_2_5.2.2.1.1
  | 19 => exact unpack group_4_5.1.1.2.1
  | 20 => exact unpack group_5_6.1.2.1.1
  | 21 => exact unpack group_4_5.2.1.2.1
  | n+22 => omega

private theorem certified_8 : ∀ j < 22, point 8 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_6.1.1.1.1.2
  | 1 => exact unpack group_0_6.1.2.1.1.2
  | 2 => exact unpack group_0_6.2.1.1.1.2
  | 3 => exact unpack group_0_6.2.2.1.1.2
  | 4 => exact unpack group_1_6.1.1.1.2.1
  | 5 => exact unpack group_1_6.1.2.2.1
  | 6 => exact unpack group_3_6.1.1.1.2.1
  | 7 => exact unpack group_5_6.1.1.1.2.1
  | 8 => exact unpack group_6_6.1.1.1.1
  | 9 => exact unpack group_3_6.1.2.2.1
  | 10 => exact unpack group_5_6.1.2.2.1
  | 11 => exact unpack group_6_6.1.1.1.2
  | 12 => exact unpack group_3_6.2.1.2.2.2
  | 13 => exact unpack group_5_6.2.1.2.2.2
  | 14 => exact unpack group_6_6.1.1.2.2
  | 15 => exact unpack group_1_6.2.1.2.2.2
  | 16 => exact unpack group_2_6.1.1.1.2.1
  | 17 => exact unpack group_2_6.1.2.2.1
  | 18 => exact unpack group_2_6.2.1.2.2.2
  | 19 => exact unpack group_4_6.1.1.1.2
  | 20 => exact unpack group_6_6.1.2.1.2
  | 21 => exact unpack group_4_6.2.1.1.2
  | n+22 => omega

private theorem certified_9 : ∀ j < 22, point 9 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_3.1.1.2.1
  | 1 => exact unpack group_0_3.1.2.2.1
  | 2 => exact unpack group_0_3.2.1.2.1
  | 3 => exact unpack group_0_3.2.2.2.1
  | 4 => exact unpack group_1_3.1.1.2.2
  | 5 => exact unpack group_1_3.2.1.1.1
  | 6 => exact unpack group_3_3.1.2.1
  | 7 => exact unpack group_3_5.1.2.2.1
  | 8 => exact unpack group_3_6.1.2.1.2.2
  | 9 => exact unpack group_3_3.2.1.2
  | 10 => exact unpack group_3_5.1.2.2.2.2
  | 11 => exact unpack group_3_6.1.2.2.2.1
  | 12 => exact unpack group_3_3.2.2.1
  | 13 => exact unpack group_3_5.2.1.1.2
  | 14 => exact unpack group_3_6.2.1.1.1
  | 15 => exact unpack group_1_3.2.2.2.1
  | 16 => exact unpack group_2_3.1.1.2.2
  | 17 => exact unpack group_2_3.2.1.1.1
  | 18 => exact unpack group_2_3.2.2.2.1
  | 19 => exact unpack group_3_4.1.2.2.1
  | 20 => exact unpack group_3_6.2.1.1.2.2
  | 21 => exact unpack group_3_4.2.1.1
  | n+22 => omega

private theorem certified_10 : ∀ j < 22, point 10 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_5.1.1.2.1
  | 1 => exact unpack group_0_5.1.2.2.1
  | 2 => exact unpack group_0_5.2.1.2.1
  | 3 => exact unpack group_0_5.2.2.2.1
  | 4 => exact unpack group_1_5.1.1.2.2
  | 5 => exact unpack group_1_5.2.1.1.1
  | 6 => exact unpack group_3_5.1.1.2.2
  | 7 => exact unpack group_5_5.1.2.1
  | 8 => exact unpack group_5_6.1.2.1.2.2
  | 9 => exact unpack group_3_5.2.1.1.1
  | 10 => exact unpack group_5_5.2.1.2
  | 11 => exact unpack group_5_6.1.2.2.2.1
  | 12 => exact unpack group_3_5.2.2.2.1
  | 13 => exact unpack group_5_5.2.2.1
  | 14 => exact unpack group_5_6.2.1.1.1
  | 15 => exact unpack group_1_5.2.2.2.1
  | 16 => exact unpack group_2_5.1.1.2.2
  | 17 => exact unpack group_2_5.2.1.1.1
  | 18 => exact unpack group_2_5.2.2.2.1
  | 19 => exact unpack group_4_5.1.2.1
  | 20 => exact unpack group_5_6.2.1.1.2.2
  | 21 => exact unpack group_4_5.2.2.1
  | n+22 => omega

private theorem certified_11 : ∀ j < 22, point 11 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_6.1.1.1.2.2
  | 1 => exact unpack group_0_6.1.2.1.2.2
  | 2 => exact unpack group_0_6.2.1.1.2.2
  | 3 => exact unpack group_0_6.2.2.1.2.2
  | 4 => exact unpack group_1_6.1.1.2.1
  | 5 => exact unpack group_1_6.1.2.2.2.2
  | 6 => exact unpack group_3_6.1.1.2.1
  | 7 => exact unpack group_5_6.1.1.2.1
  | 8 => exact unpack group_6_6.1.1.2.1
  | 9 => exact unpack group_3_6.1.2.2.2.2
  | 10 => exact unpack group_5_6.1.2.2.2.2
  | 11 => exact unpack group_6_6.1.2.2.2
  | 12 => exact unpack group_3_6.2.2.1.2.1
  | 13 => exact unpack group_5_6.2.2.1.2.1
  | 14 => exact unpack group_6_6.2.1.1.1
  | 15 => exact unpack group_1_6.2.2.1.2.1
  | 16 => exact unpack group_2_6.1.1.2.1
  | 17 => exact unpack group_2_6.1.2.2.2.2
  | 18 => exact unpack group_2_6.2.2.1.2.1
  | 19 => exact unpack group_4_6.1.1.2.2
  | 20 => exact unpack group_6_6.2.1.2.1
  | 21 => exact unpack group_4_6.2.1.2.2
  | n+22 => omega

private theorem certified_12 : ∀ j < 22, point 12 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_3.1.1.2.2.2
  | 1 => exact unpack group_0_3.1.2.2.2.2
  | 2 => exact unpack group_0_3.2.1.2.2.2
  | 3 => exact unpack group_0_3.2.2.2.2.2
  | 4 => exact unpack group_1_3.1.2.1.2
  | 5 => exact unpack group_1_3.2.1.2.1
  | 6 => exact unpack group_3_3.2.1.1
  | 7 => exact unpack group_3_5.2.1.2.2
  | 8 => exact unpack group_3_6.2.1.2.2.1
  | 9 => exact unpack group_3_3.2.2.2.1
  | 10 => exact unpack group_3_5.2.2.1.2
  | 11 => exact unpack group_3_6.2.2.1.1
  | 12 => exact unpack group_3_3.2.2.2.2
  | 13 => exact unpack group_3_5.2.2.2.2.1
  | 14 => exact unpack group_3_6.2.2.1.2.2
  | 15 => exact unpack group_1_3.2.2.2.2.2
  | 16 => exact unpack group_2_3.1.2.1.2
  | 17 => exact unpack group_2_3.2.1.2.1
  | 18 => exact unpack group_2_3.2.2.2.2.2
  | 19 => exact unpack group_3_4.2.1.2.2
  | 20 => exact unpack group_3_6.2.2.2.2.1
  | 21 => exact unpack group_3_4.2.2.2.1
  | n+22 => omega

private theorem certified_13 : ∀ j < 22, point 13 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_5.1.1.2.2.2
  | 1 => exact unpack group_0_5.1.2.2.2.2
  | 2 => exact unpack group_0_5.2.1.2.2.2
  | 3 => exact unpack group_0_5.2.2.2.2.2
  | 4 => exact unpack group_1_5.1.2.1.2
  | 5 => exact unpack group_1_5.2.1.2.1
  | 6 => exact unpack group_3_5.1.2.1.2
  | 7 => exact unpack group_5_5.2.1.1
  | 8 => exact unpack group_5_6.2.1.2.2.1
  | 9 => exact unpack group_3_5.2.1.2.1
  | 10 => exact unpack group_5_5.2.2.2.1
  | 11 => exact unpack group_5_6.2.2.1.1
  | 12 => exact unpack group_3_5.2.2.2.2.2
  | 13 => exact unpack group_5_5.2.2.2.2
  | 14 => exact unpack group_5_6.2.2.1.2.2
  | 15 => exact unpack group_1_5.2.2.2.2.2
  | 16 => exact unpack group_2_5.1.2.1.2
  | 17 => exact unpack group_2_5.2.1.2.1
  | 18 => exact unpack group_2_5.2.2.2.2.2
  | 19 => exact unpack group_4_5.1.2.2.2
  | 20 => exact unpack group_5_6.2.2.2.2.1
  | 21 => exact unpack group_4_5.2.2.2.2
  | n+22 => omega

private theorem certified_14 : ∀ j < 22, point 14 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_6.1.1.2.1.2
  | 1 => exact unpack group_0_6.1.2.2.1.2
  | 2 => exact unpack group_0_6.2.1.2.1.2
  | 3 => exact unpack group_0_6.2.2.2.1.2
  | 4 => exact unpack group_1_6.1.1.2.2.2
  | 5 => exact unpack group_1_6.2.1.1.2.1
  | 6 => exact unpack group_3_6.1.1.2.2.2
  | 7 => exact unpack group_5_6.1.1.2.2.2
  | 8 => exact unpack group_6_6.1.2.1.1
  | 9 => exact unpack group_3_6.2.1.1.2.1
  | 10 => exact unpack group_5_6.2.1.1.2.1
  | 11 => exact unpack group_6_6.2.1.1.2
  | 12 => exact unpack group_3_6.2.2.2.1
  | 13 => exact unpack group_5_6.2.2.2.1
  | 14 => exact unpack group_6_6.2.2.1.1
  | 15 => exact unpack group_1_6.2.2.2.1
  | 16 => exact unpack group_2_6.1.1.2.2.2
  | 17 => exact unpack group_2_6.2.1.1.2.1
  | 18 => exact unpack group_2_6.2.2.2.1
  | 19 => exact unpack group_4_6.1.2.1.2
  | 20 => exact unpack group_6_6.2.2.1.2
  | 21 => exact unpack group_4_6.2.2.1.2
  | n+22 => omega

private theorem certified_15 : ∀ j < 22, point 15 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_1.1.1.2.2.2
  | 1 => exact unpack group_0_1.1.2.2.2.2
  | 2 => exact unpack group_0_1.2.1.2.2.2
  | 3 => exact unpack group_0_1.2.2.2.2.2
  | 4 => exact unpack group_1_1.2.1.1
  | 5 => exact unpack group_1_1.2.2.2.1
  | 6 => exact unpack group_1_3.2.1.2.2
  | 7 => exact unpack group_1_5.2.1.2.2
  | 8 => exact unpack group_1_6.2.1.2.2.1
  | 9 => exact unpack group_1_3.2.2.1.2
  | 10 => exact unpack group_1_5.2.2.1.2
  | 11 => exact unpack group_1_6.2.2.1.1
  | 12 => exact unpack group_1_3.2.2.2.2.1
  | 13 => exact unpack group_1_5.2.2.2.2.1
  | 14 => exact unpack group_1_6.2.2.1.2.2
  | 15 => exact unpack group_1_1.2.2.2.2
  | 16 => exact unpack group_1_2.2.1.2.2
  | 17 => exact unpack group_1_2.2.2.1.2
  | 18 => exact unpack group_1_2.2.2.2.2.1
  | 19 => exact unpack group_1_4.2.1.2.2
  | 20 => exact unpack group_1_6.2.2.2.2.1
  | 21 => exact unpack group_1_4.2.2.2.1
  | n+22 => omega

private theorem certified_16 : ∀ j < 22, point 16 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_2.1.1.1.2.1
  | 1 => exact unpack group_0_2.1.2.1.2.1
  | 2 => exact unpack group_0_2.2.1.1.2.1
  | 3 => exact unpack group_0_2.2.2.1.2.1
  | 4 => exact unpack group_1_2.1.1.1.2
  | 5 => exact unpack group_1_2.1.2.2.2.1
  | 6 => exact unpack group_2_3.1.1.1.1
  | 7 => exact unpack group_2_5.1.1.1.1
  | 8 => exact unpack group_2_6.1.1.1.1
  | 9 => exact unpack group_2_3.1.1.2.1
  | 10 => exact unpack group_2_5.1.1.2.1
  | 11 => exact unpack group_2_6.1.1.1.2.2
  | 12 => exact unpack group_2_3.1.2.1.1
  | 13 => exact unpack group_2_5.1.2.1.1
  | 14 => exact unpack group_2_6.1.1.2.2.1
  | 15 => exact unpack group_1_2.2.2.1.1
  | 16 => exact unpack group_2_2.1.1.1
  | 17 => exact unpack group_2_2.1.1.2
  | 18 => exact unpack group_2_2.1.2.2
  | 19 => exact unpack group_2_4.1.1.1
  | 20 => exact unpack group_2_6.1.2.1.1
  | 21 => exact unpack group_2_4.1.1.2.2
  | n+22 => omega

private theorem certified_17 : ∀ j < 22, point 17 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_2.1.1.2.1
  | 1 => exact unpack group_0_2.1.2.2.1
  | 2 => exact unpack group_0_2.2.1.2.1
  | 3 => exact unpack group_0_2.2.2.2.1
  | 4 => exact unpack group_1_2.1.1.2.2
  | 5 => exact unpack group_1_2.2.1.1.1
  | 6 => exact unpack group_2_3.1.2.2.1
  | 7 => exact unpack group_2_5.1.2.2.1
  | 8 => exact unpack group_2_6.1.2.1.2.2
  | 9 => exact unpack group_2_3.1.2.2.2.2
  | 10 => exact unpack group_2_5.1.2.2.2.2
  | 11 => exact unpack group_2_6.1.2.2.2.1
  | 12 => exact unpack group_2_3.2.1.1.2
  | 13 => exact unpack group_2_5.2.1.1.2
  | 14 => exact unpack group_2_6.2.1.1.1
  | 15 => exact unpack group_1_2.2.2.2.1
  | 16 => exact unpack group_2_2.1.2.1
  | 17 => exact unpack group_2_2.2.1.2
  | 18 => exact unpack group_2_2.2.2.1
  | 19 => exact unpack group_2_4.1.2.2.1
  | 20 => exact unpack group_2_6.2.1.1.2.2
  | 21 => exact unpack group_2_4.2.1.1
  | n+22 => omega

private theorem certified_18 : ∀ j < 22, point 18 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_2.1.1.2.2.2
  | 1 => exact unpack group_0_2.1.2.2.2.2
  | 2 => exact unpack group_0_2.2.1.2.2.2
  | 3 => exact unpack group_0_2.2.2.2.2.2
  | 4 => exact unpack group_1_2.1.2.1.2
  | 5 => exact unpack group_1_2.2.1.2.1
  | 6 => exact unpack group_2_3.2.1.2.2
  | 7 => exact unpack group_2_5.2.1.2.2
  | 8 => exact unpack group_2_6.2.1.2.2.1
  | 9 => exact unpack group_2_3.2.2.1.2
  | 10 => exact unpack group_2_5.2.2.1.2
  | 11 => exact unpack group_2_6.2.2.1.1
  | 12 => exact unpack group_2_3.2.2.2.2.1
  | 13 => exact unpack group_2_5.2.2.2.2.1
  | 14 => exact unpack group_2_6.2.2.1.2.2
  | 15 => exact unpack group_1_2.2.2.2.2.2
  | 16 => exact unpack group_2_2.2.1.1
  | 17 => exact unpack group_2_2.2.2.2.1
  | 18 => exact unpack group_2_2.2.2.2.2
  | 19 => exact unpack group_2_4.2.1.2.2
  | 20 => exact unpack group_2_6.2.2.2.2.1
  | 21 => exact unpack group_2_4.2.2.2.1
  | n+22 => omega

private theorem certified_19 : ∀ j < 22, point 19 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_4.1.1.1.2
  | 1 => exact unpack group_0_4.1.2.1.2
  | 2 => exact unpack group_0_4.2.1.1.2
  | 3 => exact unpack group_0_4.2.2.1.2
  | 4 => exact unpack group_1_4.1.1.2.1
  | 5 => exact unpack group_1_4.1.2.2.2
  | 6 => exact unpack group_3_4.1.1.2.1
  | 7 => exact unpack group_4_5.1.1.1
  | 8 => exact unpack group_4_6.1.1.1.1
  | 9 => exact unpack group_3_4.1.2.2.2
  | 10 => exact unpack group_4_5.1.1.2.2
  | 11 => exact unpack group_4_6.1.1.2.1
  | 12 => exact unpack group_3_4.2.2.1
  | 13 => exact unpack group_4_5.1.2.2.1
  | 14 => exact unpack group_4_6.1.2.1.1
  | 15 => exact unpack group_1_4.2.2.1
  | 16 => exact unpack group_2_4.1.1.2.1
  | 17 => exact unpack group_2_4.1.2.2.2
  | 18 => exact unpack group_2_4.2.2.1
  | 19 => exact unpack group_4_4.1.1
  | 20 => exact unpack group_4_6.1.2.2.1
  | 21 => exact unpack group_4_4.1.2
  | n+22 => omega

private theorem certified_20 : ∀ j < 22, point 20 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_6.1.1.2.2.2
  | 1 => exact unpack group_0_6.1.2.2.2.2
  | 2 => exact unpack group_0_6.2.1.2.2.2
  | 3 => exact unpack group_0_6.2.2.2.2.2
  | 4 => exact unpack group_1_6.1.2.1.2.1
  | 5 => exact unpack group_1_6.2.1.2.1
  | 6 => exact unpack group_3_6.1.2.1.2.1
  | 7 => exact unpack group_5_6.1.2.1.2.1
  | 8 => exact unpack group_6_6.1.2.2.1
  | 9 => exact unpack group_3_6.2.1.2.1
  | 10 => exact unpack group_5_6.2.1.2.1
  | 11 => exact unpack group_6_6.2.1.2.2
  | 12 => exact unpack group_3_6.2.2.2.2.2
  | 13 => exact unpack group_5_6.2.2.2.2.2
  | 14 => exact unpack group_6_6.2.2.2.1
  | 15 => exact unpack group_1_6.2.2.2.2.2
  | 16 => exact unpack group_2_6.1.2.1.2.1
  | 17 => exact unpack group_2_6.2.1.2.1
  | 18 => exact unpack group_2_6.2.2.2.2.2
  | 19 => exact unpack group_4_6.1.2.2.2
  | 20 => exact unpack group_6_6.2.2.2.2
  | 21 => exact unpack group_4_6.2.2.2.2
  | n+22 => omega

private theorem certified_21 : ∀ j < 22, point 21 j := by
  intro j hj
  match j with
  | 0 => exact unpack group_0_4.1.1.2.2
  | 1 => exact unpack group_0_4.1.2.2.2
  | 2 => exact unpack group_0_4.2.1.2.2
  | 3 => exact unpack group_0_4.2.2.2.2
  | 4 => exact unpack group_1_4.1.2.1
  | 5 => exact unpack group_1_4.2.1.2.1
  | 6 => exact unpack group_3_4.1.2.1
  | 7 => exact unpack group_4_5.2.1.1
  | 8 => exact unpack group_4_6.2.1.1.1
  | 9 => exact unpack group_3_4.2.1.2.1
  | 10 => exact unpack group_4_5.2.1.2.2
  | 11 => exact unpack group_4_6.2.1.2.1
  | 12 => exact unpack group_3_4.2.2.2.2
  | 13 => exact unpack group_4_5.2.2.2.1
  | 14 => exact unpack group_4_6.2.2.1.1
  | 15 => exact unpack group_1_4.2.2.2.2
  | 16 => exact unpack group_2_4.1.2.1
  | 17 => exact unpack group_2_4.2.1.2.1
  | 18 => exact unpack group_2_4.2.2.2.2
  | 19 => exact unpack group_4_4.2.1
  | 20 => exact unpack group_4_6.2.2.2.1
  | 21 => exact unpack group_4_4.2.2
  | n+22 => omega

theorem points_checked : ∀ i < 22, ∀ j < 22, point i j := by
  intro i hi
  match i with
  | 0 => exact certified_0
  | 1 => exact certified_1
  | 2 => exact certified_2
  | 3 => exact certified_3
  | 4 => exact certified_4
  | 5 => exact certified_5
  | 6 => exact certified_6
  | 7 => exact certified_7
  | 8 => exact certified_8
  | 9 => exact certified_9
  | 10 => exact certified_10
  | 11 => exact certified_11
  | 12 => exact certified_12
  | 13 => exact certified_13
  | 14 => exact certified_14
  | 15 => exact certified_15
  | 16 => exact certified_16
  | 17 => exact certified_17
  | 18 => exact certified_18
  | 19 => exact certified_19
  | 20 => exact certified_20
  | 21 => exact certified_21
  | n+22 => omega

end Gram979.EndpointQ
