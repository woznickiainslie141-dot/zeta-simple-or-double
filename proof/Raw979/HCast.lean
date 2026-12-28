import Raw979.HFormula
import Raw979.HAlgebra

/- Reinterpret the Init certificate in the real endpoint formula.
   At most one left mark and one right mark occur in these 22 rows. -/
noncomputable section
namespace Gram979.EndpointQ
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

private theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [choose, Nat.choose_succ_succ, ih]

private theorem fact_same : fact = Distinct67.MarkedGram.fact := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [fact, Distinct67.MarkedGram.fact, ih]

private theorem choose_same : choose = Distinct67.MarkedGram.choose := by
  funext n k
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [choose, Distinct67.MarkedGram.choose, ih]

private theorem qpow_same : qpow = Distinct67.MarkedGram.qpow := by
  funext z n
  induction n with
  | zero => rfl
  | succ n ih => simp only [qpow, Distinct67.MarkedGram.qpow, ih]

private theorem sumRange_same : sumRange = Distinct67.MarkedGram.sumRange := by
  funext n f
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, Distinct67.MarkedGram.sumRange, ih]

private theorem qdivNat_same : qdivNat = Distinct67.MarkedGram.qdivNat := rfl

private theorem B_left_same : B_left = Distinct67.MarkedGram.B_left := by
  funext a p q th
  unfold B_left Distinct67.MarkedGram.B_left
  simp only [sumRange_same, choose_same, qdivNat_same, fact_same, qpow_same]

private theorem B_A1_same : B_A1 = Distinct67.MarkedGram.B_A1 := by
  funext a b p q th
  unfold B_A1 Distinct67.MarkedGram.B_A1
  simp only [sumRange_same, choose_same, qdivNat_same, fact_same, qpow_same]

private theorem simplex_same : simplexVecPowND = Distinct67.MarkedGram.simplexVecPowND := by
  funext L p
  induction L generalizing p with
  | nil => rfl
  | cons e es ih =>
    simp only [simplexVecPowND, Distinct67.MarkedGram.simplexVecPowND, betaND, Distinct67.MarkedGram.betaND, fact_same, ih]

private theorem r1_same (r pa : ℕ) :
    r1Of (hSlot r) pa = Distinct67.MarkedGram.r1Of (Gram979.hSlot r) pa := by
  unfold hSlot Gram979.hSlot
  split <;> rfl

private theorem r2_same (s pb : ℕ) :
    r2Of (hSlot s) pb 0 = Distinct67.MarkedGram.r2Of (Gram979.hSlot s) pb 0 := by
  unfold hSlot Gram979.hSlot
  split <;> rfl

theorem integral_same (Ln : List ℕ) (r s pa pb p q : ℕ) :
    hIntegralQ Ln r s pa pb p q = Gram979.hIntegralQ Ln r s pa pb p q := by
  unfold hIntegralQ Gram979.hIntegralQ
  rw [r1_same, r2_same]
  cases u : Distinct67.MarkedGram.r1Of (Gram979.hSlot r) pa with
  | none => simp
  | some val =>
    rcases val with ⟨n₁,d₁,e₁⟩
    cases v : Distinct67.MarkedGram.r2Of (Gram979.hSlot s) pb 0 with
    | none => simp
    | some val =>
      rcases val with ⟨n₂,d₂,e₂⟩
      cases e₁ <;> cases e₂ <;> simp [simplex_same, B_left_same, B_A1_same]

private theorem cast_sum_map {α : Type} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]

private theorem sum_flat_map {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem cast_moment (r s pa pb p q : ℕ) :
    ((hMoment r s pa pb p q : ℚ) : ℝ) = Gram979.hMoment r s pa pb p q := by
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
    simp [hMoment, Gram979.hMoment, hConfigs, Gram979.hConfigs, hr, hs,
      integral_same, Gram979.hIntegral]

private theorem cast_bin (P : ℤ) (j : ℕ) :
    ((hBin P j : ℚ) : ℝ) = Gram979.hBin P j := by
  by_cases h : 0 ≤ P <;> simp [hBin, Gram979.hBin, h, choose_eq]

private theorem cast_residue (i j d E A B T K : ℕ) :
    ((hResidue i j d E A B T K : ℚ) : ℝ) = Gram979.hResidue i j d E A B T K := by
  simp only [hResidue, Gram979.hResidue]
  split <;> simp [cast_bin, fact_eq]

private theorem cast_weight (i j d k a t E h pa pb : ℕ) :
    ((hWeight i j d k a t E h pa pb : ℚ) : ℝ) = Gram979.hWeight i j d k a t E h pa pb := by
  simp [hWeight, Gram979.hWeight, hBranches, Gram979.hBranches, cast_residue]

private theorem cast_grid (i j d k a t p q r s h0 E h : ℕ) :
    ((hGrid i j d k a t p q r s h0 E h : ℚ) : ℝ) =
      Gram979.hGrid i j d k a t p q r s h0 E h := by
  unfold hGrid support Gram979.hGrid
  rw [sum_flat_map, cast_sum_map]
  apply congrArg List.sum
  refine List.map_congr_left fun pa _ => ?_
  rw [sum_flat_map, cast_sum_map]
  apply congrArg List.sum
  refine List.map_congr_left fun pb _ => ?_
  by_cases hw : hWeight i j d k a t E h pa pb = 0
  · have hz : Gram979.hWeight i j d k a t E h pa pb = 0 := by
      rw [← cast_weight, hw, Rat.cast_zero]
    simp [singleton, hw, hz]
  · simp [singleton, hw, cast_weight, cast_moment, fact_eq]

private theorem cast_inner (i j d k a t p q r s : ℕ) :
    ((hInner i j d k a t p q r s : ℚ) : ℝ) = Gram979.hInner i j d k a t p q r s := by
  unfold hInner Gram979.hInner
  rw [Rat.cast_add, cast_grid, cast_sum_map]
  congr 1
  apply congrArg List.sum
  refine List.map_congr_left fun h _ => ?_
  simp [cast_grid, fact_eq]

private theorem cast_scale (r s : ℕ) :
    ((hScale r s : ℚ) : ℝ) = Gram979.hScale r s := by
  simp [hScale, Gram979.hScale]

theorem cast_packet (i j d m n r s : ℕ) :
    ((hPacket i j d m n r s : ℚ) : ℝ) = Gram979.hPacket i j d m n r s := by
  simp [hPacket, Gram979.hPacket, cast_scale, cast_inner,
    hLeft, Gram979.hLeft, hRight, Gram979.hRight]

theorem cast_gram (i j m n r s : ℕ) :
    ((hGram i j m n r s : ℚ) : ℝ) = Gram979.hGram i j m n r s := by
  simp [hGram, Gram979.hGram, fact_eq, cast_packet]

end Gram979.EndpointQ
end
