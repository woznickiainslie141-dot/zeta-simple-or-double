import Finite979.Lift
import Raw979.Base
import Identity979.Words

namespace Finite979.Transport
noncomputable section
open Distinct67 Distinct67.WPF

def rawK (i : ℕ) : Kern := Raw.wkern (Raw.word i)

theorem rawK_regular (i : ℕ) : (rawK i).Regular := Raw.wkern_regular _

theorem regular_linear (r : Row) : (linearA r rawK).Regular := by
  induction r with
  | nil =>
    rw [linearA_nil]
    exact Kern.regular_zero
  | cons p r ih =>
    rw [linearA_cons]
    exact (Kern.Regular.smul _ (rawK_regular _)).add ih

theorem linear_map (F : Kern → ℝ) (r : Row) (h0 : F 0 = 0)
    (hadd : ∀ {x y : Kern}, x.Regular → y.Regular → F (x + y) = F x + F y)
    (hsmul : ∀ c : ℝ, ∀ x : Kern, F (c • x) = c * F x) :
    F (linearA r rawK) = linear r (fun i => F (rawK i)) := by
  induction r with
  | nil => rw [linearA_nil, linear_nil, h0]
  | cons p r ih =>
    rw [linearA_cons, linear_cons, hadd (Kern.Regular.smul _ (rawK_regular _)) (regular_linear _),
      hsmul, ih]

theorem pairing_linear (r : Row) (K : Kern) (hK : K.Regular) :
    pairing (linearA r rawK) K = linear r (fun i => pairing (rawK i) K) :=
  linear_map (fun A => pairing A K) r (pairing_zero_left _)
    (fun ha hb => pairing_add_left ha hb hK) (fun c A => pairing_smul_left c A K)

theorem linear_congr (r : Row) {f g : ℕ → ℝ} (h : ∀ p ∈ r, f p.2 = g p.2) :
    linear r f = linear r g := by
  induction r with
  | nil => simp
  | cons p r ih =>
    rw [linear_cons, linear_cons p r g, h p (by simp),
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem pairing_rawK (h : Raw.PairSlice (fun _ _ => True)) (i j : ℕ)
    (hi : i < 227) (hj : j < 227) :
    pairing (rawK i) (rawK j) = Raw.oVal (min i j) (max i j) := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
    exact (h i j hij hj trivial).symm
  · rw [min_eq_right hji, max_eq_left hji, pairing_comm]
    exact (h j i hji hi trivial).symm

theorem pairing_rows (h : Raw.PairSlice (fun _ _ => True)) (a b : Fin 70) :
    pairing (linearA (row a) rawK) (linearA (row b) rawK) = O.real 70 a b := by
  rw [pairing_linear _ _ (regular_linear _), O_eq]
  refine linear_congr _ fun p hp => ?_
  rw [pairing_comm, pairing_linear _ _ (rawK_regular _)]
  refine linear_congr _ fun q hq => ?_
  rw [pairing_comm]
  exact pairing_rawK h _ _ (row_bound a p hp) (row_bound b q hq)

def First15 : Prop :=
  ∀ (t i : ℕ) (ht : t < 15) (_ : i < 227),
    Raw.lVal t i = MarkedMixed.DeltaSpec (MarkedGram.basis30Spec ⟨t, by omega⟩)
      (1/2) 1 (Raw.wkern (Raw.word i))

theorem delta_rows (h : First15) (t : Fin 15) (a : Fin 70) :
    (invScale t.val : ℝ) *
      MarkedMixed.DeltaSpec (MarkedGram.basis30Spec (Fin.castLE (by decide) t))
        (1/2) 1 (linearA (row a) rawK) = B.real 22 70 (Fin.castLE (by decide) t) a := by
  rw [B_eq]
  refine congrArg (fun x : ℝ => (invScale t.val : ℝ) * x) ?_
  let m : Fin 30 := Fin.castLE (by decide) t
  let d := MarkedGram.basis30Spec m
  have hs : MarkedGram.specValid d := MarkedGram.basis30Spec_valid m
  rw [linear_map (MarkedMixed.DeltaSpec d (1/2) 1) _ (DeltaSpec_zero_kern _ _ _)
    (DeltaSpec_add_kern hs (by norm_num : (0 : ℝ) < 1/2) one_pos) (DeltaSpec_smul_kern _ _ _)]
  refine linear_congr _ fun p hp => ?_
  exact (h t.val p.2 t.isLt (row_bound a p hp)).symm

end
end Finite979.Transport

namespace Finite979.Cert
noncomputable section
open Distinct67 Distinct67.WPF

def SingleLift : Prop :=
  ∀ i : Fin 17, lpKern L (single i.val) =
    Transport.singleEval (fun j => (Raw.letterOf j).kern) (Transport.singleRow i.val)

theorem poly_lift (h : SingleLift) (a : Fin 70) :
    lpKern L (poly a) = Transport.linearA (Transport.row a) Transport.rawK := by
  obtain ⟨h1, h2, _⟩ := short_word a
  rw [poly, lpKern_mul, h ⟨(chosen a).1, h1⟩, h ⟨(chosen a).2, h2⟩]
  exact Transport.product_eq (fun j => (Raw.letterOf j).kern) a

theorem ordinary_eq_of_raw (hs : SingleLift) (h : Raw.PairSlice (fun _ _ => True)) (a b : Fin 70) :
    ordinary 1 a b = O.real 70 a b := by
  rw [ordinary, Matrix.of_apply, Kern.dilate_one, Kern.dilate_one, poly_lift hs, poly_lift hs]
  exact Transport.pairing_rows h a b

theorem mixed_eq_of_raw (hs : SingleLift) (h : Transport.First15)
    (t : Fin 15) (a : Fin 70) :
    (Transport.invScale t.val : ℝ) *
      MarkedMixed.DeltaSpec (MarkedGram.basis30Spec (Fin.castLE (by decide) t))
        (1/2) 1 (lpKern L (poly a)) = B.real 22 70 (Fin.castLE (by decide) t) a := by
  rw [poly_lift hs]
  exact Transport.delta_rows h t a

end
end Finite979.Cert
