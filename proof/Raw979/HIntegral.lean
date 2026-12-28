import Raw979.HFormula
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace Gram979
open Distinct67.MarkedGram Distinct67.MarkedMixed
open private boxInt_mono_eq from Low90.Core

private theorem hSlot_length (r : ℕ) : (hSlot r).length ≤ 2 := by
  unfold hSlot
  split <;> simp

private theorem hSlot_map (r : ℕ) :
    ((hSlot r).map fun e => (Polynomial.X : Polynomial ℝ) ^ e) =
      (if r = 0 then [] else [(Polynomial.X : Polynomial ℝ) ^ (r-1)]) := by
  unfold hSlot
  split <;> rfl

theorem hIntegral_eq (Ln : List ℕ) (r s pa pb p q : ℕ) :
    boxInt (Ln.map fun e => (Polynomial.X : Polynomial ℝ) ^ e)
      (if r = 0 then [] else [(Polynomial.X : Polynomial ℝ) ^ (r-1)])
      (if s = 0 then [] else [(Polynomial.X : Polynomial ℝ) ^ (s-1)])
      (fun a0 b1 _ σ₁ σ₂ => a0 ^ pa * b1 ^ pb * I_mono p q σ₁ σ₂) =
    hIntegral Ln r s pa pb p q := by
  have h := boxInt_mono_eq Ln (hSlot r) (hSlot s)
    (hSlot_length r) (hSlot_length s) pa pb 0 p q
  simp only [hSlot_map, pow_zero, mul_one] at h
  rw [h, hIntegral, hIntegralQ]
  cases u : r1Of (hSlot r) pa with
  | none => simp
  | some val =>
    rcases val with ⟨n₁,d₁,e₁⟩
    cases v : r2Of (hSlot s) pb 0 with
    | none => simp
    | some val =>
      rcases val with ⟨n₂,d₂,e₂⟩
      cases e₁ <;> cases e₂ <;> simp

end Gram979
end
