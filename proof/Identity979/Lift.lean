import Identity979.Tents
import Identity979.Words
import Raw979.Base
import Finite979.Lift

namespace Finite979.Cert
noncomputable section
open Distinct67 Distinct67.WPF Finite979.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def rawK (j : ℕ) := (Raw.letterOf j).kern
def hK (n k : ℕ) := (hatLetter n k).kern

theorem hat9_K :
    (1/20 : ℝ) • hK 20 9 = singleEval rawK hat9 := by
  have hh (k : ℕ) (hk : k < 9) : letter rawK (9+k) = hK 20 k := by
    unfold letter rawK Raw.letterOf
    rw [ite_eq_right (by omega : 9+k ≠ 0)]
    simp only [B16.L16, Nat.mod_eq_of_lt (show 9+k-1 < 28 by omega),
        ite_eq_right (by omega : ¬ 9+k-1 < 8), ite_eq_left (by omega : 9+k-1 < 27),
        show 9+k-1-8 = k by omega, B16.hm, ite_eq_left hk]
    rfl
  simp only [hat9, singleEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hr (j : ℕ) (hj : 9 ≤ j ∧ j ≤ 17) : letter rawK j = hK 20 (j-9) := by
    simpa only [Nat.add_sub_of_le hj.1] using hh (j-9) (by omega)
  rw [show letter rawK 1 = letterY.kern by rfl, show letter rawK 2 = letterX.kern by rfl,
    hr 9 (by decide), hr 10 (by decide), hr 11 (by decide), hr 12 (by decide), hr 13 (by decide),
    hr 14 (by decide), hr 15 (by decide), hr 16 (by decide), hr 17 (by decide)]
  apply Kern.ext
  funext r u
  by_cases he : r = 1
  · subst r
    norm_num [Kern.smul_f, Kern.add_f, hK, hatLetter, letterY, letterX, Letter.kern, Kern.single]
    linarith only [raw_nine (u 0)]
  · simp [hK, hatLetter, letterY, letterX, Letter.kern, Kern.single, he]

theorem fine_K {k : ℕ} (hk : k < 20) :
    singleEval rawK (fine k) = (1/20 : ℝ) • hK 20 k := by
  by_cases he : k=9
  · subst k
    simpa [fine] using hat9_K.symm
  have il : letter rawK (if k < 9 then 9+k else 8+k) = hK 20 k := by
    by_cases h : k < 9
    · simp only [ite_eq_left h, letter, ite_eq_right (by omega : ¬ 9+k = 0), rawK, Raw.letterOf,
        B16.L16, Nat.mod_eq_of_lt (show 9+k-1 < 28 by omega),
        ite_eq_right (by omega : ¬ 9+k-1 < 8), ite_eq_left (by omega : 9+k-1 < 27),
        show 9+k-1-8 = k by omega, B16.hm, hK]
    · simp only [ite_eq_right h, letter, ite_eq_right (by omega : ¬ 8+k = 0), rawK, Raw.letterOf,
        B16.L16, Nat.mod_eq_of_lt (show 8+k-1 < 28 by omega),
        ite_eq_right (by omega : ¬ 8+k-1 < 8), ite_eq_left (by omega : 8+k-1 < 27),
        B16.hm, ite_eq_right (by omega : ¬ 8+k-1-8 < 9), show 8+k-1-8+1=k by omega, hK]
  simp only [fine, he, ↓reduceIte, singleEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, il, add_zero, Int.cast_one]

theorem single_append (r s : Transport.Row) :
    singleEval rawK (r ++ s) = singleEval rawK r + singleEval rawK s := by
  simp [singleEval]

theorem single_twice (r : Transport.Row) :
    singleEval rawK (r.map fun p => (2*p.1, p.2)) = (2 : ℝ) • singleEval rawK r := by
  induction r with
  | nil => simp [singleEval]
  | cons p r ih =>
    rw [List.map_cons, singleEval_cons, singleEval_cons, ih, smul_add, smul_smul]
    simp only [Int.cast_mul, Int.cast_ofNat]
    rw [mul_div_assoc]

theorem coarse_K (m : ℕ) (hm : m < 10) :
    (1/10 : ℝ) • hK 10 m = singleEval rawK (singleRow (7+m)) := by
  simp only [singleRow, ite_eq_right (show ¬ 7+m < 7 by omega), Nat.add_sub_cancel_left,
    single_append, single_twice, fine_K (show 2*m < 20 by omega),
    fine_K (show 2*m+1 < 20 by omega)]
  have h :
      singleEval rawK (if m=0 then [] else fine (2*m-1)) =
      if m=0 then 0 else (1/20 : ℝ) • hK 20 (2*m-1) := by
    split
    · simp [singleEval]
    · exact fine_K (by omega)
  rw [h]
  apply Kern.ext
  funext r u
  by_cases hr : r = 1
  · subst r
    have hs := hat_split m (u 0)
    by_cases h0 : m=0 <;>
      simp only [h0, ↓reduceIte, Kern.smul_f, Kern.add_f, Kern.zero_f, hK, hatLetter,
        Letter.kern, Kern.single] at hs ⊢ <;> norm_num at hs ⊢ <;> linarith
  · split <;> simp [hK, hatLetter, Letter.kern, Kern.single, hr]

theorem lift_single (i : Fin 17) :
    lpKern L (single i.val) =
      Transport.singleEval (fun j => (Raw.letterOf j).kern) (Transport.singleRow i.val) := by
  change _ = singleEval rawK _
  by_cases hi : i.val < 7
  · have hw (j : ℕ) : singleEval rawK [(20,j)] = letter rawK j := by
      norm_num [singleEval]
    have ha (n : ℕ) (hn : n < 7) :
        lpKern L (single n) = singleEval rawK (singleRow n) := by
      simp only [singleRow, hn, ↓reduceIte, hw]
      interval_cases n <;> norm_num [single, lpKern, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      all_goals rfl
    exact ha i.val hi
  have hk : 7+(i.val-7) = i.val := by omega
  rw [← hk, ← coarse_K _ (by omega)]
  simp only [single, ite_eq_right (by omega : ¬ 7+(i.val-7) = 0),
    ite_eq_right (by omega : ¬ 7+(i.val-7) < 7), lpKern, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, ← Algebra.smul_def]
  simp only [index, L, Nat.mod_eq_of_lt (show 7+(i.val-7) < 17 by omega),
    ite_eq_right (show ¬ 7+(i.val-7) < 7 by omega), Nat.add_sub_cancel_left, hK]

end
end Finite979.Cert
