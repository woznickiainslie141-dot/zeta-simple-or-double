/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the first 15 detector rows from chunk 28 and supplied indexed corollaries using the first two cases of the public RawOK proof.
-/
import Raw979.DetG

section Src_Distinct67_WPF_MomDetSound
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.Raw
theorem wordsA : ∀ i < 227, isJ (word i) = false →
    (i < 45 ∨ (191 ≤ i ∧ i < 227)) ∧ ((word i).length = 1 ∨ (word i).length = 2) ∧ ∀ l ∈ word i, l < 28 := by
  decide +kernel
private theorem letter_ok_any (l : ℕ) (hl : l < 28) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf l).kern = Kern.single n F ∧ MD.LetterOK (MD.ldOf MD.kq l) F := by
  by_cases h8 : l < 8
  · exact MD.letter_ok l h8
  · exact MD.letter_okJ l hl (Or.inr (by omega))
theorem lVal_eq (t i : ℕ) : lVal t i = ((MD.lQ t i : ℚ) : ℝ) := by
  unfold lVal ev MD.lQ
  push_cast
  ring
theorem detA_slice : DetSliceStd fun a => isJ a = false := by
  intro t ht i hi hA
  obtain ⟨hiA, hlen, hlt⟩ := wordsA i hi hA
  rw [lVal_eq, ← MD.detA_check ht hiA]
  show _ = Delta (tap t) (1 / 2) 1 (wkern (rawW.getD i []))
  have hlt' : ∀ l ∈ rawW.getD i [], l < 28 := hlt
  have hlen' : (rawW.getD i []).length = 1 ∨ (rawW.getD i []).length = 2 := hlen
  generalize rawW.getD i [] = w at hlt' hlen' ⊢
  match w, hlen', hlt' with
  | [a], _, hl =>
    obtain ⟨n, F, hk, hok⟩ := letter_ok_any a (hl a (List.mem_singleton_self a))
    rw [wkern_cons, wkern_nil, hk, MD.one_eq_single, MD.delta_eq_detQ hok MD.letterOK_E trivial]
    rfl
  | [a, b], _, hl =>
    obtain ⟨n1, F1, hk1, hok1⟩ := letter_ok_any a (hl a (by simp))
    obtain ⟨n2, F2, hk2, hok2⟩ := letter_ok_any b (hl b (by simp))
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, MD.delta_eq_detQ hok1 hok2 (MD.ldOf_noJ2 b)]
    rfl
def isJ3ok (w : List ℕ) : Bool :=
  match w with
  | [a, b, _] => decide (8 ≤ a ∧ a < 27 ∧ 8 ≤ b ∧ b < 27 ∧ B16.hm (a - 8) + 1 + (B16.hm (b - 8) + 1) ≤ 20)
  | _ => decide (w.length ≤ 2)
theorem wordsJ : ∀ i < 227, isJ (word i) = true →
    i < 191 ∧ isJ3ok (word i) = true ∧ ∀ l ∈ word i, l < 28 ∧ (l < 4 ∨ 8 ≤ l) := by
  decide +kernel
theorem detJ_slice : DetSliceStd fun a => isJ a = true := by
  intro t ht i hi hJ
  obtain ⟨hi191, h3, hlt⟩ := wordsJ i hi hJ
  rw [lVal_eq, ← MD.det_check ht hi191]
  show _ = Delta (tap t) (1 / 2) 1 (wkern (rawW.getD i []))
  have hlt' : ∀ l ∈ rawW.getD i [], l < 28 ∧ (l < 4 ∨ 8 ≤ l) := hlt
  have h3' : isJ3ok (rawW.getD i []) = true := h3
  generalize rawW.getD i [] = w at hlt' h3' ⊢
  match w, h3', hlt' with
  | [], _, _ =>
    rw [wkern_nil, ← Kern.mul_one' 1, MD.one_eq_single, MD.delta_eq_detQ MD.letterOK_E MD.letterOK_E trivial]
    rfl
  | [a], _, hl =>
    obtain ⟨ha1, ha2⟩ := hl a (List.mem_singleton_self a)
    obtain ⟨n, F, hk, hok⟩ := MD.letter_okJ a ha1 ha2
    rw [wkern_cons, wkern_nil, hk, MD.one_eq_single, MD.delta_eq_detQ hok MD.letterOK_E trivial]
    rfl
  | [a, b], _, hl =>
    obtain ⟨ha1, ha2⟩ := hl a (by simp)
    obtain ⟨hb1, hb2⟩ := hl b (by simp)
    obtain ⟨n1, F1, hk1, hok1⟩ := MD.letter_okJ a ha1 ha2
    obtain ⟨n2, F2, hk2, hok2⟩ := MD.letter_okJ b hb1 hb2
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, MD.delta_eq_detQ hok1 hok2 (MD.ldOf_noJ2 b)]
    rfl
  | [a, b, c], hok3, hl =>
    simp only [isJ3ok, decide_eq_true_eq] at hok3
    obtain ⟨ha1, ha2, hb1, hb2, hlen⟩ := hok3
    obtain ⟨hc1, hc2⟩ := hl c (by simp)
    obtain ⟨F12, hk12, hok12⟩ := MD.letter_okJ2 a b ha1 ha2 hb1 hb2 hlen
    obtain ⟨n3, F3, hk3, hok3'⟩ := MD.letter_okJ c hc1 hc2
    rw [wkern_cons, wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', ← mul_assoc, hk12, hk3,
      MD.delta_eq_detQ hok12 hok3' (MD.ldOf_noJ2 c)]
    rfl
  | _ :: _ :: _ :: _ :: _, h, _ => simp [isJ3ok] at h
theorem rawW_mk_meta :
    ∀ i < 227, (rawW.getD i []).length ≤ 2 ∧ ∀ l ∈ rawW.getD i [], l < 28 := by
  decide +kernel
def markedSpecs9Local : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
def mkSpec (k : ℕ) : ℕ × ℕ :=
  markedSpecs9Local.getD k (0, 0)
theorem chkMkZ_0 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 1 2) rawW (lTab.getD 6 []) = true := by decide +kernel
theorem chkMkZ_1 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 1 3) rawW (lTab.getD 7 []) = true := by decide +kernel
theorem chkMkZ_2 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 1 4) rawW (lTab.getD 8 []) = true := by decide +kernel
theorem chkMkZ_3 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 2 2) rawW (lTab.getD 9 []) = true := by decide +kernel
theorem chkMkZ_4 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 2 3) rawW (lTab.getD 10 []) = true := by decide +kernel
theorem chkMkZ_5 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 2 4) rawW (lTab.getD 11 []) = true := by decide +kernel
theorem chkMkZ_6 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 3 2) rawW (lTab.getD 12 []) = true := by decide +kernel
theorem chkMkZ_7 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 3 3) rawW (lTab.getD 13 []) = true := by decide +kernel
theorem chkMkZ_8 : MD.walkTab (fun w => MarkedMixed.detGWFastZ w 3 4) rawW (lTab.getD 14 []) = true := by decide +kernel
theorem chkMkZ_at {k i : ℕ} (hi : i < 227)
    (hw : MD.walkTab (fun w => MarkedMixed.detGWFastZ w (mkSpec k).1 (mkSpec k).2) rawW (lTab.getD (6 + k) []) = true) :
    MarkedMixed.detGW MD.kq (rawW.getD i []) (mkSpec k).1 (mkSpec k).2 = MD.lQ (6 + k) i := by
  have hi' : i < rawW.length := by rw [MD.rawW_len227]; exact hi
  obtain ⟨f, hf, htab⟩ := MD.walkTab_sound _ rawW (lTab.getD (6 + k) []) i hi' hw
  rw [MarkedMixed.detGW_eq_of_detGWFastZ hf, MD.fzEqTab_eq_lQ htab]
theorem chkMkZ_all (k : ℕ) (hk : k < 9) (i : ℕ) (hi : i < 227) :
    MarkedMixed.detGW MD.kq (rawW.getD i []) (mkSpec k).1 (mkSpec k).2 = MD.lQ (6 + k) i ∧ 1 ≤ (mkSpec k).1 := by
  interval_cases k
  · exact ⟨chkMkZ_at hi chkMkZ_0, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_1, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_2, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_3, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_4, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_5, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_6, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_7, by decide⟩
  · exact ⟨chkMkZ_at hi chkMkZ_8, by decide⟩
theorem basis30Spec_mk_eq (k : ℕ) (hk : k < 9) :
    MarkedGram.basis30Spec ⟨6 + k, by omega⟩ = .mk1 (mkSpec k).1 (mkSpec k).2 := by
  interval_cases k <;> rfl
theorem detMarked_slice : DetSliceMk := by
  intro k hk i hi
  obtain ⟨heq, hjpos⟩ := chkMkZ_all k hk i hi
  obtain ⟨hwlen, hwlt⟩ := rawW_mk_meta i hi
  rw [basis30Spec_mk_eq k hk]
  change lVal (6 + k) i = MarkedMixed.DeltaG (MarkedMixed.monoTapPoly (mkSpec k).1 (1 / 2))
    (Polynomial.X ^ (mkSpec k).2) (1 / 2) 1 (wkern (rawW.getD i []))
  rw [MarkedMixed.deltaG_mono_eq_detGW (rawW.getD i []) hwlen hwlt (mkSpec k).1 (mkSpec k).2 hjpos,
      heq, lVal_eq]


/-- The retained detector rows in the 22-coordinate model. -/
theorem det_first15 (t i : ℕ) (ht : t < 15) (hi : i < 227) :
    lVal t i = MarkedMixed.DeltaSpec (MarkedGram.basis30Spec ⟨t, by omega⟩)
      (1 / 2) 1 (wkern (word i)) :=
  by
    by_cases h6 : t < 6
    · have hsp : MarkedGram.basis30Spec ⟨t, by omega⟩ = .std (t + 1) :=
        basis30Spec_std_eq t h6
      rw [hsp]
      cases ha : isJ (word i)
      · exact detA_slice t h6 i hi ha
      · exact detJ_slice t h6 i hi ha
    · have hk : t - 6 < 9 := by omega
      have he : 6 + (t - 6) = t := by omega
      have hm := detMarked_slice (t - 6) hk i hi
      simpa only [he] using hm

theorem det_first15_fin (t : Fin 15) (i : Fin 227) :
    lVal t.val i.val = MarkedMixed.DeltaSpec
      (MarkedGram.basis30Spec ⟨t.val, Nat.lt_trans t.isLt (by decide : 15 < 30)⟩)
      (1 / 2) 1 (wkern (word i)) :=
  det_first15 t.val i.val t.isLt i.isLt

end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomDetSound
