/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the AJ checks from chunk 27. Replaced two same-class rectangular checks by Lean proofs via their J flags.
-/
import Raw979.AJ

section Src_Distinct67_WPF_MomASChk1
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk1_0 : ∀ i, i < 3 → ∀ j, j < 227 → i ≤ j → pairChk i j = true := by decide +kernel
private theorem ajChk1_1 : ∀ i, i < 3 → ∀ j, j < 227 → i + 3 ≤ j → pairChk (i + 3) j = true := by decide +kernel
private theorem ajChk1_2 : ∀ i, i < 3 → ∀ j, j < 227 → i + 6 ≤ j → pairChk (i + 6) j = true := by decide +kernel
private theorem ajChk1_3 : ∀ i, i < 3 → ∀ j, j < 227 → i + 9 ≤ j → pairChk (i + 9) j = true := by decide +kernel
private theorem ajChk1_4 : ∀ i, i < 3 → ∀ j, j < 227 → i + 12 ≤ j → pairChk (i + 12) j = true := by decide +kernel
theorem ajChk1 : ∀ i, i < 15 → ∀ j, j < 227 → i ≤ j → pairChk i j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk1_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk1_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 3 = i by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk1_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 6 = i by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk1_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 9 = i by omega] at h
  · have h := ajChk1_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 12 = i by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk1
section Src_Distinct67_WPF_MomASChk2
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk2_0 : ∀ i, i < 3 → ∀ j, j < 227 → i + 15 ≤ j → pairChk (i + 15) j = true := by decide +kernel
private theorem ajChk2_1 : ∀ i, i < 3 → ∀ j, j < 227 → i + 18 ≤ j → pairChk (i + 18) j = true := by decide +kernel
private theorem ajChk2_2 : ∀ i, i < 3 → ∀ j, j < 227 → i + 21 ≤ j → pairChk (i + 21) j = true := by decide +kernel
private theorem ajChk2_3 : ∀ i, i < 3 → ∀ j, j < 227 → i + 24 ≤ j → pairChk (i + 24) j = true := by decide +kernel
private theorem ajChk2_4 : ∀ i, i < 3 → ∀ j, j < 227 → i + 27 ≤ j → pairChk (i + 27) j = true := by decide +kernel
theorem ajChk2 : ∀ i, i < 15 → ∀ j, j < 227 → i + 15 ≤ j → pairChk (i + 15) j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk2_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk2_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 18 = i + 15 by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk2_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 21 = i + 15 by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk2_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 24 = i + 15 by omega] at h
  · have h := ajChk2_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 27 = i + 15 by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk2
section Src_Distinct67_WPF_MomASChk3
namespace Distinct67.WPF.MA
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem ajChk3_0 : ∀ i, i < 3 → ∀ j, j < 227 → i + 30 ≤ j → pairChk (i + 30) j = true := by decide +kernel
private theorem ajChk3_1 : ∀ i, i < 3 → ∀ j, j < 227 → i + 33 ≤ j → pairChk (i + 33) j = true := by decide +kernel
private theorem ajChk3_2 : ∀ i, i < 3 → ∀ j, j < 227 → i + 36 ≤ j → pairChk (i + 36) j = true := by decide +kernel
private theorem ajChk3_3 : ∀ i, i < 3 → ∀ j, j < 227 → i + 39 ≤ j → pairChk (i + 39) j = true := by decide +kernel
private theorem ajChk3_4 : ∀ i, i < 3 → ∀ j, j < 227 → i + 42 ≤ j → pairChk (i + 42) j = true := by decide +kernel
theorem ajChk3 : ∀ i, i < 15 → ∀ j, j < 227 → i + 30 ≤ j → pairChk (i + 30) j = true := by
  intro i hi j hj hij
  by_cases h0 : i < 3
  · exact ajChk3_0 i h0 j hj hij
  by_cases h1 : i < 6
  · have h := ajChk3_1 (i - 3) (by omega) j hj (by omega); rwa [show i - 3 + 33 = i + 30 by omega] at h
  by_cases h2 : i < 9
  · have h := ajChk3_2 (i - 6) (by omega) j hj (by omega); rwa [show i - 6 + 36 = i + 30 by omega] at h
  by_cases h3 : i < 12
  · have h := ajChk3_3 (i - 9) (by omega) j hj (by omega); rwa [show i - 9 + 39 = i + 30 by omega] at h
  · have h := ajChk3_4 (i - 12) (by omega) j hj (by omega); rwa [show i - 12 + 42 = i + 30 by omega] at h
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk3
section Src_Distinct67_WPF_MomASChk4
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MA
private theorem ajWordMiddle : ∀ i < 146,
    Raw.isJ (lgetW Raw.rawW (i + 45)) = true := by decide +kernel
private theorem ajChk4_base : ∀ i, i < 146 → ∀ j, j < 191 → i + 45 ≤ j → pairChk (i + 45) j = true := by
  intro i hi j hj hij
  have h := ajWordMiddle (j - 45) (by omega)
  rw [Nat.sub_add_cancel (by omega : 45 ≤ j)] at h
  unfold pairChk
  rw [ajWordMiddle i hi, h] <;> rfl
private theorem ajChk4_w0 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (191 + d) = true := by decide +kernel
private theorem ajChk4_w1 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (194 + d) = true := by decide +kernel
private theorem ajChk4_w2 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (197 + d) = true := by decide +kernel
private theorem ajChk4_w3 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (200 + d) = true := by decide +kernel
private theorem ajChk4_w4 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (203 + d) = true := by decide +kernel
private theorem ajChk4_w5 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (206 + d) = true := by decide +kernel
private theorem ajChk4_w6 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (209 + d) = true := by decide +kernel
private theorem ajChk4_w7 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (212 + d) = true := by decide +kernel
private theorem ajChk4_w8 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (215 + d) = true := by decide +kernel
private theorem ajChk4_w9 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (218 + d) = true := by decide +kernel
private theorem ajChk4_w10 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (221 + d) = true := by decide +kernel
private theorem ajChk4_w11 : ∀ i, i < 146 → ∀ d, d < 3 → pairChk (i + 45) (224 + d) = true := by decide +kernel
theorem ajChk4 : ∀ i, i < 146 → ∀ j, j < 227 → i + 45 ≤ j → pairChk (i + 45) j = true := by
  intro i hi j hj hij
  by_cases hbase : j < 191
  · exact ajChk4_base i hi j hbase hij
  by_cases hw0 : j < 194
  · have h := ajChk4_w0 i hi (j - 191) (by omega); rwa [show 191 + (j - 191) = j by omega] at h
  by_cases hw1 : j < 197
  · have h := ajChk4_w1 i hi (j - 194) (by omega); rwa [show 194 + (j - 194) = j by omega] at h
  by_cases hw2 : j < 200
  · have h := ajChk4_w2 i hi (j - 197) (by omega); rwa [show 197 + (j - 197) = j by omega] at h
  by_cases hw3 : j < 203
  · have h := ajChk4_w3 i hi (j - 200) (by omega); rwa [show 200 + (j - 200) = j by omega] at h
  by_cases hw4 : j < 206
  · have h := ajChk4_w4 i hi (j - 203) (by omega); rwa [show 203 + (j - 203) = j by omega] at h
  by_cases hw5 : j < 209
  · have h := ajChk4_w5 i hi (j - 206) (by omega); rwa [show 206 + (j - 206) = j by omega] at h
  by_cases hw6 : j < 212
  · have h := ajChk4_w6 i hi (j - 209) (by omega); rwa [show 209 + (j - 209) = j by omega] at h
  by_cases hw7 : j < 215
  · have h := ajChk4_w7 i hi (j - 212) (by omega); rwa [show 212 + (j - 212) = j by omega] at h
  by_cases hw8 : j < 218
  · have h := ajChk4_w8 i hi (j - 215) (by omega); rwa [show 215 + (j - 215) = j by omega] at h
  by_cases hw9 : j < 221
  · have h := ajChk4_w9 i hi (j - 218) (by omega); rwa [show 218 + (j - 218) = j by omega] at h
  by_cases hw10 : j < 224
  · have h := ajChk4_w10 i hi (j - 221) (by omega); rwa [show 221 + (j - 221) = j by omega] at h
  · have h := ajChk4_w11 i hi (j - 224) (by omega); rwa [show 224 + (j - 224) = j by omega] at h
private theorem ajWordTail : ∀ i < 36,
    Raw.isJ (lgetW Raw.rawW (i + 191)) = false := by decide +kernel
private theorem ajChk5 : ∀ i, i < 36 → ∀ j, j < 227 → i + 191 ≤ j → pairChk (i + 191) j = true := by
  intro i hi j hj hij
  have h := ajWordTail (j - 191) (by omega)
  rw [Nat.sub_add_cancel (by omega : 191 ≤ j)] at h
  unfold pairChk
  rw [ajWordTail i hi, h] <;> rfl
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk4
section Src_Distinct67_WPF_MomASChk
namespace Distinct67.WPF.MA
theorem ajChk : ∀ i, i < 227 → ∀ j, j < 227 → i ≤ j → pairChk i j = true := by
  intro i hi j hj hij
  by_cases h1 : i < 15
  · exact ajChk1 i h1 j hj (by omega)
  by_cases h2 : i < 30
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 15 := ⟨i - 15, by omega⟩
    exact ajChk2 k (by omega) j hj hij
  by_cases h3 : i < 45
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 30 := ⟨i - 30, by omega⟩
    exact ajChk3 k (by omega) j hj hij
  by_cases h4 : i < 191
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 45 := ⟨i - 45, by omega⟩
    exact ajChk4 k (by omega) j hj hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 191 := ⟨i - 191, by omega⟩
    exact ajChk5 k (by omega) j hj hij
end Distinct67.WPF.MA
end Src_Distinct67_WPF_MomASChk
section Src_Distinct67_WPF_MomASound
namespace Distinct67.WPF.Raw
theorem aj_slice : PairSlice fun a b => isJ a ≠ isJ b := by
  intro i j hij hj hP
  exact MA.pairChk_sound i j (MA.ajChk i (by omega) j hj hij) hP
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomASound
