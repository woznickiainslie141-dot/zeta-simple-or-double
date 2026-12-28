/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the AA pairing lemmas from chunk 27.
-/
import Raw979.AJChecks

section Src_Distinct67_WPF_MomAASInt
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod)
theorem split0 {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ x in Set.Ici (0 : ℝ), ∫ y in Set.Ici (0 : Fin n → ℝ), F (Fin.cons x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove, Pi.le_def, Fin.forall_fin_succ]
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod, setIntegral_prod (fun z => F (e.symm z)) hint]
  have he : ∀ x y, e.symm (x, y) = Fin.cons x y := fun x y => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  simp only [he]
theorem splitLast {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.snoc y x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he : ∀ x y, e.symm (x, y) = Fin.snoc y x := fun x y => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h
      refine ⟨by simpa using h (Fin.last n), fun i => by simpa using h (Fin.castSucc i)⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h1
      · simpa using h2 j
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]
theorem splitAt {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ x in Set.Ici (0 : ℝ), ∫ y in Set.Ici (0 : Fin n → ℝ), F (Fin.insertNth i x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : ∀ x y, e.symm (x, y) = Fin.insertNth i x y := fun x y => rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    rw [Fin.forall_iff_succAbove i]
    simp
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod, setIntegral_prod (fun z => F (e.symm z)) hint]
  simp only [he]
theorem splitAt' {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (hF : IntegrableOn F (Set.Ici 0)) :
    ∫ t in Set.Ici (0 : Fin (n + 1) → ℝ), F t =
      ∫ y in Set.Ici (0 : Fin n → ℝ), ∫ x in Set.Ici (0 : ℝ), F (Fin.insertNth i x y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : ∀ x y, e.symm (x, y) = Fin.insertNth i x y := fun x y => rfl
  have hpre : e.symm ⁻¹' (Set.Ici (0 : Fin (n + 1) → ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, he, Set.mem_Ici, Set.mem_prod, Pi.le_def, Pi.zero_apply]
    rw [Fin.forall_iff_succAbove i]
    simp
  have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (Set.Ici 0)
  rw [← h1, hpre]
  have hint : IntegrableOn (F ∘ e.symm) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : Fin n → ℝ)) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm (fun z => F (e.symm z)) hint]
  simp only [he]
theorem integrableOn_box {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C R : ℝ}
    (hbd : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ R) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, x i ≤ R) : IntegrableOn G (Set.Ici 0) := by
  have h := integrableOn_Ici_of_bdd (G := (Set.Ici (0 : Fin n → ℝ)).indicator G) (C := C) (R := R)
    ((hG.indicator measurableSet_Ici).aestronglyMeasurable)
    (fun x hx => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := fun i => (hx i).1
      rw [Set.indicator_of_mem hx0]
      exact hbd x hx)
    (fun x hx i => by
      have hx0 : x ∈ Set.Ici (0 : Fin n → ℝ) := by
        by_contra h
        exact hx (Set.indicator_of_notMem h G)
      rw [Set.indicator_of_mem hx0] at hx
      exact ⟨hx0 i, hsupp x hx0 hx i⟩)
  exact h.congr_fun (fun x hx => Set.indicator_of_mem hx G) measurableSet_Ici
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem abs_ind_le (p : Prop) [Decidable p] : |ind p| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg p)]; exact ind_le_one p
theorem measurable_ind_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x ≤ g x) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const
theorem measurable_ind_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ind (f x < g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const
theorem int_ind_le (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t ≤ L) = (Set.Iic L).indicator f t := fun t => by
    unfold ind; by_cases ht : t ≤ L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hL]
theorem int_ind_lt (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = ∫ t in (0 : ℝ)..L, f t := by
  have h : ∀ t, f t * ind (t < L) = (Set.Iio L).indicator f t := fun t => by
    unfold ind; by_cases ht : t < L <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ici_inter_Iio, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hL]
theorem int_ind_neg (f : ℝ → ℝ) {L : ℝ} (hL : L < 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t ≤ L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t ≤ L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]
theorem int_ind_nonpos (f : ℝ → ℝ) {L : ℝ} (hL : L ≤ 0) :
    ∫ t in Set.Ici (0 : ℝ), f t * ind (t < L) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : ¬ t < L := by simp only [Set.mem_Ici] at ht; linarith
  simp [ind, this]
theorem beta_int (b : ℕ) : ∀ (a : ℕ) {θ : ℝ}, 0 ≤ θ →
    ∫ x in (0 : ℝ)..θ, x ^ a * (θ - x) ^ b =
      (a.factorial : ℝ) * b.factorial * θ ^ (a + b + 1) / (a + b + 1).factorial := by
  induction b with
  | zero =>
    intro a θ _
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    intro a θ hθ
    have h1 : ∀ x : ℝ, x ^ a * (θ - x) ^ (b + 1) = θ * (x ^ a * (θ - x) ^ b) - x ^ (a + 1) * (θ - x) ^ b :=
      fun x => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih a hθ, ih (a + 1) hθ]
    · rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, show a + b + 1 = a + (b + 1) by ring]
      rw [Nat.factorial_succ (a + (b + 1)), Nat.factorial_succ a, Nat.factorial_succ b]
      have e1 : a + (b + 1) = (a + b) + 1 := by ring
      rw [e1, Nat.factorial_succ (a + b)]
      push_cast
      have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (b.factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((a + b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul θ
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
def nw : ℕ → ℝ → ℝ
  | 0, t => ind (t ≤ 1)
  | e + 1, t => t ^ e / (e.factorial : ℝ)
def sv (E : ℕ) (t : ℝ) : ℝ := if E = 0 then 0 else t
theorem sv_nonneg (E : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sv E t := by unfold sv; split_ifs <;> linarith
theorem measurable_nw (E : ℕ) : Measurable (nw E) := by
  cases E with
  | zero => exact measurable_ind_le measurable_id measurable_const
  | succ e =>
    show Measurable fun t : ℝ => t ^ e / (e.factorial : ℝ)
    exact Continuous.measurable (by fun_prop)
theorem measurable_sv (E : ℕ) : Measurable (sv E) := by
  unfold sv
  split_ifs
  · exact measurable_const
  · exact measurable_id
theorem abs_nw_le (E : ℕ) {t B : ℝ} (hB : 1 ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ B) : |nw E t| ≤ B ^ E := by
  cases E with
  | zero => simpa [nw] using abs_ind_le (t ≤ 1)
  | succ e =>
    simp only [nw]
    rw [abs_div, abs_of_nonneg (pow_nonneg ht0 e), Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ e.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero e)
    calc t ^ e / (e.factorial : ℝ) ≤ t ^ e := div_le_self (pow_nonneg ht0 e) h1
      _ ≤ B ^ e := pow_le_pow_left₀ ht0 ht e
      _ ≤ B ^ (e + 1) := pow_le_pow_right₀ hB (Nat.le_succ e)
theorem nw_zero_supp {t : ℝ} (h : nw 0 t ≠ 0) : t ≤ 1 := by
  by_contra h'
  exact h (by simp [nw, ind, h'])
theorem integrableOn_nw {n : ℕ} (E : Fin n → ℕ) {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) {C B : ℝ} (hB : 1 ≤ B)
    (hC : ∀ x, (∀ i, 0 ≤ x i) → |G x| ≤ C)
    (hsupp : ∀ x, (∀ i, 0 ≤ x i) → G x ≠ 0 → ∀ i, E i ≠ 0 → x i ≤ B) :
    IntegrableOn (fun x => (∏ i, nw (E i) (x i)) * G x) (Set.Ici 0) := by
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ =>
    (measurable_nw (E i)).comp (measurable_pi_apply i)).mul hG) (C := (∏ i, B ^ (E i)) * C) (R := B)
    (fun x hx => ?_) (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _)
      fun i _ => abs_nw_le (E i) hB (hx i).1 (hx i).2) (hC x fun i => (hx i).1) (abs_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (by linarith) _)
  · have hG0 : G x ≠ 0 := right_ne_zero_of_mul hne
    have hP : (∏ i, nw (E i) (x i)) ≠ 0 := left_ne_zero_of_mul hne
    by_cases hE : E i = 0
    · have h1 : nw (E i) (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ _)
      rw [hE] at h1
      exact (nw_zero_supp h1).trans hB
    · exact hsupp x hx hG0 i hE
theorem int_nw_le (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t ≤ L) = if 0 ≤ L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 ≤ L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 ≤ L
    · rw [if_pos hL, int_ind_le _ hL, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_neg _ (lt_of_not_ge hL)]
theorem int_nw_lt (E : ℕ) (L : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), nw E t * ind (sv E t < L) = if 0 < L then L ^ E / (E.factorial : ℝ) else 0 := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hL : 0 < L
    · simp only [ind, hL, if_true, mul_one]
      have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
      simp only [one_mul] at this
      rw [show (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) = fun t => ind (t ≤ 1) from rfl, this]
      simp
    · simp [ind, hL]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    by_cases hL : 0 < L
    · rw [if_pos hL, int_ind_lt _ hL.le, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have h2 : (e.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg hL, int_ind_nonpos _ (le_of_not_gt hL)]
def rel (st : Bool) (a b : ℝ) : ℝ := if st then ind (a < b) else ind (a ≤ b)
theorem measurable_rel (st : Bool) {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => rel st (f x) (g x) := by
  cases st
  · exact measurable_ind_le hf hg
  · exact measurable_ind_lt hf hg
theorem abs_rel_le (st : Bool) (a b : ℝ) : |rel st a b| ≤ 1 := by
  cases st
  · exact abs_ind_le _
  · exact abs_ind_le _
def rgI (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) (t : Fin 4 → ℝ) : ℝ :=
  (∏ k, nw (E k) (t k)) * (rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))
def RG (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : ℝ := ∫ t in Set.Ici (0 : Fin 4 → ℝ), rgI θ st E t
theorem sv_le_self (E : ℕ) {t : ℝ} (ht : 0 ≤ t) : sv E t ≤ t := by unfold sv; split_ifs <;> linarith
theorem sv_of_ne {E : ℕ} (h : E ≠ 0) (t : ℝ) : sv E t = t := by simp [sv, h]
theorem rgI_integrable (θ : ℝ) (st : Bool) (E : Fin 4 → ℕ) : IntegrableOn (rgI θ st E) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => rel st (sv (E 1) (t 1)) (sv (E 0) (t 0)) *
    ind (sv (E 2) (t 2) ≤ θ - sv (E 0) (t 0)) * ind (sv (E 3) (t 3) ≤ θ - sv (E 0) (t 0)))
    (((measurable_rel st (hm 1) (hm 0)).mul (measurable_ind_le (hm 2) (measurable_const.sub (hm 0)))).mul
      (measurable_ind_le (hm 3) (measurable_const.sub (hm 0)))) (C := 1) (B := max 1 θ) (le_max_left _ _)
    (fun x _ => ?_) (fun x hx hne i hi => ?_)
  · rw [abs_mul, abs_mul]
    have ha := abs_rel_le st (sv (E 1) (x 1)) (sv (E 0) (x 0))
    have hb := abs_ind_le (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0))
    have hc := abs_ind_le (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0))
    have := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one) hc (abs_nonneg _) (by norm_num)
    simpa using this
  · have h1 : rel st (sv (E 1) (x 1)) (sv (E 0) (x 0)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : ind (sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h3 : ind (sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0)) ≠ 0 := right_ne_zero_of_mul hne
    have g1 : sv (E 1) (x 1) ≤ sv (E 0) (x 0) := by
      cases st
      · by_contra h; exact h1 (by simp [rel, ind, h])
      · by_contra h
        have h' : ¬ sv (E 1) (x 1) < sv (E 0) (x 0) := fun h' => h h'.le
        exact h1 (by simp [rel, ind, h'])
    have g2 : sv (E 2) (x 2) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h2 (by simp [ind, h])
    have g3 : sv (E 3) (x 3) ≤ θ - sv (E 0) (x 0) := by by_contra h; exact h3 (by simp [ind, h])
    have p0 := sv_nonneg (E 0) (hx 0)
    have p1 := sv_nonneg (E 1) (hx 1)
    have p2 := sv_nonneg (E 2) (hx 2)
    have p3 := sv_nonneg (E 3) (hx 3)
    rw [← sv_of_ne hi (x i)]
    refine le_trans ?_ (le_max_right 1 θ)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
theorem int_ind_one : ∫ x in Set.Ici (0 : ℝ), ind (x ≤ 1) = 1 := by
  have := int_ind_le (fun _ => (1 : ℝ)) (L := 1) zero_le_one
  simp only [one_mul] at this
  rw [this]; simp
theorem choose_real (a b : ℕ) : (((a + b).choose b : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  rw [show (a + b).choose b * a.factorial * b.factorial = (a + b).choose b * (a.factorial * b.factorial) by ring] at h
  exact_mod_cast h
theorem choose_real' (a b : ℕ) : (((a + b).choose a : ℕ) : ℝ) = (a + b).factorial / (a.factorial * b.factorial) := by
  rw [Nat.choose_symm_add, choose_real a b]
theorem RG_eq (θ : ℝ) (hθ : 0 ≤ θ) (st : Bool) (E : Fin 4 → ℕ) :
    RG θ st E = (if E 0 = 0 then (if st then 0 else (if E 1 = 0 then 1 else 0)) else
        (((E 0 - 1 + E 1).choose (E 1) : ℕ) : ℝ)) * (((E 2 + E 3).choose (E 2) : ℕ) : ℝ) *
      θ ^ (E 0 + E 1 + E 2 + E 3) / ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  rw [RG, split0 _ (rgI_integrable θ st E)]
  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 3 → ℝ), rgI θ st E (Fin.cons x y) =
      nw (E 0) x * ((∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) *
        ((∫ t in Set.Ici (0 : ℝ), nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x)) *
          (∫ t in Set.Ici (0 : ℝ), nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)))) := by
    intro x
    have hp : ∀ y : Fin 3 → ℝ, rgI θ st E (Fin.cons x y) = nw (E 0) x * ∏ i : Fin 3,
        (![fun t => nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x),
          fun t => nw (E 2) t * ind (sv (E 2) t ≤ θ - sv (E 0) x),
          fun t => nw (E 3) t * ind (sv (E 3) t ≤ θ - sv (E 0) x)] : Fin 3 → ℝ → ℝ) i (y i) := by
      intro y
      have c2 : (Fin.cons x y : Fin 4 → ℝ) 2 = y 1 := rfl
      have c3 : (Fin.cons x y : Fin 4 → ℝ) 3 = y 2 := rfl
      simp only [rgI, Fin.prod_univ_four, Fin.prod_univ_three]
      simp [c2, c3]
      ring
    simp_rw [hp]
    rw [integral_const_mul, setIntegral_Ici_prod]
    simp only [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hin]
  have hrel : ∀ x : ℝ, 0 ≤ x → (∫ t in Set.Ici (0 : ℝ), nw (E 1) t * rel st (sv (E 1) t) (sv (E 0) x)) =
      if st then (if 0 < sv (E 0) x then sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) else 0)
      else sv (E 0) x ^ (E 1) / ((E 1).factorial : ℝ) := by
    intro x hx
    cases st
    · simp only [rel, Bool.false_eq_true, if_false]
      rw [int_nw_le, if_pos (sv_nonneg _ hx)]
    · simp only [rel, if_true]
      rw [int_nw_lt]
  simp only [int_nw_le]
  rcases Nat.eq_zero_or_pos (E 0) with h0 | h0
  ·
    have hsv : ∀ x, sv (E 0) x = 0 := fun x => by simp [sv, h0]
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun x => ind (x ≤ 1) *
      ((if st then 0 else 0 ^ (E 1) / ((E 1).factorial : ℝ)) * ((θ ^ (E 2) / ((E 2).factorial : ℝ)) *
        (θ ^ (E 3) / ((E 3).factorial : ℝ))))) (fun x hx => by
      simp only
      rw [hrel x hx, hsv x, h0]
      simp only [nw, sub_zero, if_pos hθ]
      cases st <;> simp)]
    rw [integral_mul_const, int_ind_one, one_mul, if_pos h0, h0]
    simp only [zero_add]
    cases st
    · simp only [Bool.false_eq_true, if_false]
      rcases Nat.eq_zero_or_pos (E 1) with h1 | h1
      · rw [if_pos h1, h1, zero_add, choose_real']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_add]
        have h2 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
        have h4 : ((E 2 + E 3).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg h1.ne', zero_pow h1.ne']
        simp
    · simp
  ·
    obtain ⟨e, he⟩ : ∃ e, E 0 = e + 1 := ⟨E 0 - 1, by omega⟩
    have hsv : ∀ x, sv (E 0) x = x := fun x => by simp [sv, he]
    rw [integral_Ici_eq_integral_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => (x ^ (e + E 1) * (θ - x) ^ (E 2 + E 3) /
        ((e.factorial : ℝ) * (E 1).factorial * (E 2).factorial * (E 3).factorial)) * ind (x ≤ θ)) (fun x hx => by
      simp only [Set.mem_Ioi] at hx
      simp only
      rw [hrel x hx.le, hsv x, he]
      simp only [nw]
      have hx' : (0 : ℝ) < x := hx
      by_cases hxt : x ≤ θ
      · have : 0 ≤ θ - x := by linarith
        rw [if_pos this, if_pos this]
        simp only [ind, hxt, if_true, mul_one]
        cases st <;> simp only [Bool.false_eq_true, if_false, if_true, if_pos hx'] <;> ring
      · have : ¬ 0 ≤ θ - x := by linarith
        rw [if_neg this, if_neg this]
        simp [ind, hxt])]
    rw [← integral_Ici_eq_integral_Ioi, int_ind_le _ hθ, intervalIntegral.integral_div, beta_int _ _ hθ]
    rw [if_neg (by omega), he, show e + 1 - 1 + E 1 = e + E 1 by omega]
    rw [show e + 1 + E 1 + E 2 + E 3 = e + E 1 + (E 2 + E 3) + 1 by ring]
    rw [choose_real e (E 1), choose_real' (E 2) (E 3)]
    have h1 : (e.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((E 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((E 2).factorial : ℝ) ≠ 0 := by positivity
    have h4 : ((E 3).factorial : ℝ) ≠ 0 := by positivity
    have h5 : ((e + E 1 + (E 2 + E 3) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
def chi (θ : ℝ) (s : Fin 4 → ℝ) : ℝ := ind (s 2 + s 0 ≤ θ ∧ s 1 + s 3 ≤ θ ∧ s 2 + s 1 ≤ θ ∧ s 0 + s 3 ≤ θ)
def MQ (θ : ℝ) (E : Fin 4 → ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin 4 → ℝ), (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))
theorem chi_split (θ : ℝ) (s : Fin 4 → ℝ) :
    chi θ s = ind (s 1 ≤ s 0) * ind (s 2 ≤ θ - s 0) * ind (s 3 ≤ θ - s 0) +
      ind (s 0 < s 1) * ind (s 2 ≤ θ - s 1) * ind (s 3 ≤ θ - s 1) := by
  unfold chi ind
  by_cases h : s 1 ≤ s 0
  · have h' : ¬ s 0 < s 1 := not_lt.mpr h
    simp only [h, h', if_true, if_false, mul_zero, add_zero, one_mul]
    by_cases h2 : s 2 ≤ θ - s 0
    · by_cases h3 : s 3 ≤ θ - s 0
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.2.2])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.1])), if_neg h2]; norm_num
  · have h' : s 0 < s 1 := lt_of_not_ge h
    simp only [h, h', if_true, if_false, zero_mul, zero_add, one_mul]
    by_cases h2 : s 2 ≤ θ - s 1
    · by_cases h3 : s 3 ≤ θ - s 1
      · rw [if_pos ⟨by linarith, by linarith, by linarith, by linarith⟩, if_pos h2, if_pos h3]; norm_num
      · rw [if_neg (fun hh => h3 (by linarith [hh.2.1])), if_neg h3]; norm_num
    · rw [if_neg (fun hh => h2 (by linarith [hh.2.2.1])), if_neg h2]; norm_num
theorem choose_pascal (a b : ℕ) :
    (if a = 0 then (if b = 0 then 1 else 0) else (a - 1 + b).choose b) +
      (if b = 0 then 0 else (b - 1 + a).choose a) = (a + b).choose a := by
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [ha, hb]
  · obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    simp [ha]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    simp [hb]
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
    have h1 : e + 1 - 1 + (f + 1) = e + f + 1 := by omega
    have h2 : f + 1 - 1 + (e + 1) = e + f + 1 := by omega
    have h3 : e + 1 + (f + 1) = (e + f + 1) + 1 := by omega
    have key : (e + f + 1).choose (f + 1) = (e + f + 1).choose e := by
      have := Nat.choose_symm_add (a := e) (b := f + 1)
      rw [show e + (f + 1) = e + f + 1 by ring] at this
      exact this.symm
    simp only [Nat.succ_ne_zero, if_false, h1, h2]
    rw [h3, Nat.choose_succ_succ (e + f + 1) e, key]
theorem choose_pascal_real (a b : ℕ) :
    (if a = 0 then (if b = 0 then (1 : ℝ) else 0) else (((a - 1 + b).choose b : ℕ) : ℝ)) +
      (if b = 0 then (0 : ℝ) else (((b - 1 + a).choose a : ℕ) : ℝ)) = (((a + b).choose a : ℕ) : ℝ) := by
  rw [← choose_pascal a b]
  push_cast
  split_ifs <;> simp
theorem MQ_integrable (θ : ℝ) (E : Fin 4 → ℕ) :
    IntegrableOn (fun t : Fin 4 → ℝ => (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k))) (Set.Ici 0) := by
  have hm : ∀ i : Fin 4, Measurable fun t : Fin 4 → ℝ => sv (E i) (t i) :=
    fun i => (measurable_sv _).comp (measurable_pi_apply i)
  refine integrableOn_nw E (G := fun t => chi θ (fun k => sv (E k) (t k)))
    (Measurable.ite (((measurableSet_le ((hm 2).add (hm 0)) measurable_const).inter
      ((measurableSet_le ((hm 1).add (hm 3)) measurable_const).inter
      ((measurableSet_le ((hm 2).add (hm 1)) measurable_const).inter
      (measurableSet_le ((hm 0).add (hm 3)) measurable_const))))) measurable_const measurable_const)
    (C := 1) (B := max 1 θ) (le_max_left _ _) (fun x _ => abs_ind_le _) (fun x hx hne i hi => ?_)
  have hc : sv (E 2) (x 2) + sv (E 0) (x 0) ≤ θ ∧ sv (E 1) (x 1) + sv (E 3) (x 3) ≤ θ ∧
      sv (E 2) (x 2) + sv (E 1) (x 1) ≤ θ ∧ sv (E 0) (x 0) + sv (E 3) (x 3) ≤ θ := by
    by_contra h; exact hne (by simp [chi, ind, h])
  have p0 := sv_nonneg (E 0) (hx 0)
  have p1 := sv_nonneg (E 1) (hx 1)
  have p2 := sv_nonneg (E 2) (hx 2)
  have p3 := sv_nonneg (E 3) (hx 3)
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rw [← sv_of_ne hi (x i)]
  refine le_trans ?_ (le_max_right 1 θ)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
theorem MQ_eq (θ : ℝ) (hθ : 0 ≤ θ) (E : Fin 4 → ℕ) :
    MQ θ E = (((E 2 + E 3).choose (E 2) * (E 0 + E 1).choose (E 0) : ℕ) : ℝ) * θ ^ (E 0 + E 1 + E 2 + E 3) /
      ((E 0 + E 1 + E 2 + E 3).factorial : ℝ) := by
  set π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have q0 : π 0 = 1 := by decide
  have q1 : π 1 = 0 := by decide
  have q2 : π 2 = 2 := by decide
  have q3 : π 3 = 3 := by decide
  set Bf : (Fin 4 → ℝ) → ℝ := fun t => (∏ k, nw (E k) (t k)) *
      (ind (sv (E 0) (t 0) < sv (E 1) (t 1)) * ind (sv (E 2) (t 2) ≤ θ - sv (E 1) (t 1)) *
        ind (sv (E 3) (t 3) ≤ θ - sv (E 1) (t 1))) with hBf
  have hB : ∫ t in Set.Ici (0 : Fin 4 → ℝ), Bf t = RG θ true (E ∘ π) := by
    rw [RG, ← setIntegral_Ici_comp_perm Bf π]
    congr 1
    ext t
    simp only [hBf, rgI, Fin.prod_univ_four, Function.comp, rel, if_true, q0, q1, q2, q3]
    ring
  have hsplit : ∀ t : Fin 4 → ℝ, (∏ k, nw (E k) (t k)) * chi θ (fun k => sv (E k) (t k)) =
      rgI θ false E t + Bf t := by
    intro t
    rw [chi_split]
    simp only [rgI, hBf, rel, Bool.false_eq_true, if_false]
    ring
  have hA := rgI_integrable θ false E
  have hBi : IntegrableOn Bf (Set.Ici 0) := by
    refine ((MQ_integrable θ E).sub hA).congr_fun (fun t _ => ?_) measurableSet_Ici
    simp only [Pi.sub_apply]
    rw [hsplit]
    ring
  rw [MQ]
  simp_rw [hsplit]
  rw [integral_add hA hBi, hB, ← RG, RG_eq θ hθ false E, RG_eq θ hθ true (E ∘ π)]
  simp only [Function.comp, q0, q1, q2, q3, Bool.false_eq_true, if_false, if_true]
  rw [show E 1 + E 0 + E 2 + E 3 = E 0 + E 1 + E 2 + E 3 by ring]
  have hp := choose_pascal_real (E 0) (E 1)
  push_cast
  rw [← hp]
  ring
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASInt
section Src_Distinct67_WPF_MomAASDir
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod dirichlet_sum)
def ce (m : ℕ) : ℕ := if m = 0 then 0 else 2 * m
structure Nice {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Prop where
  meas : Measurable Φ
  bdd : ∃ C, ∀ s, (∀ k, 0 ≤ s k) → |Φ s| ≤ C
  supp : ∃ R, ∀ s, (∀ k, 0 ≤ s k) → Φ s ≠ 0 → ∀ k, s k ≤ R
def Dop {K : ℕ} (m : Fin K → ℕ) (Φ : (Fin K → ℝ) → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin K → ℝ), (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k))
theorem measurable_svv {K : ℕ} (E : Fin K → ℕ) : Measurable fun t : Fin K → ℝ => fun k => sv (E k) (t k) :=
  Measurable.of_eval fun k => (measurable_sv _).comp (measurable_pi_apply k)
theorem dop_integrable {K : ℕ} (m : Fin K → ℕ) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun t : Fin K → ℝ => (∏ k, nw (ce (m k)) (t k)) * Φ (fun k => sv (ce (m k)) (t k)))
      (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_nw (fun k => ce (m k)) (G := fun t => Φ (fun k => sv (ce (m k)) (t k)))
    (hΦ.meas.comp (measurable_svv _)) (C := C) (B := max 1 R) (le_max_left _ _)
    (fun x hx => hC _ fun k => sv_nonneg _ (hx k)) (fun x hx hne k hk => ?_)
  have := hR _ (fun k => sv_nonneg _ (hx k)) hne k
  rw [sv_of_ne hk] at this
  exact this.trans (le_max_right _ _)
theorem conv1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (a : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
  set φ' : ℝ → ℝ := fun z => if 0 ≤ z then φ z else 0 with hφ'
  have hm' : Measurable φ' := Measurable.ite measurableSet_Ici hφ measurable_const
  have hb' : ∃ C, ∀ y, |φ' y| ≤ C := ⟨max C 0, fun y => by
    simp only [hφ']; split_ifs with h
    · exact (hC y h).trans (le_max_left _ _)
    · simp⟩
  have hs' : ∃ R', ∀ y, R' < y → φ' y = 0 := ⟨max R 0, fun y hy => by
    simp only [hφ']
    split_ifs with h
    · by_contra hne
      have := hR y h hne
      linarith [le_max_left R 0]
    · rfl⟩
  have hD : ∫ v in Set.Ici (0 : Fin 2 → ℝ), (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1) =
      (a.factorial : ℝ) / ((a + 2).factorial : ℝ) * ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y := by
    have h := dirichlet_sum 1 ![a, 1] φ' hm' hb' hs'
    have e1 : (∑ i, ![a, 1] i) + 1 = a + 1 + 1 := by simp [Fin.sum_univ_succ]
    have e2 : (∏ i, ((![a, 1] i).factorial : ℝ)) = a.factorial := by simp [Fin.prod_univ_succ]
    rw [e1, e2] at h
    rw [show a + 2 = a + 1 + 1 by ring, ← h]
    congr 1
    funext v
    simp [Fin.sum_univ_succ, Fin.prod_univ_succ]
  have hint : IntegrableOn (fun v : Fin 2 → ℝ => (v 0 ^ a * v 1 ^ 1) * φ' (v 0 + v 1)) (Set.Ici 0) := by
    obtain ⟨C', hC'⟩ := hb'
    refine integrableOn_box ((((measurable_pi_apply 0).pow_const a).mul ((measurable_pi_apply 1).pow_const 1)).mul
      (hm'.comp ((measurable_pi_apply 0).add (measurable_pi_apply 1)))) (C := (max R 0) ^ a * (max R 0) ^ 1 * C')
      (R := max R 0) (fun x hx => ?_) (fun x hx hne i => ?_)
    · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (hx 0).1, abs_of_nonneg (hx 1).1]
      have h0 : 0 ≤ (max R 0) := le_max_right _ _
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hx 0).1 (hx 0).2 a) (pow_le_pow_left₀ (hx 1).1 (hx 1).2 1)
        (pow_nonneg (hx 1).1 _) (pow_nonneg h0 _)) (hC' _) (abs_nonneg _) (by positivity)
    · have h1 : φ' (x 0 + x 1) ≠ 0 := right_ne_zero_of_mul hne
      have h2 : x 0 + x 1 ≤ max R 0 := by
        by_contra h
        exact h1 (by
          simp only [hφ']
          split_ifs with h3
          · by_contra h4
            have := hR _ h3 h4
            exact h (by linarith [le_max_left R 0])
          · rfl)
      have := hx 0; have := hx 1
      fin_cases i
      · show x 0 ≤ max R 0; linarith
      · show x 1 ≤ max R 0; linarith
  rw [split0 _ hint] at hD
  have hin : ∀ x : ℝ, ∫ y in Set.Ici (0 : Fin 1 → ℝ), ((Fin.cons x y : Fin 2 → ℝ) 0 ^ a *
      (Fin.cons x y : Fin 2 → ℝ) 1 ^ 1) * φ' ((Fin.cons x y : Fin 2 → ℝ) 0 + (Fin.cons x y : Fin 2 → ℝ) 1) =
      x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) := by
    intro x
    have := setIntegral_Ici_prod (r := 1) (fun _ v => v * φ' (x + v))
    simp only [Fin.prod_univ_one] at this
    rw [← this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    simp only [Fin.cons_zero, Fin.cons_one, pow_one]
    ring
  simp_rw [hin] at hD
  have e1 : ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ' (x + v) =
      ∫ x in Set.Ici (0 : ℝ), x ^ a * ∫ v in Set.Ici (0 : ℝ), v * φ (x + v) := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    simp only [hφ', Set.mem_Ici] at hx hv ⊢
    rw [if_pos (by linarith)]
  have e2 : ∫ y in Set.Ici (0 : ℝ), y ^ (a + 1 + 1) * φ' y = ∫ y in Set.Ici (0 : ℝ), y ^ (a + 2) * φ y := by
    refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
    simp only [hφ', Set.mem_Ici] at hy ⊢
    rw [if_pos hy]
  rw [e1, e2] at hD
  rw [hD]
theorem step1 (φ : ℝ → ℝ) (hφ : Measurable φ) {C R : ℝ} (hC : ∀ z, 0 ≤ z → |φ z| ≤ C)
    (hR : ∀ z, 0 ≤ z → φ z ≠ 0 → z ≤ R) (n : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), nw (ce n) x * ∫ v in Set.Ici (0 : ℝ), v * φ (sv (ce n) x + v) =
      ∫ x in Set.Ici (0 : ℝ), nw (ce (n + 1)) x * φ (sv (ce (n + 1)) x) := by
  cases n with
  | zero =>
    simp only [ce, if_true, nw, sv, zero_add, Nat.succ_ne_zero, if_false, mul_one]
    rw [integral_mul_const, int_ind_one, one_mul]
    simp
  | succ n =>
    have h1 : ce (n + 1) = (2 * n + 1) + 1 := by simp [ce]; ring
    have h2 : ce (n + 1 + 1) = (2 * n + 3) + 1 := by simp [ce]; ring
    rw [h1, h2]
    simp only [nw, sv, Nat.succ_ne_zero, if_false]
    have hc := conv1 φ hφ hC hR (2 * n + 1)
    simp_rw [div_mul_eq_mul_div, integral_div, hc]
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]
    have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
def addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) (v : ℝ) : Fin K → ℝ := fun k => s k + if k0 = k then v else 0
def psi {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) (k0 : Fin K) (s : Fin K → ℝ) : ℝ :=
  ∫ v in Set.Ici (0 : ℝ), v * Φ (addAt s k0 v)
theorem measurable_addAt {K : ℕ} (k0 : Fin K) :
    Measurable fun p : (Fin K → ℝ) × ℝ => addAt p.1 k0 p.2 := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k0 = k
  · simp only [addAt, h, if_true]
    exact ((measurable_pi_apply k).comp measurable_fst).add measurable_snd
  · simp only [addAt, h, if_false, add_zero]
    exact (measurable_pi_apply k).comp measurable_fst
theorem addAt_nonneg {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) :
    0 ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith [hs k]
theorem le_addAt {K : ℕ} (s : Fin K → ℝ) (k0 : Fin K) {v : ℝ} (hv : 0 ≤ v) (k : Fin K) : s k ≤ addAt s k0 v k := by
  unfold addAt; split_ifs <;> linarith
theorem psi_nice {K : ℕ} {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin K) : Nice (psi Φ k0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  have hzero : ∀ s : Fin K → ℝ, (∀ k, 0 ≤ s k) → ∀ v, 0 ≤ v → max R 0 < v → v * Φ (addAt s k0 v) = 0 := by
    intro s hs v hv hvR
    by_contra hne
    have h1 := hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne) k0
    simp only [addAt, if_true] at h1
    linarith [hs k0, le_max_left R 0]
  refine ⟨?_, ⟨max R 0 * max C 0 * max R 0, fun s hs => ?_⟩, ⟨R, fun s hs hne k => ?_⟩⟩
  · have hm : Measurable fun p : (Fin K → ℝ) × ℝ => p.2 * Φ (addAt p.1 k0 p.2) :=
      measurable_snd.mul (hΦ.meas.comp (measurable_addAt k0))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable
  · unfold psi
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) (max R 0)) measurableSet_Ici
      Set.Icc_subset_Ici_self (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        simp only [Set.mem_Ici] at hv1
        simp only [Set.mem_Icc, not_and, not_le] at hv2
        exact hzero s hs v hv1 (hv2 hv1))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) (max R 0))
      (f := fun v => v * Φ (addAt s k0 v)) (C := max R 0 * max C 0) measure_Icc_lt_top (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv1]
        exact mul_le_mul hv2 ((hC _ fun k => addAt_nonneg hs k0 hv1 k).trans (le_max_left _ _)) (abs_nonneg _)
          (le_max_right _ _))
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [le_max_right R 0]),
      sub_zero] at h
    exact h
  · have : ∃ v, 0 ≤ v ∧ v * Φ (addAt s k0 v) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (setIntegral_eq_zero_of_forall_eq_zero fun v hv => h v hv)
    obtain ⟨v, hv, hne'⟩ := this
    exact (le_addAt s k0 hv k).trans (hR _ (fun k => addAt_nonneg hs k0 hv k) (right_ne_zero_of_mul hne') k)
theorem insertNth_sv {K : ℕ} (E : Fin (K + 1) → ℕ) (k0 : Fin (K + 1)) (x : ℝ) (y : Fin K → ℝ) :
    (fun k => sv (E k) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      (Fin.insertNth k0 (sv (E k0) x) (fun j => sv (E (k0.succAbove j)) (y j)) : Fin (K + 1) → ℝ) := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [Fin.insertNth_apply_same]
  · simp [Fin.insertNth_apply_succAbove]
theorem addAt_insertNth {K : ℕ} (k0 : Fin (K + 1)) (a : ℝ) (b : Fin K → ℝ) (v : ℝ) :
    addAt (Fin.insertNth k0 a b) k0 v = Fin.insertNth k0 (a + v) b := by
  funext k
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simp [addAt, Fin.insertNth_apply_same]
  · simp [addAt, Fin.insertNth_apply_succAbove, (Fin.succAbove_ne k0 j).symm]
theorem measurable_insertNth {K : ℕ} (k0 : Fin (K + 1)) (b : Fin K → ℝ) :
    Measurable fun z : ℝ => (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) k0).symm.measurable.comp
    (measurable_id.prodMk measurable_const)
theorem insertNth_nonneg {K : ℕ} (k0 : Fin (K + 1)) {z : ℝ} (hz : 0 ≤ z) {b : Fin K → ℝ} (hb : ∀ j, 0 ≤ b j)
    (k : Fin (K + 1)) : 0 ≤ (Fin.insertNth k0 z b : Fin (K + 1) → ℝ) k := by
  refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
  · simpa [Fin.insertNth_apply_same] using hz
  · simpa [Fin.insertNth_apply_succAbove] using hb j
theorem dop_step {K : ℕ} (m : Fin (K + 1) → ℕ) {Φ : (Fin (K + 1) → ℝ) → ℝ} (hΦ : Nice Φ) (k0 : Fin (K + 1)) :
    Dop m (psi Φ k0) = Dop (fun k => m k + if k0 = k then 1 else 0) Φ := by
  set m' : Fin (K + 1) → ℕ := fun k => m k + if k0 = k then 1 else 0 with hm'
  have hm0 : m' k0 = m k0 + 1 := by simp [hm']
  have hmj : ∀ j, m' (k0.succAbove j) = m (k0.succAbove j) := fun j => by
    simp [hm', (Fin.succAbove_ne k0 j).symm]
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  rw [Dop, Dop, splitAt' k0 _ (dop_integrable m (psi_nice hΦ k0)), splitAt' k0 _ (dop_integrable m' hΦ)]
  refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
  simp only [Set.mem_Ici] at hy
  set b : Fin K → ℝ := fun j => sv (ce (m (k0.succAbove j))) (y j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => sv_nonneg _ (hy j)
  set P : ℝ := ∏ j, nw (ce (m (k0.succAbove j))) (y j) with hP
  have hφ : Measurable fun z => Φ (Fin.insertNth k0 z b) := hΦ.meas.comp (measurable_insertNth k0 b)
  have hstep := step1 (fun z => Φ (Fin.insertNth k0 z b)) hφ (C := C) (R := R)
    (fun z hz => hC _ (insertNth_nonneg k0 hz hb0)) (fun z hz hne => by
      have := hR _ (insertNth_nonneg k0 hz hb0) hne k0
      simpa [Fin.insertNth_apply_same] using this) (m k0)
  have e1 : ∀ x, (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0)) x * ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, psi, addAt_insertNth]
    ring
  have e2 : ∀ x, (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
      Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) =
      P * (nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b)) := by
    intro x
    rw [Fin.prod_univ_succAbove _ k0, insertNth_sv (fun k => ce (m' k)) k0]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hm0, hmj]
    ring
  calc (∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
        psi Φ k0 (fun k => sv (ce (m k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)))
      = ∫ x in Set.Ici (0 : ℝ), P * (nw (ce (m k0)) x *
          ∫ v in Set.Ici (0 : ℝ), v * Φ (Fin.insertNth k0 (sv (ce (m k0)) x + v) b)) := by
        congr 1; funext x; exact e1 x
    _ = P * ∫ x in Set.Ici (0 : ℝ), nw (ce (m k0 + 1)) x * Φ (Fin.insertNth k0 (sv (ce (m k0 + 1)) x) b) := by
        rw [integral_const_mul, hstep]
    _ = ∫ x in Set.Ici (0 : ℝ), (∏ k, nw (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) *
          Φ (fun k => sv (ce (m' k)) ((Fin.insertNth k0 x y : Fin (K + 1) → ℝ) k)) := by
        rw [← integral_const_mul]; congr 1; funext x; exact (e2 x).symm
def cellSum {r K : ℕ} (c : Fin r → Fin K) (u : Fin r → ℝ) : Fin K → ℝ := fun k => ∑ i, if c i = k then u i else 0
def cellSize {r K : ℕ} (c : Fin r → Fin K) : Fin K → ℕ := fun k => ∑ i, if c i = k then 1 else 0
theorem cellSum_nonneg {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (k : Fin K) :
    0 ≤ cellSum c u k :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hu i]
theorem le_cellSum {r K : ℕ} (c : Fin r → Fin K) {u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin r) :
    u i ≤ cellSum c u (c i) := by
  unfold cellSum
  have := Finset.single_le_sum (f := fun j => if c j = c i then u j else 0) (fun j _ => by
    split_ifs <;> simp [hu j]) (Finset.mem_univ i)
  simpa using this
theorem measurable_cellSum {r K : ℕ} (c : Fin r → Fin K) : Measurable (cellSum c) := by
  refine Measurable.of_eval fun k => Finset.measurable_sum _ fun i _ => ?_
  by_cases h : c i = k
  · simp only [h, if_true]; exact measurable_pi_apply i
  · simp only [h, if_false]; exact measurable_const
theorem mcd_integrable {r K : ℕ} (c : Fin r → Fin K) {Φ : (Fin K → ℝ) → ℝ} (hΦ : Nice Φ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * Φ (cellSum c u)) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  obtain ⟨R, hR⟩ := hΦ.supp
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
    (hΦ.meas.comp (measurable_cellSum c))) (C := (max R 0) ^ r * C) (R := max R 0) (fun x hx => ?_)
    (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ i, |x i| ≤ (max R 0) ^ r := by
      calc ∏ i, |x i| ≤ ∏ _i : Fin r, max R 0 :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
        _ = (max R 0) ^ r := by simp [Finset.prod_const]
    exact mul_le_mul h1 (hC _ (cellSum_nonneg c fun i => (hx i).1)) (abs_nonneg _)
      (pow_nonneg (le_max_right _ _) _)
  · exact (le_cellSum c hx i).trans ((hR _ (cellSum_nonneg c hx) (right_ne_zero_of_mul hne) (c i)).trans
      (le_max_left _ _))
theorem cellSum_snoc {r K : ℕ} (c : Fin (r + 1) → Fin K) (u : Fin r → ℝ) (v : ℝ) :
    cellSum c (Fin.snoc u v) = addAt (cellSum (fun i => c (Fin.castSucc i)) u) (c (Fin.last r)) v := by
  funext k
  simp only [cellSum, addAt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
theorem cellSize_succ {r K : ℕ} (c : Fin (r + 1) → Fin K) :
    cellSize c = fun k => cellSize (fun i => c (Fin.castSucc i)) k + if c (Fin.last r) = k then 1 else 0 := by
  funext k
  simp only [cellSize, Fin.sum_univ_castSucc]
theorem Dop_zero {K : ℕ} (Φ : (Fin K → ℝ) → ℝ) : Dop (fun _ => 0) Φ = Φ 0 := by
  have h1 : ∀ t : Fin K → ℝ, (∏ k, nw (ce 0) (t k)) * Φ (fun k => sv (ce 0) (t k)) =
      Φ 0 * ∏ k, (fun _ (x : ℝ) => ind (x ≤ 1)) k (t k) := fun t => by
    have : (fun k => sv (ce 0) (t k)) = 0 := by funext k; simp [ce, sv]
    rw [this]; simp [ce, nw]; ring
  rw [Dop]
  simp_rw [h1]
  rw [integral_const_mul, setIntegral_Ici_prod (fun _ x => ind (x ≤ 1))]
  simp [int_ind_one]
theorem mcd {K : ℕ} : ∀ (r : ℕ) (c : Fin r → Fin K) (Φ : (Fin K → ℝ) → ℝ), Nice Φ →
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * Φ (cellSum c u) = Dop (cellSize c) Φ := by
  intro r
  induction r with
  | zero =>
    intro c Φ _
    have hc : cellSize c = fun _ => 0 := by funext k; simp [cellSize]
    have hs : ∀ u : Fin 0 → ℝ, cellSum c u = 0 := fun u => by funext k; simp [cellSum]
    rw [hc, Dop_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hs]
    have := setIntegral_Ici_prod (r := 0) (fun _ _ => (1 : ℝ))
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at this
    rw [integral_const, smul_eq_mul]
    have h2 : (volume.restrict (Set.Ici (0 : Fin 0 → ℝ))).real Set.univ = 1 := by
      have h3 := integral_const (μ := volume.restrict (Set.Ici (0 : Fin 0 → ℝ))) (1 : ℝ)
      rw [smul_eq_mul, mul_one] at h3
      rw [← h3, this]
    rw [h2, one_mul]
  | succ r ih =>
    intro c Φ hΦ
    cases K with
    | zero => exact (c 0).elim0
    | succ K =>
      rw [splitLast _ (mcd_integrable c hΦ)]
      have h1 : ∀ u : Fin r → ℝ, ∫ v in Set.Ici (0 : ℝ), (∏ i, (Fin.snoc u v : Fin (r + 1) → ℝ) i) *
          Φ (cellSum c (Fin.snoc u v)) = (∏ i, u i) * psi Φ (c (Fin.last r)) (cellSum (fun i => c (Fin.castSucc i)) u) := by
        intro u
        simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, cellSum_snoc, psi]
        rw [← integral_const_mul]
        congr 1
        funext v
        ring
      simp_rw [h1]
      rw [ih _ _ (psi_nice hΦ _), dop_step _ hΦ, cellSize_succ]
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASDir
section Src_Distinct67_WPF_MomAASKer
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw (setIntegral_Ici_comp_perm setIntegral_Ici_prod)
def sk (d : ℕ) (f : ℝ → ℝ) : Kern := Kern.single d (fun v => f (∑ i, v i))
structure N1 (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ y, 0 ≤ y → |f y| ≤ C
  supp : ∃ R, ∀ y, 0 ≤ y → f y ≠ 0 → y ≤ R
theorem sum_cast_fin {n m : ℕ} (h : m = n) (g : Fin n → ℝ) : ∑ i : Fin m, g (Fin.cast h i) = ∑ i, g i := by
  subst h; simp
theorem sum_restrict {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    ∑ i : Fin S.card, Kern.restrict u S i = ∑ x ∈ S, u x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl
theorem sk_f_restrict (d : ℕ) (f : ℝ → ℝ) {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    (sk d f).f S.card (Kern.restrict u S) = if S.card = d then f (∑ x ∈ S, u x) else 0 := by
  unfold sk Kern.single
  simp only
  split_ifs with h
  · congr 1
    rw [← sum_restrict u S]
    exact sum_cast_fin h.symm _
  · rfl
theorem skk_f (d1 d2 : ℕ) (f1 f2 : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (sk d1 f1 * sk d2 f2).f r u = ∑ S : Finset (Fin r),
      if S.card = d1 ∧ Sᶜ.card = d2 then f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x) else 0 := by
  rw [Kern.mul_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sk_f_restrict, sk_f_restrict]
  by_cases h1 : S.card = d1 <;> by_cases h2 : Sᶜ.card = d2 <;> simp [h1, h2]
theorem card_filter_inter {r : ℕ} (S : Finset (Fin r)) {c j : ℕ} (hj : j ≤ c) :
    (Finset.univ.filter fun T : Finset (Fin r) => T.card = c ∧ (S ∩ T).card = j).card =
      S.card.choose j * (r - S.card).choose (c - j) := by
  rw [← Finset.card_powersetCard j S, show r - S.card = Sᶜ.card by simp [Finset.card_compl],
    ← Finset.card_powersetCard (c - j) Sᶜ, ← Finset.card_product]
  refine Finset.card_bij' (fun T _ => (S ∩ T, Sᶜ ∩ T)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨Finset.inter_subset_left, ?_⟩⟩
    have h1 := Finset.card_inter_add_card_sdiff T S
    have h2 : Sᶜ ∩ T = T \ S := by ext x; simp [and_comm]
    have h3 : (T ∩ S).card = j := by rw [Finset.inter_comm]; exact hT.2
    rw [h2]
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA, hAc⟩, ⟨hB, hBc⟩⟩ := hp
    have hdisj : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hA
      (Finset.disjoint_of_subset_right hB disjoint_compl_right)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [Finset.card_union_of_disjoint hdisj]; omega, ?_⟩
    have : S ∩ (p.1 ∪ p.2) = p.1 := by
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.2 with h | h
        · exact h
        · exact absurd hx.1 (Finset.mem_compl.mp (hB h))
      · intro hx
        exact Finset.mem_inter.mpr ⟨hA hx, Finset.mem_union_left _ hx⟩
    rw [this, hAc]
  · intro T _
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA, _⟩, ⟨hB, _⟩⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, h | h⟩
        · exact h
        · exact absurd hxS (Finset.mem_compl.mp (hB h))
      · intro hx; exact ⟨hA hx, Or.inl hx⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, h | h⟩
        · exact absurd (hA h) (Finset.mem_compl.mp hxS)
        · exact h
      · intro hx; exact ⟨hB hx, Or.inr hx⟩
def mj (d1 d2 d3 j : ℕ) : Fin 4 → ℕ := ![d1 - j, d3 - j, j, d2 + j - d3]
def cellOf {r : ℕ} (S T : Finset (Fin r)) (i : Fin r) : Fin 4 :=
  if i ∈ S then (if i ∈ T then 2 else 0) else (if i ∈ T then 1 else 3)
theorem cellSize_card {r K : ℕ} (c : Fin r → Fin K) (k : Fin K) :
    cellSize c k = (Finset.univ.filter fun i => c i = k).card := by
  simp [cellSize, Finset.sum_boole]
theorem cellSize_cellOf {r : ℕ} (S T : Finset (Fin r)) :
    cellSize (cellOf S T) = ![(S \ T).card, (T \ S).card, (S ∩ T).card, (S ∪ T)ᶜ.card] := by
  funext k
  rw [cellSize_card]
  fin_cases k
  · show _ = (S \ T).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT]
  · show _ = (T \ S).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT]
  · show _ = (S ∩ T).card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT]
  · show _ = (S ∪ T)ᶜ.card
    congr 1; ext i; rw [Finset.mem_filter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT]
theorem cellSize_eq_mj {r : ℕ} {S T : Finset (Fin r)} {d1 d2 d3 : ℕ} (hS : S.card = d1) (hT : T.card = d3)
    (hr : d1 + d2 = r) : cellSize (cellOf S T) = mj d1 d2 d3 (S ∩ T).card := by
  rw [cellSize_cellOf]
  have h1 := Finset.card_inter_add_card_sdiff S T
  have h2 := Finset.card_inter_add_card_sdiff T S
  have h3 := Finset.card_union_add_card_inter S T
  have h4 : (S ∪ T)ᶜ.card = r - (S ∪ T).card := by rw [Finset.card_compl, Fintype.card_fin]
  have h5 : (S ∪ T).card ≤ r := by simpa using Finset.card_le_univ (S ∪ T)
  rw [Finset.inter_comm T S] at h2
  funext k
  fin_cases k
  · show (S \ T).card = d1 - (S ∩ T).card; omega
  · show (T \ S).card = d3 - (S ∩ T).card; omega
  · show (S ∩ T).card = (S ∩ T).card; rfl
  · show (S ∪ T)ᶜ.card = d2 + (S ∩ T).card - d3; omega
theorem count_T {r : ℕ} (S : Finset (Fin r)) {d1 d2 d3 d4 : ℕ} (hS : S.card = d1) (hr : d1 + d2 = r)
    (hr' : d3 + d4 = r) (H : (Fin 4 → ℕ) → ℝ) :
    ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) =
      ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
  have h1 : ∀ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) =
      ∑ j ∈ Finset.range (d1 + 1), (if T.card = d3 ∧ (S ∩ T).card = j then (1 : ℝ) else 0) * H (mj d1 d2 d3 j) := by
    intro T
    have hle : (S ∩ T).card < d1 + 1 := by
      have := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S); omega
    have hc : Tᶜ.card = r - T.card := by simp [Finset.card_compl]
    have hTr : T.card ≤ r := by simpa using Finset.card_le_univ T
    by_cases hT : T.card = d3
    · have hT' : Tᶜ.card = d4 := by omega
      simp only [hT, hT', and_self, if_true, true_and]
      rw [cellSize_eq_mj hS hT hr]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [hle]
    · have hT' : ¬ (T.card = d3 ∧ Tᶜ.card = d4) := fun h => hT h.1
      simp [hT', hT]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Finset.sum_boole]
  congr 1
  split_ifs with hj
  · rw [card_filter_inter S hj, hS, show r - d1 = d2 by omega]
  · simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro T - ⟨hT, hST⟩
    have := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    omega
theorem count_pairs {r : ℕ} {d1 d2 d3 d4 : ℕ} (hr : d1 + d2 = r) (hr' : d3 + d4 = r) (H : (Fin 4 → ℕ) → ℝ) :
    ∑ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) else 0) =
      (r.choose d1 : ℝ) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
  have h1 : ∀ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then H (cellSize (cellOf S T)) else 0) else 0) =
      (if S.card = d1 then (1 : ℝ) else 0) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) * H (mj d1 d2 d3 j) := by
    intro S
    have hc : Sᶜ.card = r - S.card := by simp [Finset.card_compl]
    by_cases hS : S.card = d1
    · have hS' : Sᶜ.card = d2 := by omega
      simp only [hS, hS', and_self, if_true, one_mul]
      exact count_T S hS hr hr' H
    · have hS' : ¬ (S.card = d1 ∧ Sᶜ.card = d2) := fun h => hS h.1
      simp [hS', hS]
  simp_rw [h1]
  rw [← Finset.sum_mul, Finset.sum_boole]
  congr 1
  have : (Finset.univ.filter fun S : Finset (Fin r) => S.card = d1) = Finset.powersetCard d1 Finset.univ := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
def Phi (f1 f2 f3 f4 : ℝ → ℝ) (s : Fin 4 → ℝ) : ℝ := f1 (s 2 + s 0) * f2 (s 1 + s 3) * f3 (s 2 + s 1) * f4 (s 0 + s 3)
theorem Phi_nice {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) :
    Nice (Phi f1 f2 f3 f4) := by
  obtain ⟨C1, hC1⟩ := h1.bdd; obtain ⟨C2, hC2⟩ := h2.bdd; obtain ⟨C3, hC3⟩ := h3.bdd; obtain ⟨C4, hC4⟩ := h4.bdd
  obtain ⟨R1, hR1⟩ := h1.supp; obtain ⟨R2, hR2⟩ := h2.supp
  refine ⟨?_, ⟨C1 * C2 * C3 * C4, fun s hs => ?_⟩, ⟨max R1 R2, fun s hs hne k => ?_⟩⟩
  · unfold Phi
    have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
    exact (((h1.meas.comp ((m 2).add (m 0))).mul (h2.meas.comp ((m 1).add (m 3)))).mul
      (h3.meas.comp ((m 2).add (m 1)))).mul (h4.meas.comp ((m 0).add (m 3)))
  · have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    unfold Phi
    rw [abs_mul, abs_mul, abs_mul]
    have a1 := hC1 (s 2 + s 0) (by linarith); have a2 := hC2 (s 1 + s 3) (by linarith)
    have a3 := hC3 (s 2 + s 1) (by linarith); have a4 := hC4 (s 0 + s 3) (by linarith)
    have b1 := (abs_nonneg _).trans a1; have b2 := (abs_nonneg _).trans a2; have b3 := (abs_nonneg _).trans a3
    exact mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) b1) a3 (abs_nonneg _) (mul_nonneg b1 b2)) a4
      (abs_nonneg _) (mul_nonneg (mul_nonneg b1 b2) b3)
  · have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    unfold Phi at hne
    have q1 : f1 (s 2 + s 0) ≠ 0 := fun h => hne (by simp [h])
    have q2 : f2 (s 1 + s 3) ≠ 0 := fun h => hne (by simp [h])
    have r1 := hR1 _ (by linarith) q1
    have r2 := hR2 _ (by linarith) q2
    have := le_max_left R1 R2; have := le_max_right R1 R2
    fin_cases k
    · show s 0 ≤ max R1 R2; linarith
    · show s 1 ≤ max R1 R2; linarith
    · show s 2 ≤ max R1 R2; linarith
    · show s 3 ≤ max R1 R2; linarith
theorem sum_ite_mem' {r : ℕ} (S : Finset (Fin r)) (u : Fin r → ℝ) :
    ∑ x ∈ S, u x = ∑ i, if i ∈ S then u i else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp
theorem sums_cells {r : ℕ} (S T : Finset (Fin r)) (u : Fin r → ℝ) :
    ∑ x ∈ S, u x = cellSum (cellOf S T) u 2 + cellSum (cellOf S T) u 0 ∧
    ∑ x ∈ Sᶜ, u x = cellSum (cellOf S T) u 1 + cellSum (cellOf S T) u 3 ∧
    ∑ x ∈ T, u x = cellSum (cellOf S T) u 2 + cellSum (cellOf S T) u 1 ∧
    ∑ x ∈ Tᶜ, u x = cellSum (cellOf S T) u 0 + cellSum (cellOf S T) u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sum_ite_mem'] <;> unfold cellSum <;> rw [← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;>
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [cellOf, hS, hT]
theorem diag_int {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) {r d1 d2 d3 d4 : ℕ}
    (hr : d1 + d2 = r) (hr' : d3 + d4 = r) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) =
      (r.choose d1 : ℝ) * ∑ j ∈ Finset.range (d1 + 1),
        (if j ≤ d3 then ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℝ) else 0) *
          Dop (mj d1 d2 d3 j) (Phi f1 f2 f3 f4) := by
  have hN := Phi_nice h1 h2 h3 h4
  have hpt : ∀ u : Fin r → ℝ, (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) =
      ∑ S : Finset (Fin r), (if S.card = d1 ∧ Sᶜ.card = d2 then ∑ T : Finset (Fin r),
        (if T.card = d3 ∧ Tᶜ.card = d4 then (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u) else 0)
        else 0) := by
    intro u
    rw [skk_f, skk_f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hT
      · obtain ⟨e1, e2, e3, e4⟩ := sums_cells S T u
        rw [e1, e2, e3, e4, Phi]
        ring
      · simp
    · simp
  simp_rw [hpt]
  have hint : ∀ S T : Finset (Fin r),
      Integrable (fun u => (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u))
        (volume.restrict (Set.Ici 0)) := fun S T => mcd_integrable (cellOf S T) hN
  rw [integral_finsetSum _ (fun S _ => by
    split_ifs
    · exact integrable_finsetSum _ fun T _ => by split_ifs; exacts [hint S T, integrable_zero _ _ _]
    · exact integrable_zero _ _ _)]
  have h2 : ∀ S : Finset (Fin r), ∫ u in Set.Ici (0 : Fin r → ℝ), (if S.card = d1 ∧ Sᶜ.card = d2 then
      ∑ T : Finset (Fin r), (if T.card = d3 ∧ Tᶜ.card = d4 then
        (∏ i, u i) * Phi f1 f2 f3 f4 (cellSum (cellOf S T) u) else 0) else 0) =
      (if S.card = d1 ∧ Sᶜ.card = d2 then ∑ T : Finset (Fin r),
        (if T.card = d3 ∧ Tᶜ.card = d4 then Dop (cellSize (cellOf S T)) (Phi f1 f2 f3 f4) else 0) else 0) := by
    intro S
    split_ifs
    · rw [integral_finsetSum _ (fun T _ => by split_ifs; exacts [hint S T, integrable_zero _ _ _])]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs
      · exact mcd r (cellOf S T) _ hN
      · simp
    · simp
  simp_rw [h2]
  exact count_pairs hr hr' (fun m => Dop m (Phi f1 f2 f3 f4))
theorem integrableOn_Ici_1d {g : ℝ → ℝ} (hg : Measurable g) {C R : ℝ} (hC : ∀ v, 0 ≤ v → |g v| ≤ C)
    (hR : ∀ v, 0 ≤ v → g v ≠ 0 → v ≤ R) : IntegrableOn g (Set.Ici 0) := by
  have h1 : IntegrableOn g (Set.Icc 0 (max R 0)) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hg.aestronglyMeasurable (M := C)
      (ae_restrict_of_forall_mem measurableSet_Icc fun v hv => by rw [Real.norm_eq_abs]; exact hC v hv.1)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ici fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := hv
  simp only [Set.mem_Ici] at hv1
  by_contra h
  exact hv2 ⟨hv1, (hR v hv1 h).trans (le_max_left _ _)⟩
theorem measurable_skk (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : Measurable f1) (h2 : Measurable f2) (r : ℕ) :
    Measurable fun u : Fin r → ℝ => (sk d1 f1 * sk d2 f2).f r u := by
  simp_rw [skk_f]
  refine Finset.measurable_sum _ fun S _ => ?_
  split_ifs
  · exact (h1.comp (Finset.measurable_sum _ fun x _ => measurable_pi_apply x)).mul
      (h2.comp (Finset.measurable_sum _ fun x _ => measurable_pi_apply x))
  · exact measurable_const
theorem skk_bdd (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (r : ℕ) :
    ∃ C, ∀ u : Fin r → ℝ, (∀ i, 0 ≤ u i) → |(sk d1 f1 * sk d2 f2).f r u| ≤ C := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  refine ⟨∑ _S : Finset (Fin r), |C1| * |C2|, fun u hu => ?_⟩
  rw [skk_f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul ((hC1 _ (Finset.sum_nonneg fun x _ => hu x)).trans (le_abs_self _))
      ((hC2 _ (Finset.sum_nonneg fun x _ => hu x)).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · simp only [abs_zero]; positivity
theorem skk_supp (d1 d2 : ℕ) {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (r : ℕ) :
    ∃ R, ∀ u : Fin r → ℝ, (∀ i, 0 ≤ u i) → (sk d1 f1 * sk d2 f2).f r u ≠ 0 → ∀ i, u i ≤ R := by
  obtain ⟨R1, hR1⟩ := h1.supp
  obtain ⟨R2, hR2⟩ := h2.supp
  refine ⟨max R1 R2, fun u hu hne i => ?_⟩
  rw [skk_f] at hne
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hS
  · have q1 : f1 (∑ x ∈ S, u x) ≠ 0 := left_ne_zero_of_mul hS
    have q2 : f2 (∑ x ∈ Sᶜ, u x) ≠ 0 := right_ne_zero_of_mul hS
    have r1 := hR1 _ (Finset.sum_nonneg fun x _ => hu x) q1
    have r2 := hR2 _ (Finset.sum_nonneg fun x _ => hu x) q2
    by_cases hi : i ∈ S
    · exact (Finset.single_le_sum (fun x _ => hu x) hi).trans (r1.trans (le_max_left _ _))
    · exact (Finset.single_le_sum (fun x _ => hu x) (Finset.mem_compl.mpr hi)).trans (r2.trans (le_max_right _ _))
  · exact absurd rfl hS
theorem pair_integrable {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((sk d1 f1 * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  obtain ⟨CA, hCA⟩ := skk_bdd d1 d2 h1 h2 r
  obtain ⟨CC, hCC⟩ := skk_bdd d3 d4 h3 h4 r
  obtain ⟨RA, hRA⟩ := skk_supp d1 d2 h1 h2 r
  refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
    ((measurable_skk d1 d2 h1.meas h2.meas r).mul (measurable_skk d3 d4 h3.meas h4.meas r)))
    (C := (max RA 0) ^ r * (CA * CC)) (R := max RA 0) (fun x hx => ?_) (fun x hx hne i => ?_)
  · rw [abs_mul, Finset.abs_prod, abs_mul]
    have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1
    have e1 : ∏ i, |x i| ≤ (max RA 0) ^ r := by
      calc ∏ i, |x i| ≤ ∏ _i : Fin r, max RA 0 :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
        _ = (max RA 0) ^ r := by simp [Finset.prod_const]
    exact mul_le_mul e1 (mul_le_mul (hCA x hx0) (hCC x hx0) (abs_nonneg _) ((abs_nonneg _).trans (hCA x hx0)))
      (by positivity) (pow_nonneg (le_max_right _ _) _)
  · exact (hRA x hx (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) i).trans (le_max_left _ _)
def Hf (f : ℝ → ℝ) (R : ℝ) : ℝ := ∫ v in Set.Ici (0 : ℝ), v * f (R + v)
def skm (d : ℕ) (g : ℝ → ℝ) : Kern := if d = 0 then 0 else sk (d - 1) g
theorem Hf_N1 {f : ℝ → ℝ} (hf : N1 f) : N1 (Hf f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨R, hR⟩ := hf.supp
  have hzero : ∀ y, 0 ≤ y → ∀ v, 0 ≤ v → max R 0 < v → v * f (y + v) = 0 := by
    intro y hy v hv hvR
    by_contra hne
    have := hR _ (by linarith) (right_ne_zero_of_mul hne)
    linarith [le_max_left R 0]
  refine ⟨?_, ⟨max R 0 * max C 0 * max R 0, fun y hy => ?_⟩, ⟨R, fun y hy hne => ?_⟩⟩
  · have hm : Measurable fun p : ℝ × ℝ => p.2 * f (p.1 + p.2) :=
      measurable_snd.mul (hf.meas.comp (measurable_fst.add measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))).measurable
  · unfold Hf
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) (max R 0)) measurableSet_Ici
      Set.Icc_subset_Ici_self (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        simp only [Set.mem_Ici] at hv1
        simp only [Set.mem_Icc, not_and, not_le] at hv2
        exact hzero y hy v hv1 (hv2 hv1))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) (max R 0))
      (f := fun v => v * f (y + v)) (C := max R 0 * max C 0) measure_Icc_lt_top (fun v hv => by
        obtain ⟨hv1, hv2⟩ := hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv1]
        exact mul_le_mul hv2 ((hC _ (by linarith)).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [le_max_right R 0]),
      sub_zero] at h
    exact h
  · have : ∃ v, 0 ≤ v ∧ v * f (y + v) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (setIntegral_eq_zero_of_forall_eq_zero fun v hv => h v hv)
    obtain ⟨v, hv, hne'⟩ := this
    have := hR _ (by linarith) (right_ne_zero_of_mul hne')
    linarith
theorem sum_finset_succ {β : Type*} [AddCommMonoid β] (r : ℕ) (F : Finset (Fin (r + 1)) → β) :
    ∑ S : Finset (Fin (r + 1)), F S =
      ∑ S : Finset (Fin r), (F (S.map Fin.castSuccEmb) + F (insert (Fin.last r) (S.map Fin.castSuccEmb))) := by
  have hu : (Finset.univ : Finset (Fin (r + 1))) = insert (Fin.last r) (Finset.univ.map Fin.castSuccEmb) := by
    rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert]
  have hn : Fin.last r ∉ Finset.univ.map Fin.castSuccEmb := by simp
  have hre : ∀ G : Finset (Fin (r + 1)) → β, ∑ S ∈ (Finset.univ.map Fin.castSuccEmb).powerset, G S =
      ∑ S : Finset (Fin r), G (S.map Fin.castSuccEmb) := by
    intro G
    symm
    refine Finset.sum_nbij' (fun S => S.map Fin.castSuccEmb) (fun S => Finset.univ.filter fun i => Fin.castSucc i ∈ S)
      ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _))
    · intro S _; exact Finset.mem_univ _
    · intro S _
      ext x
      simp
    · intro S hS
      rw [Finset.mem_powerset] at hS
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (hS hy)
        exact ⟨x, hy, rfl⟩
    · intro S _; rfl
  rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert hn, hre, hre, ← Finset.sum_add_distrib]
theorem sums_map {r : ℕ} (S : Finset (Fin r)) (u : Fin r → ℝ) (v : ℝ) :
    ∑ x ∈ S.map Fin.castSuccEmb, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x ∧
    ∑ x ∈ (S.map Fin.castSuccEmb)ᶜ, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ Sᶜ, u x + v ∧
    ∑ x ∈ insert (Fin.last r) (S.map Fin.castSuccEmb), (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x + v ∧
    ∑ x ∈ (insert (Fin.last r) (S.map Fin.castSuccEmb))ᶜ, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ Sᶜ, u x := by
  have hn : Fin.last r ∉ S.map Fin.castSuccEmb := by simp
  have e1 : ∑ x ∈ S.map Fin.castSuccEmb, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x ∈ S, u x := by
    rw [Finset.sum_map]; simp
  have e3 : ∑ x ∈ insert (Fin.last r) (S.map Fin.castSuccEmb), (Fin.snoc u v : Fin (r + 1) → ℝ) x =
      ∑ x ∈ S, u x + v := by
    rw [Finset.sum_insert hn, e1]; simp; ring
  have tot : ∑ x, (Fin.snoc u v : Fin (r + 1) → ℝ) x = ∑ x, u x + v := by
    rw [Fin.sum_univ_castSucc]; simp
  have c1 := Finset.sum_compl_add_sum (S.map Fin.castSuccEmb) (Fin.snoc u v : Fin (r + 1) → ℝ)
  have c2 := Finset.sum_compl_add_sum (insert (Fin.last r) (S.map Fin.castSuccEmb)) (Fin.snoc u v : Fin (r + 1) → ℝ)
  have c3 := Finset.sum_compl_add_sum S u
  refine ⟨e1, ?_, e3, ?_⟩ <;> linarith
theorem cards_map {r : ℕ} (S : Finset (Fin r)) :
    (S.map Fin.castSuccEmb).card = S.card ∧ (S.map Fin.castSuccEmb)ᶜ.card = Sᶜ.card + 1 ∧
    (insert (Fin.last r) (S.map Fin.castSuccEmb)).card = S.card + 1 ∧
    (insert (Fin.last r) (S.map Fin.castSuccEmb))ᶜ.card = Sᶜ.card := by
  have hn : Fin.last r ∉ S.map Fin.castSuccEmb := by simp
  have h1 : (S.map Fin.castSuccEmb).card = S.card := Finset.card_map _
  have h2 : (insert (Fin.last r) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hn, h1]
  have h3 : S.card ≤ r := by simpa using Finset.card_le_univ S
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [Finset.card_compl, Finset.card_compl, h1]; simp; omega
  · rw [Finset.card_compl, Finset.card_compl, h2]; simp
theorem skm_right (d1 d2 : ℕ) (f1 g : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (sk d1 f1 * skm d2 g).f r u = ∑ S : Finset (Fin r),
      if S.card = d1 ∧ Sᶜ.card + 1 = d2 then f1 (∑ x ∈ S, u x) * g (∑ x ∈ Sᶜ, u x) else 0 := by
  unfold skm
  split_ifs with hd
  · rw [mul_zero, Kern.zero_f]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [if_neg (by omega)]
  · rw [skk_f]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : (S.card = d1 ∧ Sᶜ.card = d2 - 1) ↔ (S.card = d1 ∧ Sᶜ.card + 1 = d2) := by omega
    simp only [this]
theorem skm_left (d1 d2 : ℕ) (g f2 : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (skm d1 g * sk d2 f2).f r u = ∑ S : Finset (Fin r),
      if S.card + 1 = d1 ∧ Sᶜ.card = d2 then g (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x) else 0 := by
  unfold skm
  split_ifs with hd
  · rw [zero_mul, Kern.zero_f]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [if_neg (by omega)]
  · rw [skk_f]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : (S.card = d1 - 1 ∧ Sᶜ.card = d2) ↔ (S.card + 1 = d1 ∧ Sᶜ.card = d2) := by omega
    simp only [this]
theorem flat {f1 f2 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (d1 d2 r : ℕ) (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∫ v in Set.Ici (0 : ℝ), v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) =
      (sk d1 f1 * skm d2 (Hf f2)).f r u + (skm d1 (Hf f1) * sk d2 f2).f r u := by
  obtain ⟨C1, hC1⟩ := h1.bdd; obtain ⟨C2, hC2⟩ := h2.bdd
  obtain ⟨R1, hR1⟩ := h1.supp; obtain ⟨R2, hR2⟩ := h2.supp
  have hint : ∀ (f : ℝ → ℝ), N1 f → ∀ b, 0 ≤ b → ∀ c : ℝ, IntegrableOn (fun v => v * (c * f (b + v))) (Set.Ici 0) := by
    intro f hf b hb c
    obtain ⟨C, hC⟩ := hf.bdd; obtain ⟨R, hR⟩ := hf.supp
    refine integrableOn_Ici_1d (measurable_id.mul (measurable_const.mul (hf.meas.comp (measurable_const.add
      measurable_id)))) (C := max R 0 * (|c| * C)) (R := R) (fun v hv => ?_) (fun v hv hne => ?_)
    · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
      have hM : 0 ≤ max R 0 * (|c| * C) := mul_nonneg (le_max_right _ _) (mul_nonneg (abs_nonneg _) hC0)
      by_cases hfv : f (b + v) = 0
      · simp [hfv]; exact hM
      · have := hR _ (by linarith) hfv
        rw [abs_mul, abs_mul, abs_of_nonneg hv]
        exact mul_le_mul (by linarith [le_max_left R 0]) (mul_le_mul_of_nonneg_left (hC _ (by linarith))
          (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
    · have := hR _ (by linarith) (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
      linarith
  have hpt : ∀ v : ℝ, v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) = ∑ S : Finset (Fin r),
      ((if S.card = d1 ∧ Sᶜ.card + 1 = d2 then v * (f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x + v)) else 0) +
       (if S.card + 1 = d1 ∧ Sᶜ.card = d2 then v * (f2 (∑ x ∈ Sᶜ, u x) * f1 (∑ x ∈ S, u x + v)) else 0)) := by
    intro v
    rw [skk_f, sum_finset_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    obtain ⟨e1, e2, e3, e4⟩ := sums_map S u v
    obtain ⟨k1, k2, k3, k4⟩ := cards_map S
    rw [e1, e2, e3, e4, k1, k2, k3, k4, mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs <;> ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun S _ => by
    refine Integrable.add ?_ ?_
    · split_ifs
      · exact hint f2 h2 _ (Finset.sum_nonneg fun x _ => hu x) (f1 (∑ x ∈ S, u x))
      · exact integrable_zero _ _ _
    · split_ifs
      · exact hint f1 h1 _ (Finset.sum_nonneg fun x _ => hu x) (f2 (∑ x ∈ Sᶜ, u x))
      · exact integrable_zero _ _ _)]
  rw [skm_right, skm_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hb1 : 0 ≤ ∑ x ∈ Sᶜ, u x := Finset.sum_nonneg fun x _ => hu x
  have hb2 : 0 ≤ ∑ x ∈ S, u x := Finset.sum_nonneg fun x _ => hu x
  have i1 : Integrable (fun v => if S.card = d1 ∧ Sᶜ.card + 1 = d2 then
      v * (f1 (∑ x ∈ S, u x) * f2 (∑ x ∈ Sᶜ, u x + v)) else 0) (volume.restrict (Set.Ici 0)) := by
    split_ifs
    · exact (hint f2 h2 _ hb1 (f1 (∑ x ∈ S, u x)))
    · exact integrable_zero _ _ _
  have i2 : Integrable (fun v => if S.card + 1 = d1 ∧ Sᶜ.card = d2 then
      v * (f2 (∑ x ∈ Sᶜ, u x) * f1 (∑ x ∈ S, u x + v)) else 0) (volume.restrict (Set.Ici 0)) := by
    split_ifs
    · exact (hint f1 h1 _ hb2 (f2 (∑ x ∈ Sᶜ, u x)))
    · exact integrable_zero _ _ _
  rw [integral_add i1 i2]
  congr 1
  · split_ifs
    · rw [Hf, ← integral_const_mul]
      congr 1; funext v; ring
    · simp
  · split_ifs
    · rw [Hf, ← integral_mul_const]
      congr 1; funext v; ring
    · simp
theorem pair_integrable_skm_right {f1 g f3 f4 : ℝ → ℝ} (h1 : N1 f1) (hg : N1 g) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((sk d1 f1 * skm d2 g).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  unfold skm
  split_ifs
  · simp only [mul_zero, Kern.zero_f, zero_mul]; exact integrableOn_zero
  · exact pair_integrable h1 hg h3 h4 _ _ _ _ r
theorem pair_integrable_skm_left {g f2 f3 f4 : ℝ → ℝ} (hg : N1 g) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (d1 d2 d3 d4 r : ℕ) :
    IntegrableOn (fun u : Fin r → ℝ => (∏ i, u i) * ((skm d1 g * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u))
      (Set.Ici 0) := by
  unfold skm
  split_ifs
  · simp only [zero_mul, Kern.zero_f, mul_zero]; exact integrableOn_zero
  · exact pair_integrable hg h2 h3 h4 _ _ _ _ r
theorem off_int {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4) (d1 d2 d3 d4 r : ℕ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) *
        ((sk d1 f1 * sk d2 f2).f (r + 1) w * (sk d3 f3 * sk d4 f4).f r (Fin.init w)) =
      (∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
        ((sk d1 f1 * skm d2 (Hf f2)).f r u * (sk d3 f3 * sk d4 f4).f r u)) +
      ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
        ((skm d1 (Hf f1) * sk d2 f2).f r u * (sk d3 f3 * sk d4 f4).f r u) := by
  obtain ⟨CA, hCA⟩ := skk_bdd d1 d2 h1 h2 (r + 1)
  obtain ⟨CC, hCC⟩ := skk_bdd d3 d4 h3 h4 r
  obtain ⟨RA, hRA⟩ := skk_supp d1 d2 h1 h2 (r + 1)
  have hint : IntegrableOn (fun w : Fin (r + 1) → ℝ => (∏ i, w i) *
      ((sk d1 f1 * sk d2 f2).f (r + 1) w * (sk d3 f3 * sk d4 f4).f r (Fin.init w))) (Set.Ici 0) := by
    refine integrableOn_box ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul
      ((measurable_skk d1 d2 h1.meas h2.meas (r + 1)).mul
        ((measurable_skk d3 d4 h3.meas h4.meas r).comp (measurable_init r))))
      (C := (max RA 0) ^ (r + 1) * (CA * CC)) (R := max RA 0) (fun x hx => ?_) (fun x hx hne i => ?_)
    · rw [abs_mul, Finset.abs_prod, abs_mul]
      have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1
      have e1 : ∏ i, |x i| ≤ (max RA 0) ^ (r + 1) := by
        calc ∏ i, |x i| ≤ ∏ _i : Fin (r + 1), max RA 0 :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
                rw [abs_of_nonneg (hx i).1]; exact (hx i).2
          _ = (max RA 0) ^ (r + 1) := by simp [Finset.prod_const]
      exact mul_le_mul e1 (mul_le_mul (hCA x hx0) (hCC _ fun i => hx0 _) (abs_nonneg _)
        ((abs_nonneg _).trans (hCA x hx0))) (by positivity) (pow_nonneg (le_max_right _ _) _)
    · exact (hRA x hx (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) i).trans (le_max_left _ _)
  rw [splitLast _ hint]
  rw [← integral_add (pair_integrable_skm_right h1 (Hf_N1 h2) h3 h4 d1 d2 d3 d4 r)
    (pair_integrable_skm_left (Hf_N1 h1) h2 h3 h4 d1 d2 d3 d4 r)]
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  simp only [Set.mem_Ici] at hu
  have hu' : ∀ i, 0 ≤ u i := fun i => hu i
  have e : ∀ v : ℝ, (∏ i, (Fin.snoc u v : Fin (r + 1) → ℝ) i) *
      ((sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v) *
        (sk d3 f3 * sk d4 f4).f r (Fin.init (Fin.snoc u v : Fin (r + 1) → ℝ))) =
      ((∏ i, u i) * (sk d3 f3 * sk d4 f4).f r u) * (v * (sk d1 f1 * sk d2 f2).f (r + 1) (Fin.snoc u v)) := by
    intro v
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
    ring
  simp_rw [e]
  rw [integral_const_mul, flat h1 h2 d1 d2 r u hu']
  ring
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASKer
section Src_Distinct67_WPF_MomAA
namespace Distinct67.WPF.MAA
def mask64 : Nat := 18446744073709551615
noncomputable def fct (FT m : Nat) : Nat := Nat.land (Nat.shiftRight FT (Nat.mul 64 m)) mask64
noncomputable def cbN (FT n k : Nat) : Nat :=
  cond (Nat.ble k n) (Nat.div (fct FT n) (Nat.mul (fct FT k) (fct FT (Nat.sub n k)))) 0
abbrev Ex4 := Nat × Nat × Nat × Nat
abbrev Mono4 := Ex4 × Int
def eadd (a b : Ex4) : Ex4 :=
  (Nat.add a.1 b.1, Nat.add a.2.1 b.2.1, Nat.add a.2.2.1 b.2.2.1, Nat.add a.2.2.2 b.2.2.2)
def esum (a : Ex4) : Nat := Nat.add (Nat.add a.1 a.2.1) (Nat.add a.2.2.1 a.2.2.2)
noncomputable def lapp (p q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) q (fun a _ ih => a :: ih) p
noncomputable def pmulM (a : Mono4) (q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) [] (fun b _ ih => (eadd a.1 b.1, Int.mul a.2 b.2) :: ih) q
noncomputable def pmul (p q : List Mono4) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) [] (fun a _ ih => lapp (pmulM a q) ih) p
def izero (c : Int) : Bool := Int.casesOn (motive := fun _ => Bool) c (fun m => Nat.beq m 0) (fun _ => false)
noncomputable def lpoly (ua ub : Ex4) (cs : List Int) : List Mono4 :=
  List.rec (motive := fun _ => List Mono4) []
    (fun c _ ih => lapp (cond (izero c) [] [((0, 0, 0, 0), c)]) (pmul [(ua, 1), (ub, 1)] ih)) cs
def ux0 : Ex4 := (1, 0, 0, 0)
def ux1 : Ex4 := (0, 1, 0, 0)
def ux2 : Ex4 := (0, 0, 1, 0)
def ux3 : Ex4 := (0, 0, 0, 1)
noncomputable def qpoly (c1 c2 c3 c4 : List Int) : List Mono4 :=
  pmul (pmul (pmul (lpoly ux2 ux0 c1) (lpoly ux1 ux3 c2)) (lpoly ux2 ux1 c3)) (lpoly ux0 ux3 c4)
def ceN (m E : Nat) : Nat := cond (Nat.beq m 0) 0 (Nat.add (Nat.mul 2 m) E)
noncomputable def cfN (FT m E : Nat) : Nat :=
  cond (Nat.beq m 0) (cond (Nat.beq E 0) 1 0)
    (Nat.div (fct FT (Nat.add (Nat.sub (Nat.mul 2 m) 1) E)) (fct FT (Nat.sub (Nat.mul 2 m) 1)))
noncomputable def monoV (FT : Nat) (m : Ex4) (a : Mono4) : Int :=
  Int.mul a.2 (Int.ofNat (Nat.mul
    (Nat.mul (Nat.mul (cfN FT m.1 a.1.1) (cfN FT m.2.1 a.1.2.1))
      (Nat.mul (cfN FT m.2.2.1 a.1.2.2.1) (cfN FT m.2.2.2 a.1.2.2.2)))
    (Nat.mul (Nat.mul (cbN FT (Nat.add (ceN m.2.2.1 a.1.2.2.1) (ceN m.2.2.2 a.1.2.2.2)) (ceN m.2.2.1 a.1.2.2.1))
        (cbN FT (Nat.add (ceN m.1 a.1.1) (ceN m.2.1 a.1.2.1)) (ceN m.1 a.1.1)))
      (Nat.div (fct FT 18) (fct FT (Nat.add (Nat.add (ceN m.1 a.1.1) (ceN m.2.1 a.1.2.1))
        (Nat.add (ceN m.2.2.1 a.1.2.2.1) (ceN m.2.2.2 a.1.2.2.2))))))))
noncomputable def sumV (FT : Nat) (m : Ex4) (Q : List Mono4) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun a _ ih => Int.add (monoV FT m a) ih) Q
noncomputable def qOK (r : Nat) (Q : List Mono4) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Nat.ble (Nat.add (Nat.mul 2 r) (esum a.1)) 18 && ih) Q
abbrev LD := Nat × List Int × Nat
def mjN (d1 d2 d3 j : Nat) : Ex4 := (Nat.sub d1 j, Nat.sub d3 j, j, Nat.sub (Nat.add d2 j) d3)
noncomputable def evalJ (FT d1 d2 d3 : Nat) (Q : List Mono4) : Int :=
  Nat.rec (motive := fun _ => Int) 0
    (fun j ih => Int.add ih (cond (Nat.ble j d3)
      (Int.mul (Int.ofNat (Nat.mul (cbN FT d1 j) (cbN FT d2 (Nat.sub d3 j)))) (sumV FT (mjN d1 d2 d3 j) Q)) 0))
    (Nat.succ d1)
noncomputable def diagQ (FT : Nat) (W1 W2 V1 V2 : LD) (Q : List Mono4) : Int × Nat × Bool :=
  (evalJ FT W1.1 W2.1 V1.1 Q,
    Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1)) (fct FT 18)))
      (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)),
    Nat.ble (Nat.add W1.1 W2.1) 9 && qOK (Nat.add W1.1 W2.1) Q)
noncomputable def diagR (FT : Nat) (W1 W2 V1 V2 : LD) : Int × Nat × Bool :=
  diagQ FT W1 W2 V1 V2 (qpoly W1.2.1 W2.2.1 V1.2.1 V2.2.1)
noncomputable def lgetLD (L : List LD) (k : Nat) : LD :=
  List.rec (motive := fun _ => Nat → LD) (fun _ => (0, [1], 1))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => LD) k a (fun k' => ih k')) L k
def radd (x y : Int × Nat × Bool) : Int × Nat × Bool :=
  (Int.add (Int.mul x.1 (Int.ofNat y.2.1)) (Int.mul y.1 (Int.ofNat x.2.1)), Nat.mul x.2.1 y.2.1, x.2.2 && y.2.2)
def rneg (x : Int × Nat × Bool) : Int × Nat × Bool := (Int.neg x.1, x.2.1, x.2.2)
noncomputable def offR (FT : Nat) (lets flats : List LD) (a1 a2 c1 c2 : Nat) : Int × Nat × Bool :=
  rneg (radd
    (cond (Nat.beq (lgetLD lets a2).1 0) (0, 1, true)
      (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2)))
    (cond (Nat.beq (lgetLD lets a1).1 0) (0, 1, true)
      (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))))
noncomputable def pairR (FT : Nat) (lets flats : List LD) (a1 a2 c1 c2 : Nat) : Int × Nat × Bool :=
  let r := Nat.add (lgetLD lets a1).1 (lgetLD lets a2).1
  let s := Nat.add (lgetLD lets c1).1 (lgetLD lets c2).1
  cond (Nat.beq r s) (diagR FT (lgetLD lets a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))
    (cond (Nat.beq r (Nat.succ s)) (offR FT lets flats a1 a2 c1 c2)
      (cond (Nat.beq s (Nat.succ r)) (offR FT lets flats c1 c2 a1 a2) (0, 1, true)))
def wordIdx (w : List Nat) : Option (Nat × Nat) :=
  match w with
  | [a] => if a < 8 then some (0, a + 1) else none
  | [a, b] => if a < 8 ∧ b < 8 then some (a + 1, b + 1) else none
  | _ => none
def isJb (w : List Nat) : Bool := w.all fun i => decide (i % 28 < 4 ∨ 8 ≤ i % 28)
noncomputable def pairOK (FT : Nat) (lets flats : List LD) (D : Nat) (w w' : List Nat) (e : Int × Nat) : Bool :=
  match wordIdx w, wordIdx w' with
  | some p, some p' =>
    let v := pairR FT lets flats p.1 p.2 p'.1 p'.2
    v.2.2 && (!(Nat.beq v.2.1 0) && decide (e.1 * (2 ^ e.2 : Nat) * (v.2.1 : Int) = v.1 * (D : Int)))
  | _, _ => false
noncomputable def hdE (l : List (Int × Nat)) : Int × Nat :=
  List.casesOn (motive := fun _ => Int × Nat) l (0, 0) (fun a _ => a)
noncomputable def tlE (l : List (Int × Nat)) : List (Int × Nat) :=
  List.casesOn (motive := fun _ => List (Int × Nat)) l [] (fun _ t => t)
noncomputable def hdR (l : List (List (Int × Nat))) : List (Int × Nat) :=
  List.casesOn (motive := fun _ => List (Int × Nat)) l [] (fun a _ => a)
noncomputable def tlR (l : List (List (Int × Nat))) : List (List (Int × Nat)) :=
  List.casesOn (motive := fun _ => List (List (Int × Nat))) l [] (fun _ t => t)
noncomputable def rowOK (FT : Nat) (lets flats : List LD) (D : Nat) (w : List Nat) (ws : List (List Nat))
    (row : List (Int × Nat)) : Bool :=
  List.rec (motive := fun _ => List (Int × Nat) → Bool) (fun _ => true)
    (fun w' _ ih row => (isJb w || isJb w' || pairOK FT lets flats D w w' (hdE row)) && ih (tlE row)) ws row
noncomputable def tabOK (FT : Nat) (lets flats : List LD) (D : Nat) (ws : List (List Nat))
    (rows : List (List (Int × Nat))) : Bool :=
  List.rec (motive := fun _ => List (List (Int × Nat)) → Bool) (fun _ => true)
    (fun w ws' ih rows => rowOK FT lets flats D w (w :: ws') (hdR rows) && ih (tlR rows)) ws rows
end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAA
section Src_Distinct67_WPF_MomAAData
namespace Distinct67.WPF.MAA
noncomputable def factT : Nat := (nat_lit 391648101058386107590020612926182049786634919810161806367368976261184356210724221411888700951387278239776380793987345980185762679706801198670995939013646497718090952518703115040582798919031076331158779035798896303639689346100493947221965348681137541421011029304804106136197201527474026089418459335881816556842109705666123153826863926492911478646601956617091022849)
noncomputable def lets : List LD := [((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 1), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 2)), ((nat_lit 1), [(Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))], (nat_lit 3)), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 2), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 3), [(Int.ofNat (nat_lit 1))], (nat_lit 1)), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 4)), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 6))]
noncomputable def flats : List LD := [((nat_lit 0), [], (nat_lit 1)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 24)), ((nat_lit 0), [(Int.ofNat (nat_lit 19))], (nat_lit 144)), ((nat_lit 0), [(Int.ofNat (nat_lit 1))], (nat_lit 160)), ((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 2), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 1))], (nat_lit 8)), ((nat_lit 1), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 96)), ((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))], (nat_lit 144))]
end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAAData
section Src_Distinct67_WPF_MomAASPoly
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
def hev (cs : List ℤ) (x : ℝ) : ℝ := List.foldr (fun c acc => (c : ℝ) + x * acc) 0 cs
theorem hev_nil (x : ℝ) : hev [] x = 0 := rfl
theorem hev_cons (c : ℤ) (cs : List ℤ) (x : ℝ) : hev (c :: cs) x = c + x * hev cs x := rfl
theorem continuous_hev (cs : List ℤ) : Continuous (hev cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih =>
    show Continuous fun x => (c : ℝ) + x * hev cs x
    exact continuous_const.add (continuous_id.mul ih)
def fLD (L : LD) (y : ℝ) : ℝ := if y ≤ 1 / 2 then hev L.2.1 (2 * y) / L.2.2 else 0
theorem fLD_N1 (L : LD) : N1 (fLD L) := by
  have hc : Continuous fun y => hev L.2.1 (2 * y) / L.2.2 :=
    ((continuous_hev _).comp (continuous_const.mul continuous_id)).div_const _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Measurable.ite measurableSet_Iic hc.measurable measurable_const, ⟨max C 0, fun y hy => ?_⟩,
    ⟨1 / 2, fun y _ hne => ?_⟩⟩
  · unfold fLD
    split_ifs with h
    · have := hC y ⟨hy, h⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · simp
  · by_contra h
    exact hne (by rw [fLD, if_neg h])
def mev (a : Mono4) (x : Fin 4 → ℝ) : ℝ :=
  (a.2 : ℝ) * (x 0 ^ a.1.1 * x 1 ^ a.1.2.1 * x 2 ^ a.1.2.2.1 * x 3 ^ a.1.2.2.2)
def pev (p : List Mono4) (x : Fin 4 → ℝ) : ℝ := (p.map fun a => mev a x).sum
theorem pev_nil (x : Fin 4 → ℝ) : pev [] x = 0 := rfl
theorem pev_cons (a : Mono4) (p : List Mono4) (x : Fin 4 → ℝ) : pev (a :: p) x = mev a x + pev p x := by
  simp [pev]
theorem pev_lapp (p q : List Mono4) (x : Fin 4 → ℝ) : pev (lapp p q) x = pev p x + pev q x := by
  induction p with
  | nil => simp [lapp, pev_nil]
  | cons a p ih =>
    show pev (a :: lapp p q) x = _
    rw [pev_cons, pev_cons, ih]; ring
theorem mev_eadd (a b : Mono4) (x : Fin 4 → ℝ) : mev (eadd a.1 b.1, Int.mul a.2 b.2) x = mev a x * mev b x := by
  simp only [mev, eadd, Nat.add_eq, Int.mul_def]
  push_cast
  ring
theorem pev_pmulM (a : Mono4) (q : List Mono4) (x : Fin 4 → ℝ) : pev (pmulM a q) x = mev a x * pev q x := by
  induction q with
  | nil => simp [pmulM, pev_nil]
  | cons b q ih =>
    show pev ((eadd a.1 b.1, Int.mul a.2 b.2) :: pmulM a q) x = _
    rw [pev_cons, pev_cons, ih, mev_eadd]; ring
theorem pev_pmul (p q : List Mono4) (x : Fin 4 → ℝ) : pev (pmul p q) x = pev p x * pev q x := by
  induction p with
  | nil => simp [pmul, pev_nil]
  | cons a p ih =>
    show pev (lapp (pmulM a q) (pmul p q)) x = _
    rw [pev_lapp, pev_pmulM, ih, pev_cons]; ring
theorem izero_iff (c : ℤ) : izero c = true ↔ c = 0 := by
  cases c with
  | ofNat m => simp [izero, Nat.beq_eq_true_eq]
  | negSucc m => simp [izero]
theorem pev_lpoly (ua ub : Ex4) (cs : List ℤ) (x : Fin 4 → ℝ) :
    pev (lpoly ua ub cs) x = hev cs (mev (ua, 1) x + mev (ub, 1) x) := by
  induction cs with
  | nil => simp [lpoly, pev_nil, hev_nil]
  | cons c cs ih =>
    show pev (lapp (cond (izero c) [] [((0, 0, 0, 0), c)]) (pmul [(ua, 1), (ub, 1)] (lpoly ua ub cs))) x = _
    rw [pev_lapp, pev_pmul, ih, hev_cons, pev_cons, pev_cons, pev_nil]
    have h1 : pev (cond (izero c) [] [((0, 0, 0, 0), c)]) x = c := by
      cases h : izero c
      · simp [pev, mev]
      · rw [(izero_iff c).mp h]; simp [pev_nil]
    rw [h1]
    ring
theorem pev_qpoly (c1 c2 c3 c4 : List ℤ) (x : Fin 4 → ℝ) :
    pev (qpoly c1 c2 c3 c4) x =
      hev c1 (x 2 + x 0) * hev c2 (x 1 + x 3) * hev c3 (x 2 + x 1) * hev c4 (x 0 + x 3) := by
  simp only [qpoly, pev_pmul, pev_lpoly, mev, ux0, ux1, ux2, ux3]
  simp
theorem ind_and (p q : Prop) [Decidable p] [Decidable q] : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem fLD_eq (L : LD) (y : ℝ) : fLD L y = ind (y ≤ 1 / 2) * (hev L.2.1 (2 * y) / L.2.2) := by
  unfold fLD ind; split_ifs <;> simp
theorem Phi_fLD (L1 L2 L3 L4 : LD) (s : Fin 4 → ℝ) :
    Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4) s = chi (1 / 2) s *
      (pev (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) (fun k => 2 * s k) /
        ((L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2)) := by
  rw [Phi, chi, fLD_eq, fLD_eq, fLD_eq, fLD_eq, pev_qpoly, ind_and, ind_and, ind_and]
  simp only [mul_add]
  by_cases h1 : (L1.2.2 : ℝ) = 0
  · simp [h1]
  by_cases h2 : (L2.2.2 : ℝ) = 0
  · simp [h2]
  by_cases h3 : (L3.2.2 : ℝ) = 0
  · simp [h3]
  by_cases h4 : (L4.2.2 : ℝ) = 0
  · simp [h4]
  field_simp
def mq (E : Ex4) (s : Fin 4 → ℝ) : ℝ := chi (1 / 2) s * (s 0 ^ E.1 * s 1 ^ E.2.1 * s 2 ^ E.2.2.1 * s 3 ^ E.2.2.2)
theorem measurable_chi (θ : ℝ) : Measurable (chi θ) := by
  have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
  exact Measurable.ite (((measurableSet_le ((m 2).add (m 0)) measurable_const).inter
      ((measurableSet_le ((m 1).add (m 3)) measurable_const).inter
      ((measurableSet_le ((m 2).add (m 1)) measurable_const).inter
      (measurableSet_le ((m 0).add (m 3)) measurable_const))))) measurable_const measurable_const
theorem mq_nice (E : Ex4) : Nice (mq E) := by
  have m := fun i : Fin 4 => measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i
  have hc : ∀ s : Fin 4 → ℝ, (∀ k, 0 ≤ s k) → chi (1 / 2) s ≠ 0 → ∀ k, s k ≤ 1 / 2 := by
    intro s hs hne k
    have h : s 2 + s 0 ≤ 1 / 2 ∧ s 1 + s 3 ≤ 1 / 2 ∧ s 2 + s 1 ≤ 1 / 2 ∧ s 0 + s 3 ≤ 1 / 2 := by
      by_contra h; exact hne (by rw [chi, ind, if_neg h])
    have p0 := hs 0; have p1 := hs 1; have p2 := hs 2; have p3 := hs 3
    obtain ⟨c1, c2, c3, c4⟩ := h
    fin_cases k
    · show s 0 ≤ 1 / 2; linarith
    · show s 1 ≤ 1 / 2; linarith
    · show s 2 ≤ 1 / 2; linarith
    · show s 3 ≤ 1 / 2; linarith
  refine ⟨(measurable_chi _).mul (by fun_prop), ⟨1, fun s hs => ?_⟩, ⟨1 / 2, fun s hs hne k => ?_⟩⟩
  · unfold mq
    by_cases h : chi (1 / 2) s = 0
    · rw [h, zero_mul, abs_zero]; norm_num
    · have hk := hc s hs h
      have b : ∀ (k : Fin 4) (e : ℕ), |s k ^ e| ≤ 1 := fun k e => by
        rw [abs_pow, abs_of_nonneg (hs k)]
        exact pow_le_one₀ (hs k) (by linarith [hk k])
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 := abs_ind_le (s 2 + s 0 ≤ 1 / 2 ∧ s 1 + s 3 ≤ 1 / 2 ∧ s 2 + s 1 ≤ 1 / 2 ∧ s 0 + s 3 ≤ 1 / 2)
      have := mul_le_mul (mul_le_mul (mul_le_mul (b 0 E.1) (b 1 E.2.1) (abs_nonneg _) zero_le_one)
        (b 2 E.2.2.1) (abs_nonneg _) (by norm_num)) (b 3 E.2.2.2) (abs_nonneg _) (by norm_num)
      simp only [mul_one] at this
      calc _ ≤ 1 * 1 := mul_le_mul h1 this (by positivity) zero_le_one
        _ = 1 := by norm_num
  · exact hc s hs (left_ne_zero_of_mul hne) k
theorem chi_pev (Q : List Mono4) (s : Fin 4 → ℝ) :
    chi (1 / 2) s * pev Q (fun k => 2 * s k) = (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum := by
  induction Q with
  | nil => simp [pev_nil]
  | cons a Q ih =>
    rw [pev_cons, mul_add, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [mev, mq, esum, Nat.add_eq]
    ring
theorem Dop_list (m : Fin 4 → ℕ) (Q : List Mono4) :
    IntegrableOn (fun t : Fin 4 → ℝ => (∏ k, nw (ce (m k)) (t k)) *
        (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum) (Set.Ici 0) ∧
      Dop m (fun s => (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum) =
        (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * Dop m (mq a.1)).sum := by
  induction Q with
  | nil => simp [Dop, integrableOn_zero]
  | cons a Q ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ha := (dop_integrable m (mq_nice a.1)).const_mul ((a.2 : ℝ) * 2 ^ esum a.1)
    have e : ∀ t : Fin 4 → ℝ, (∏ k, nw (ce (m k)) (t k)) *
        ((a :: Q).map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum =
        (a.2 : ℝ) * 2 ^ esum a.1 * ((∏ k, nw (ce (m k)) (t k)) * mq a.1 (fun k => sv (ce (m k)) (t k))) +
        (∏ k, nw (ce (m k)) (t k)) *
          (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 (fun k => sv (ce (m k)) (t k))).sum := by
      intro t; simp only [List.map_cons, List.sum_cons]; ring
    refine ⟨?_, ?_⟩
    · simp_rw [e]; exact ha.add ih1
    · rw [Dop]
      simp_rw [e]
      rw [integral_add ha ih1, integral_const_mul]
      simp only [List.map_cons, List.sum_cons]
      rw [← ih2]
      rfl
def eP (m : Fin 4 → ℕ) (E : Ex4) : Fin 4 → ℕ :=
  ![ceN (m 0) E.1, ceN (m 1) E.2.1, ceN (m 2) E.2.2.1, ceN (m 3) E.2.2.2]
def cfR (m E : ℕ) : ℝ :=
  if m = 0 then (if E = 0 then 1 else 0) else ((2 * m - 1 + E).factorial : ℝ) / ((2 * m - 1).factorial : ℝ)
theorem ceN_zero (E : ℕ) : ceN 0 E = 0 := rfl
theorem ceN_succ (n E : ℕ) : ceN (n + 1) E = 2 * (n + 1) + E := rfl
theorem cell_id (m E : ℕ) (t : ℝ) :
    nw (ce m) t * sv (ce m) t ^ E = cfR m E * nw (ceN m E) t ∧ sv (ce m) t = sv (ceN m E) t := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have hc : ce 0 = 0 := rfl
    rw [hc, ceN_zero]
    refine ⟨?_, rfl⟩
    simp only [sv, cfR, if_true]
    rcases Nat.eq_zero_or_pos E with hE | hE
    · subst hE; simp
    · simp [hE.ne', zero_pow hE.ne']
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : ce (n + 1) = (2 * n + 1) + 1 := by simp [ce]; ring
    have h2 : ceN (n + 1) E = (2 * n + 1 + E) + 1 := by rw [ceN_succ]; ring
    rw [h1, h2, sv_of_ne (Nat.succ_ne_zero _), sv_of_ne (Nat.succ_ne_zero _)]
    refine ⟨?_, rfl⟩
    simp only [nw, cfR, Nat.succ_ne_zero, if_false]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    have a1 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    have a2 : ((2 * n + 1 + E).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
theorem Dop_mono (m : Fin 4 → ℕ) (E : Ex4) :
    Dop m (mq E) = cfR (m 0) E.1 * cfR (m 1) E.2.1 * cfR (m 2) E.2.2.1 * cfR (m 3) E.2.2.2 * MQ (1 / 2) (eP m E) := by
  rw [Dop, MQ, ← integral_const_mul]
  congr 1
  funext t
  obtain ⟨a0, b0⟩ := cell_id (m 0) E.1 (t 0)
  obtain ⟨a1, b1⟩ := cell_id (m 1) E.2.1 (t 1)
  obtain ⟨a2, b2⟩ := cell_id (m 2) E.2.2.1 (t 2)
  obtain ⟨a3, b3⟩ := cell_id (m 3) E.2.2.2 (t 3)
  have hs : (fun k => sv (ce (m k)) (t k)) = fun k => sv (eP m E k) (t k) := by
    funext k
    fin_cases k
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  have e0 : eP m E 0 = ceN (m 0) E.1 := rfl
  have e1 : eP m E 1 = ceN (m 1) E.2.1 := rfl
  have e2 : eP m E 2 = ceN (m 2) E.2.2.1 := rfl
  have e3 : eP m E 3 = ceN (m 3) E.2.2.2 := rfl
  simp only [mq]
  rw [hs, Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, e3]
  set X := chi (1 / 2) (fun k => sv (eP m E k) (t k))
  calc _ = (nw (ce (m 0)) (t 0) * sv (ce (m 0)) (t 0) ^ E.1) * (nw (ce (m 1)) (t 1) * sv (ce (m 1)) (t 1) ^ E.2.1) *
        (nw (ce (m 2)) (t 2) * sv (ce (m 2)) (t 2) ^ E.2.2.1) *
        (nw (ce (m 3)) (t 3) * sv (ce (m 3)) (t 3) ^ E.2.2.2) * X := by ring
    _ = _ := by rw [a0, a1, a2, a3]; ring
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem beq_zero (E : ℕ) : Nat.beq E 0 = decide (E = 0) := by cases E <;> rfl
def FTok (FT : ℕ) : Prop := ∀ m, m ≤ 18 → fct FT m = m.factorial
theorem cbN_eq {FT : ℕ} (h : FTok FT) {n k : ℕ} (hn : n ≤ 18) (hk : k ≤ 18) : cbN FT n k = n.choose k := by
  unfold cbN
  simp only [nsub, ndiv, nmul]
  rcases le_or_gt k n with hkn | hkn
  · rw [show Nat.ble k n = true from Nat.ble_eq.mpr hkn, cond_true, h n hn, h k hk, h (n - k) (by omega),
      Nat.choose_eq_factorial_div_factorial hkn]
  · have hb : Nat.ble k n = false := by
      cases h' : Nat.ble k n
      · rfl
      · exact absurd (Nat.ble_eq.mp h') (by omega)
    rw [hb, cond_false, Nat.choose_eq_zero_of_lt hkn]
theorem cfN_eq {FT : ℕ} (h : FTok FT) (m E : ℕ) (hb : 2 * m + E ≤ 19) : (cfN FT m E : ℝ) = cfR m E := by
  unfold cfN cfR
  simp only [nsub, ndiv, nmul, nadd, beq_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    by_cases hE : E = 0 <;> simp [hE]
  · simp only [hm.ne', decide_false, cond_false, if_false]
    rw [h _ (by omega), h _ (by omega)]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]
def toF (m : Ex4) : Fin 4 → ℕ := ![m.1, m.2.1, m.2.2.1, m.2.2.2]
theorem ceN_le (m E : ℕ) : ceN m E ≤ 2 * m + E := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [ceN_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [ceN_succ]
theorem monoV_eq {FT : ℕ} (hFT : FTok FT) (m : Ex4) (a : Mono4) {r : ℕ}
    (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r) (hb : 2 * r + esum a.1 ≤ 18) :
    (a.2 : ℝ) * 2 ^ esum a.1 * Dop (toF m) (mq a.1) = (monoV FT m a : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ)) := by
  obtain ⟨m0, m1, m2, m3⟩ := m
  obtain ⟨⟨E0, E1, E2, E3⟩, c⟩ := a
  simp only at hr hb ⊢
  simp only [esum, nadd] at hb ⊢
  have l0 := ceN_le m0 E0; have l1 := ceN_le m1 E1; have l2 := ceN_le m2 E2; have l3 := ceN_le m3 E3
  have q0 : (cfN FT m0 E0 : ℝ) = cfR m0 E0 := cfN_eq hFT m0 E0 (by omega)
  have q1 : (cfN FT m1 E1 : ℝ) = cfR m1 E1 := cfN_eq hFT m1 E1 (by omega)
  have q2 : (cfN FT m2 E2 : ℝ) = cfR m2 E2 := cfN_eq hFT m2 E2 (by omega)
  have q3 : (cfN FT m3 E3 : ℝ) = cfR m3 E3 := cfN_eq hFT m3 E3 (by omega)
  have hn : ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3) ≤ 18 := by omega
  have c1 : cbN FT (ceN m2 E2 + ceN m3 E3) (ceN m2 E2) = (ceN m2 E2 + ceN m3 E3).choose (ceN m2 E2) :=
    cbN_eq hFT (by omega) (by omega)
  have c2 : cbN FT (ceN m0 E0 + ceN m1 E1) (ceN m0 E0) = (ceN m0 E0 + ceN m1 E1).choose (ceN m0 E0) :=
    cbN_eq hFT (by omega) (by omega)
  have f18 : fct FT 18 / fct FT (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)) =
      Nat.factorial 18 / (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial := by
    rw [hFT 18 le_rfl, hFT _ hn]
  have hd : (((Nat.factorial 18 / (ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial : ℕ)) : ℝ) =
      (Nat.factorial 18 : ℝ) / ((ceN m0 E0 + ceN m1 E1 + (ceN m2 E2 + ceN m3 E3)).factorial : ℝ) :=
    Nat.cast_div (Nat.factorial_dvd_factorial hn) (by positivity)
  rw [Dop_mono, MQ_eq _ (by norm_num)]
  simp only [toF, eP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [monoV, nmul, nadd, ndiv, imul, Int.ofNat_eq_natCast]
  rw [c1, c2, f18]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [q0, q1, q2, q3, hd]
  set e0 := ceN m0 E0; set e1 := ceN m1 E1; set e2 := ceN m2 E2; set e3 := ceN m3 E3
  by_cases g : (m0 ≠ 0 ∨ E0 = 0) ∧ (m1 ≠ 0 ∨ E1 = 0) ∧ (m2 ≠ 0 ∨ E2 = 0) ∧ (m3 ≠ 0 ∨ E3 = 0)
  · have hc : ∀ (mm EE : ℕ), (mm ≠ 0 ∨ EE = 0) → ceN mm EE = 2 * mm + EE := by
      intro mm EE h
      rcases Nat.eq_zero_or_pos mm with hm | hm
      · subst hm; rcases h with h | h
        · exact absurd rfl h
        · subst h; rfl
      · obtain ⟨n, rfl⟩ : ∃ n, mm = n + 1 := ⟨mm - 1, by omega⟩
        rw [ceN_succ]
    obtain ⟨g0, g1, g2, g3⟩ := g
    have hs : e0 + e1 + e2 + e3 = 2 * r + (E0 + E1 + (E2 + E3)) := by
      rw [show e0 = 2 * m0 + E0 from hc _ _ g0, show e1 = 2 * m1 + E1 from hc _ _ g1,
        show e2 = 2 * m2 + E2 from hc _ _ g2, show e3 = 2 * m3 + E3 from hc _ _ g3]
      omega
    rw [show e0 + e1 + (e2 + e3) = e0 + e1 + e2 + e3 by ring, hs, pow_add (1 / 2 : ℝ), pow_mul]
    have h18 : (Nat.factorial 18 : ℝ) ≠ 0 := by positivity
    have hf : ((2 * r + (E0 + E1 + (E2 + E3))).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (E0 + E1 + (E2 + E3)) * (1 / 2) ^ (E0 + E1 + (E2 + E3)) = 1 := by
      rw [← mul_pow]; norm_num
    have h4 : ((1 / 2 : ℝ) ^ 2) ^ r = 1 / 4 ^ r := by
      rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]
    rw [h4]
    calc _ = (c : ℝ) * (2 ^ (E0 + E1 + (E2 + E3)) * (1 / 2) ^ (E0 + E1 + (E2 + E3))) *
          (cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 * (((e2 + e3).choose e2 : ℕ) : ℝ) *
            (((e0 + e1).choose e0 : ℕ) : ℝ) / 4 ^ r / ((2 * r + (E0 + E1 + (E2 + E3))).factorial : ℝ)) := by ring
      _ = _ := by rw [h2]; field_simp
  · have z : cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 = 0 := by
      have hz : ∀ (mm EE : ℕ), ¬ (mm ≠ 0 ∨ EE = 0) → cfR mm EE = 0 := by
        intro mm EE h
        push Not at h
        simp [cfR, h.1, h.2]
      simp only [not_and_or] at g
      rcases g with g | g | g | g
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
      · rw [hz _ _ g]; ring
    have z' : cfR m0 E0 * cfR m1 E1 * (cfR m2 E2 * cfR m3 E3) = 0 := by rw [← z]; ring
    rw [z']
    simp only [zero_mul, mul_zero, zero_div]
    rw [show cfR m0 E0 * cfR m1 E1 * cfR m2 E2 * cfR m3 E3 = 0 from z]
    ring
theorem qOK_iff (r : ℕ) (Q : List Mono4) : qOK r Q = true ↔ ∀ a ∈ Q, 2 * r + esum a.1 ≤ 18 := by
  induction Q with
  | nil => simp [qOK]
  | cons a Q ih =>
    show (Nat.ble (Nat.add (Nat.mul 2 r) (esum a.1)) 18 && qOK r Q) = true ↔ _
    rw [Bool.and_eq_true, ih, nadd, nmul, Nat.ble_eq]
    simp
theorem sumV_eq {FT : ℕ} (hFT : FTok FT) (m : Ex4) {r : ℕ} (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r)
    (Q : List Mono4) (hQ : qOK r Q = true) :
    (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * Dop (toF m) (mq a.1)).sum =
      (sumV FT m Q : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ)) := by
  rw [qOK_iff] at hQ
  induction Q with
  | nil => simp [sumV]
  | cons a Q ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => hQ b (List.mem_cons_of_mem _ hb)),
      monoV_eq hFT m a hr (hQ a List.mem_cons_self)]
    show _ = ((Int.add (monoV FT m a) (sumV FT m Q) : ℤ) : ℝ) / _
    rw [iadd]
    push_cast
    ring
theorem Dop_const_mul {K : ℕ} (m : Fin K → ℕ) (c : ℝ) (Φ : (Fin K → ℝ) → ℝ) :
    Dop m (fun s => c * Φ s) = c * Dop m Φ := by
  unfold Dop
  rw [← integral_const_mul]
  congr 1; funext t; ring
theorem Dop_Phi {FT : ℕ} (hFT : FTok FT) (m : Ex4) {r : ℕ} (hr : m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = r)
    (L1 L2 L3 L4 : LD) (hQ : qOK r (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) = true) :
    Dop (toF m) (Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4)) =
      (sumV FT m (qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1) : ℝ) /
        (4 ^ r * (Nat.factorial 18 : ℝ) * ((L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2)) := by
  set Q := qpoly L1.2.1 L2.2.1 L3.2.1 L4.2.1
  set D : ℝ := (L1.2.2 : ℝ) * L2.2.2 * L3.2.2 * L4.2.2
  have h1 : Phi (fLD L1) (fLD L2) (fLD L3) (fLD L4) =
      fun s => D⁻¹ * (Q.map fun a => (a.2 : ℝ) * 2 ^ esum a.1 * mq a.1 s).sum := by
    funext s
    rw [Phi_fLD, ← chi_pev]
    ring
  rw [h1, Dop_const_mul, (Dop_list (toF m) Q).2, sumV_eq hFT m hr Q hQ]
  ring
theorem nrec_sum (n : ℕ) (g : ℕ → ℤ) :
    (Nat.rec (motive := fun _ => ℤ) 0 (fun j ih => Int.add ih (g j)) n : ℤ) = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl
theorem diag_sound {FT : ℕ} (hFT : FTok FT) (W1 W2 V1 V2 : LD) {r : ℕ} (hr : W1.1 + W2.1 = r)
    (hr' : V1.1 + V2.1 = r) (hok : (diagR FT W1 W2 V1 V2).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((sk W1.1 (fLD W1) * sk W2.1 (fLD W2)).f r u *
      (sk V1.1 (fLD V1) * sk V2.1 (fLD V2)).f r u) =
      (r.factorial : ℝ) * ((diagR FT W1 W2 V1 V2).1 : ℝ) / ((diagR FT W1 W2 V1 V2).2.1 : ℝ) := by
  set Q := qpoly W1.2.1 W2.2.1 V1.2.1 V2.2.1 with hQdef
  have hok' : Nat.ble (W1.1 + W2.1) 9 = true ∧ qOK (W1.1 + W2.1) Q = true := by
    simpa [diagR, diagQ, nadd, Bool.and_eq_true] using hok
  have hr9 : r ≤ 9 := by rw [← hr]; exact Nat.ble_eq.mp hok'.1
  have hqok : qOK r Q = true := by rw [← hr]; exact hok'.2
  rw [diag_int (fLD_N1 W1) (fLD_N1 W2) (fLD_N1 V1) (fLD_N1 V2) hr hr']
  set D : ℝ := (W1.2.2 : ℝ) * W2.2.2 * V1.2.2 * V2.2.2
  have hterm : ∀ j ∈ Finset.range (W1.1 + 1),
      (if j ≤ V1.1 then (((W1.1.choose j * W2.1.choose (V1.1 - j) : ℕ)) : ℝ) else 0) *
        Dop (mj W1.1 W2.1 V1.1 j) (Phi (fLD W1) (fLD W2) (fLD V1) (fLD V2)) =
      (((if j ≤ V1.1 then (((cbN FT W1.1 j * cbN FT W2.1 (V1.1 - j) : ℕ) : ℤ) * sumV FT (mjN W1.1 W2.1 V1.1 j) Q)
        else 0 : ℤ)) : ℝ) / (4 ^ r * (Nat.factorial 18 : ℝ) * D) := by
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hj3
    · have c1 : cbN FT W1.1 j = W1.1.choose j := cbN_eq hFT (by omega) (by omega)
      have c2 : cbN FT W2.1 (V1.1 - j) = W2.1.choose (V1.1 - j) := cbN_eq hFT (by omega) (by omega)
      rw [c1, c2]
      by_cases hz : W2.1.choose (V1.1 - j) = 0
      · simp [hz]
      · have hle : V1.1 - j ≤ W2.1 := by
          by_contra h; exact hz (Nat.choose_eq_zero_of_lt (by omega))
        have hm : (mjN W1.1 W2.1 V1.1 j).1 + (mjN W1.1 W2.1 V1.1 j).2.1 + (mjN W1.1 W2.1 V1.1 j).2.2.1 +
            (mjN W1.1 W2.1 V1.1 j).2.2.2 = r := by
          simp only [mjN, nsub, nadd]; omega
        have e : mj W1.1 W2.1 V1.1 j = toF (mjN W1.1 W2.1 V1.1 j) := rfl
        rw [e, Dop_Phi hFT _ hm W1 W2 V1 V2 hqok]
        push_cast
        ring
    · simp
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j hj => by rw [hterm j hj], ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [← Int.cast_sum]
  have hev : (diagR FT W1 W2 V1 V2).1 = ∑ j ∈ Finset.range (W1.1 + 1),
      (if j ≤ V1.1 then (((cbN FT W1.1 j * cbN FT W2.1 (V1.1 - j) : ℕ) : ℤ) * sumV FT (mjN W1.1 W2.1 V1.1 j) Q)
        else 0) := by
    show evalJ FT W1.1 W2.1 V1.1 Q = _
    unfold evalJ
    refine (nrec_sum (W1.1 + 1) _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ≤ V1.1
    · simp [hj, Nat.ble_eq.mpr hj, imul, nmul, nsub]
    · have : Nat.ble j V1.1 = false := by
        cases h' : Nat.ble j V1.1
        · rfl
        · exact absurd (Nat.ble_eq.mp h') hj
      simp [hj, this]
  have hden : ((diagR FT W1 W2 V1 V2).2.1 : ℝ) =
      (W1.1.factorial : ℝ) * W2.1.factorial * (4 ^ r * (Nat.factorial 18 : ℝ)) * D := by
    show ((Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1))
      (fct FT 18))) (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)) : ℕ) : ℝ) = _
    simp only [nmul, nadd]
    rw [hFT _ (by omega), hFT _ (by omega), hFT 18 le_rfl, show Nat.pow 4 (W1.1 + W2.1) = 4 ^ r by rw [hr]; rfl]
    push_cast
    simp only [D]
    ring
  rw [hev, hden]
  have hc : ((r.choose W1.1 : ℕ) : ℝ) = (r.factorial : ℝ) / ((W1.1.factorial : ℝ) * W2.1.factorial) := by
    rw [← hr, choose_real']
  rw [hc]
  ring
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASPoly
section Src_Distinct67_WPF_MomAASLet
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
def KEq (K L : Kern) : Prop := ∀ r (u : Fin r → ℝ), (∀ i, 0 < u i) → K.f r u = L.f r u
theorem KEq.mul {K K' L L' : Kern} (h1 : KEq K K') (h2 : KEq L L') : KEq (K * L) (K' * L') := by
  intro r u hu
  rw [Kern.mul_f, Kern.mul_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [h1 S.card (Kern.restrict u S) (fun i => hu _), h2 Sᶜ.card (Kern.restrict u Sᶜ) (fun i => hu _)]
theorem KEq.single {d : ℕ} {F G : (Fin d → ℝ) → ℝ} (h : ∀ v, (∀ i, 0 < v i) → F v = G v) :
    KEq (Kern.single d F) (Kern.single d G) := by
  intro r u hu
  unfold Kern.single
  simp only
  split_ifs with hr
  · exact h _ fun i => hu _
  · rfl
theorem KEq.refl (K : Kern) : KEq K K := fun _ _ _ => rfl
theorem setIntegral_KEq {r : ℕ} {A A' C C' : Kern} (hA : KEq A A') (hC : KEq C C') :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * (A.f r u * C.f r u) =
      ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * (A'.f r u * C'.f r u) := by
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  by_cases hpos : ∀ i, 0 < u i
  · rw [hA _ _ hpos, hC _ _ hpos]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have : u i = 0 := le_antisymm hi (hu i)
    simp [Finset.prod_eq_zero (Finset.mem_univ i) this]
theorem setIntegral_KEq_succ {r : ℕ} {A A' C C' : Kern} (hA : KEq A A') (hC : KEq C C') :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) * (A.f (r + 1) w * C.f r (Fin.init w)) =
      ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) * (A'.f (r + 1) w * C'.f r (Fin.init w)) := by
  refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
  by_cases hpos : ∀ i, 0 < u i
  · rw [hA _ _ hpos, hC r (Fin.init u) (fun i => hpos _)]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have : u i = 0 := le_antisymm hi (hu i)
    simp [Finset.prod_eq_zero (Finset.mem_univ i) this]
def skL (L : LD) : Kern := sk L.1 (fLD L)
theorem one_KEq : KEq 1 (skL (lgetLD lets 0)) := by
  rw [show lgetLD lets 0 = (0, [1], 1) from rfl]
  intro r u _
  rw [Kern.one_f]
  show _ = (if h : r = 0 then _ else 0)
  split_ifs with hr
  · subst hr; simp [fLD, hev]
  · rfl
theorem onHalf_pos {σ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) : onHalf σ x = if x ≤ 1 / 2 then σ x else 0 := by
  unfold onHalf; simp [hx]
theorem onSimplex_pos {d : ℕ} {K : (Fin d → ℝ) → ℝ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    onSimplex K v = if ∑ i, v i ≤ 1 / 2 then K v else 0 := by
  unfold onSimplex
  have : ∀ i, 0 ≤ v i := fun i => (hv i).le
  simp [this]
theorem letter_KEq (l : ℕ) (hl : l < 8) : KEq (letterOf l).kern (skL (lgetLD lets (l + 1))) := by
  interval_cases l
  · rw [show letterOf 0 = letterY from rfl, show lgetLD lets (0 + 1) = (1, [1], 1) from rfl]
    simp only [letterY, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    simp [fLD, hev]
  · rw [show letterOf 1 = letterX from rfl, show lgetLD lets (1 + 1) = (1, [0, 1], 2) from rfl]
    simp only [letterX, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 2 = letterP from rfl, show lgetLD lets (2 + 1) = (1, [3, 1, -1], 3) from rfl]
    simp only [letterP, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 3 = letterK from rfl, show lgetLD lets (3 + 1) = (1, [0, 0, 0, 1], 8) from rfl]
    simp only [letterK, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onHalf_pos (hv 0)]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_one]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 4 = letterS from rfl, show lgetLD lets (4 + 1) = (2, [1], 1) from rfl]
    simp only [letterS, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    simp [fLD, hev]
  · rw [show letterOf 5 = letterT from rfl, show lgetLD lets (5 + 1) = (3, [1], 1) from rfl]
    simp only [letterT, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    simp [fLD, hev]
  · rw [show letterOf 6 = letterV from rfl, show lgetLD lets (6 + 1) = (2, [0, 1], 4) from rfl]
    simp only [letterV, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_two]
    split_ifs <;> push_cast <;> ring
  · rw [show letterOf 7 = letterA from rfl, show lgetLD lets (7 + 1) = (3, [0, 1], 6) from rfl]
    simp only [letterA, Letter.kern, skL, sk]
    refine KEq.single fun v hv => ?_
    rw [onSimplex_pos hv]
    dsimp only [fLD]
    simp only [hev_cons, hev_nil, Fin.sum_univ_three]
    split_ifs <;> push_cast <;> ring
theorem ldeg_eq (l : ℕ) (hl : l < 8) : ldeg l = (lgetLD lets (l + 1)).1 := by
  interval_cases l <;> rfl
theorem word_KEq (w : List ℕ) (p : ℕ × ℕ) (hw : wordIdx w = some p) :
    KEq (wkern w) (skL (lgetLD lets p.1) * skL (lgetLD lets p.2)) ∧
      wdeg w = (lgetLD lets p.1).1 + (lgetLD lets p.2).1 := by
  match w, hw with
  | [a], hw =>
    simp only [wordIdx] at hw
    split_ifs at hw with ha
    cases hw
    refine ⟨?_, ?_⟩
    · rw [wkern_cons, wkern_nil, mul_comm]
      exact KEq.mul one_KEq (letter_KEq a ha)
    · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ldeg_eq a ha]
      rw [show lgetLD lets 0 = (0, [1], 1) from rfl]
      simp
  | [a, b], hw =>
    simp only [wordIdx] at hw
    split_ifs at hw with hab
    cases hw
    refine ⟨?_, ?_⟩
    · rw [wkern_cons, wkern_cons, wkern_nil, mul_one]
      exact KEq.mul (letter_KEq a hab.1) (letter_KEq b hab.2)
    · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ldeg_eq a hab.1,
        ldeg_eq b hab.2]
theorem Hmono (k : ℕ) {R θ : ℝ} (_hR : 0 ≤ R) (hRθ : R ≤ θ) :
    ∫ v in Set.Ici (0 : ℝ), v * (R + v) ^ k * ind (v ≤ θ - R) =
      θ ^ (k + 2) / (k + 2) - R * θ ^ (k + 1) / (k + 1) + R ^ (k + 2) / ((k + 1) * (k + 2)) := by
  rw [int_ind_le _ (by linarith)]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (θ - R), HasDerivAt
      (fun v => (R + v) ^ (k + 2) / (k + 2) - R * (R + v) ^ (k + 1) / (k + 1)) (x * (R + x) ^ k) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => R + v) 1 x := (hasDerivAt_id x).const_add R
    have h2 : HasDerivAt (fun v => (R + v) ^ (k + 2) / (k + 2) - R * (R + v) ^ (k + 1) / (k + 1))
        (((k + 2 : ℕ) : ℝ) * (R + x) ^ (k + 1) * 1 / (k + 2) - R * (((k + 1 : ℕ) : ℝ) * (R + x) ^ k * 1) / (k + 1))
        x :=
      ((h1.pow (k + 2)).div_const _).sub (((h1.pow (k + 1)).const_mul R).div_const _)
    convert h2 using 1
    have a1 : (k : ℝ) + 2 ≠ 0 := by positivity
    have a2 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have a1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have a2 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [add_zero, add_sub_cancel]
  have e : R * R ^ (k + 1) = R ^ (k + 2) := by ring
  rw [e]
  have h3 : R ^ (k + 2) / ((k : ℝ) + 1) - R ^ (k + 2) / ((k : ℝ) + 2) =
      R ^ (k + 2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [div_sub_div _ _ a2 a1]; congr 1; ring
  linarith
theorem hev_sum (cs : List ℤ) (x : ℝ) : hev cs x = ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * x ^ k := by
  induction cs with
  | nil => simp [hev_nil]
  | cons c cs ih =>
    rw [hev_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
theorem int_mono (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun v => v * (R + v) ^ k * ind (v ≤ 1 / 2 - R)) (Set.Ici 0) := by
  refine integrableOn_Ici_1d ((by fun_prop : Measurable fun v : ℝ => v * (R + v) ^ k).mul
    (measurable_ind_le measurable_id measurable_const)) (C := 1) (R := 1 / 2) (fun v hv => ?_) (fun v hv hne => ?_)
  · by_cases h : v ≤ 1 / 2 - R
    · simp only [ind, h, if_true, mul_one]
      rw [abs_mul, abs_pow, abs_of_nonneg hv, abs_of_nonneg (by linarith : 0 ≤ R + v)]
      calc v * (R + v) ^ k ≤ 1 * 1 ^ k :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity) zero_le_one
        _ = 1 := by simp
    · rw [ind, if_neg h]; simp
  · by_contra h
    push Not at h
    have : ¬ v ≤ 1 / 2 - R := by linarith
    exact hne (by rw [ind, if_neg this, mul_zero])
def Hv (k : ℕ) (R : ℝ) : ℝ :=
  (1 / 2) ^ (k + 2) / (k + 2) - R * (1 / 2) ^ (k + 1) / (k + 1) + R ^ (k + 2) / ((k + 1) * (k + 2))
theorem Hf_fLD (L : LD) {R : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) :
    Hf (fLD L) R = (∑ k ∈ Finset.range L.2.1.length, (L.2.1.getD k 0 : ℝ) * 2 ^ k * Hv k R) / L.2.2 := by
  unfold Hf
  have hpt : ∀ v : ℝ, v * fLD L (R + v) = ∑ k ∈ Finset.range L.2.1.length,
      ((L.2.1.getD k 0 : ℝ) * 2 ^ k / L.2.2) * (v * (R + v) ^ k * ind (v ≤ 1 / 2 - R)) := by
    intro v
    rw [fLD_eq, hev_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ind (R + v ≤ 1 / 2) = ind (v ≤ 1 / 2 - R) := by
      unfold ind; by_cases h : v ≤ 1 / 2 - R
      · rw [if_pos h, if_pos (by linarith)]
      · rw [if_neg h, if_neg (by intro h'; exact h (by linarith))]
    rw [this, mul_pow]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => (int_mono k hR).const_mul _]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, Hmono k hR hR2, Hv]
  ring
theorem Hf_zero_of_gt (L : LD) {R : ℝ} (hR : 1 / 2 < R) : Hf (fLD L) R = 0 := by
  unfold Hf
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  simp only [Set.mem_Ici] at hv
  have : ¬ R + v ≤ 1 / 2 := by linarith
  rw [fLD, if_neg this, mul_zero]
theorem fLD_zero_of_gt (L : LD) {R : ℝ} (hR : 1 / 2 < R) : fLD L R = 0 := by
  rw [fLD, if_neg (by linarith)]
theorem flat_ok (k : ℕ) (hk : k ≤ 8) (hd : (lgetLD lets k).1 ≠ 0) :
    (lgetLD flats k).1 = (lgetLD lets k).1 - 1 ∧ (lgetLD flats k).2.2 ≠ 0 ∧
      ∀ y, 0 ≤ y → ((lgetLD lets k).1 - 1 = 0 → y = 0) → fLD (lgetLD flats k) y = Hf (fLD (lgetLD lets k)) y := by
  interval_cases k
  · exact absurd rfl hd
  · rw [show lgetLD lets 1 = (1, [1], 1) from rfl, show lgetLD flats 1 = (0, [1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 2 = (1, [0, 1], 2) from rfl, show lgetLD flats 2 = (0, [1], 24) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 3 = (1, [3, 1, -1], 3) from rfl, show lgetLD flats 3 = (0, [19], 144) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 4 = (1, [0, 0, 0, 1], 8) from rfl, show lgetLD flats 4 = (0, [1], 160) from rfl]
    refine ⟨rfl, by norm_num, fun y _ h0 => ?_⟩
    rw [h0 rfl, Hf_fLD _ le_rfl (by norm_num)]
    simp [fLD, hev_cons, hev_nil, Hv, Finset.sum_range_succ]
    norm_num
  · rw [show lgetLD lets 5 = (2, [1], 1) from rfl, show lgetLD flats 5 = (1, [1, -2, 1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 6 = (3, [1], 1) from rfl, show lgetLD flats 6 = (2, [1, -2, 1], 8) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 7 = (2, [0, 1], 4) from rfl, show lgetLD flats 7 = (1, [2, -3, 0, 1], 96) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
  · rw [show lgetLD lets 8 = (3, [0, 1], 6) from rfl, show lgetLD flats 8 = (2, [2, -3, 0, 1], 144) from rfl]
    refine ⟨rfl, by norm_num, fun y hy _ => ?_⟩
    rcases le_or_gt y (1 / 2) with h | h
    · rw [Hf_fLD _ hy h]
      simp only [fLD, if_pos h]
      simp [hev_cons, hev_nil, Hv, Finset.sum_range_succ]
      ring
    · rw [Hf_zero_of_gt _ h, fLD_zero_of_gt _ h]
theorem lets_den (k : ℕ) (hk : k ≤ 8) : (lgetLD lets k).2.2 ≠ 0 := by
  interval_cases k <;> simp [show lgetLD lets 0 = (0, [1], 1) from rfl, show lgetLD lets 1 = (1, [1], 1) from rfl,
    show lgetLD lets 2 = (1, [0, 1], 2) from rfl, show lgetLD lets 3 = (1, [3, 1, -1], 3) from rfl,
    show lgetLD lets 4 = (1, [0, 0, 0, 1], 8) from rfl, show lgetLD lets 5 = (2, [1], 1) from rfl,
    show lgetLD lets 6 = (3, [1], 1) from rfl, show lgetLD lets 7 = (2, [0, 1], 4) from rfl,
    show lgetLD lets 8 = (3, [0, 1], 6) from rfl]
theorem skk_congr_right (d1 d2 : ℕ) (f g g' : ℝ → ℝ) (hg : ∀ y, 0 ≤ y → (d2 = 0 → y = 0) → g y = g' y) (r : ℕ)
    (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) : (sk d1 f * sk d2 g).f r u = (sk d1 f * sk d2 g').f r u := by
  rw [skk_f, skk_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [hg _ (Finset.sum_nonneg fun x _ => hu x) (fun hd => by
      rw [hd, Finset.card_eq_zero] at h; rw [h.2, Finset.sum_empty])]
  · rfl
theorem skk_congr_left (d1 d2 : ℕ) (f f' g : ℝ → ℝ) (hf : ∀ y, 0 ≤ y → (d1 = 0 → y = 0) → f y = f' y) (r : ℕ)
    (u : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) : (sk d1 f * sk d2 g).f r u = (sk d1 f' * sk d2 g).f r u := by
  rw [skk_f, skk_f]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [hf _ (Finset.sum_nonneg fun x _ => hu x) (fun hd => by
      rw [hd, Finset.card_eq_zero] at h; rw [h.1, Finset.sum_empty])]
  · rfl
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASLet
section Src_Distinct67_WPF_MomAASPair
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a
theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h
theorem ineg (a : ℤ) : Int.neg a = -a := rfl
theorem fct_pos {FT : ℕ} (hFT : FTok FT) {m : ℕ} (hm : m ≤ 18) : fct FT m ≠ 0 := by
  rw [hFT m hm]; exact Nat.factorial_ne_zero m
theorem diagR_den {FT : ℕ} (hFT : FTok FT) (W1 W2 V1 V2 : LD) (hok : (diagR FT W1 W2 V1 V2).2.2 = true)
    (h1 : W1.2.2 ≠ 0) (h2 : W2.2.2 ≠ 0) (h3 : V1.2.2 ≠ 0) (h4 : V2.2.2 ≠ 0) : (diagR FT W1 W2 V1 V2).2.1 ≠ 0 := by
  have hok' : Nat.ble (W1.1 + W2.1) 9 = true := by
    simp only [diagR, diagQ, nadd, Bool.and_eq_true] at hok; exact hok.1
  have h9 := Nat.ble_eq.mp hok'
  show Nat.mul (Nat.mul (Nat.mul (fct FT W1.1) (fct FT W2.1)) (Nat.mul (Nat.pow 4 (Nat.add W1.1 W2.1))
      (fct FT 18))) (Nat.mul (Nat.mul W1.2.2 W2.2.2) (Nat.mul V1.2.2 V2.2.2)) ≠ 0
  simp only [nmul, nadd]
  have := fct_pos hFT (m := W1.1) (by omega)
  have := fct_pos hFT (m := W2.1) (by omega)
  have := fct_pos hFT (m := 18) le_rfl
  have : Nat.pow 4 (W1.1 + W2.1) ≠ 0 := by show 4 ^ (W1.1 + W2.1) ≠ 0; positivity
  positivity
theorem diag_pair {FT : ℕ} (hFT : FTok FT) (L1 L2 L3 L4 : LD) {r : ℕ} (hr : L1.1 + L2.1 = r)
    (hr' : L3.1 + L4.1 = r) (hok : (diagR FT L1 L2 L3 L4).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) * ((skL L1 * skL L2).f r u * (skL L3 * skL L4).f r u) =
      (r.factorial : ℝ) * ((diagR FT L1 L2 L3 L4).1 : ℝ) / ((diagR FT L1 L2 L3 L4).2.1 : ℝ) :=
  diag_sound hFT L1 L2 L3 L4 hr hr' hok
theorem flat_part_right {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha2 : a2 ≤ 8) {s : ℕ}
    (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s) (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1)
    (hok : (cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
      (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) * ((sk (lgetLD lets a1).1 (fLD (lgetLD lets a1)) *
        skm (lgetLD lets a2).1 (Hf (fLD (lgetLD lets a2)))).f s u *
        (sk (lgetLD lets c1).1 (fLD (lgetLD lets c1)) * sk (lgetLD lets c2).1 (fLD (lgetLD lets c2))).f s u) =
      (s.factorial : ℝ) * ((cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).1 : ℝ) /
        ((cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2))).2.1 : ℝ) := by
  by_cases hd : (lgetLD lets a2).1 = 0
  · have hb : Nat.beq (lgetLD lets a2).1 0 = true := by rw [hd]; rfl
    simp only [hb, cond_true, skm, hd, if_true, mul_zero, Kern.zero_f, zero_mul, integral_zero]
    simp
  · have hb : Nat.beq (lgetLD lets a2).1 0 = false := by
      cases h' : (lgetLD lets a2).1 with
      | zero => exact absurd h' hd
      | succ n => rfl
    rw [hb, cond_false] at hok ⊢
    obtain ⟨e1, e2, e3⟩ := flat_ok a2 ha2 hd
    have hsk : skm (lgetLD lets a2).1 (Hf (fLD (lgetLD lets a2))) =
        sk (lgetLD flats a2).1 (Hf (fLD (lgetLD lets a2))) := by
      simp only [skm, hd, if_false, e1]
    rw [hsk, ← diag_sound hFT _ _ _ _ (by omega) hs hok]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_right _ _ _ _ (fLD (lgetLD flats a2)) (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm)
      s u fun i => hu i]
theorem flat_part_left {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha1 : a1 ≤ 8) {s : ℕ}
    (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s) (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1)
    (hok : (cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
      (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).2.2 = true) :
    ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) * ((skm (lgetLD lets a1).1 (Hf (fLD (lgetLD lets a1))) *
        sk (lgetLD lets a2).1 (fLD (lgetLD lets a2))).f s u *
        (sk (lgetLD lets c1).1 (fLD (lgetLD lets c1)) * sk (lgetLD lets c2).1 (fLD (lgetLD lets c2))).f s u) =
      (s.factorial : ℝ) * ((cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).1 : ℝ) /
        ((cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
        (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2))).2.1 : ℝ) := by
  by_cases hd : (lgetLD lets a1).1 = 0
  · have hb : Nat.beq (lgetLD lets a1).1 0 = true := by rw [hd]; rfl
    simp only [hb, cond_true, skm, hd, if_true, zero_mul, Kern.zero_f, mul_zero, integral_zero]
    simp
  · have hb : Nat.beq (lgetLD lets a1).1 0 = false := by
      cases h' : (lgetLD lets a1).1 with
      | zero => exact absurd h' hd
      | succ n => rfl
    rw [hb, cond_false] at hok ⊢
    obtain ⟨e1, e2, e3⟩ := flat_ok a1 ha1 hd
    have hsk : skm (lgetLD lets a1).1 (Hf (fLD (lgetLD lets a1))) =
        sk (lgetLD flats a1).1 (Hf (fLD (lgetLD lets a1))) := by
      simp only [skm, hd, if_false, e1]
    rw [hsk, ← diag_sound hFT _ _ _ _ (by omega) hs hok]
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_left _ _ _ (fLD (lgetLD flats a1)) _ (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm)
      s u fun i => hu i]
theorem cond_den {FT : ℕ} (hFT : FTok FT) (b : Bool) (W1 W2 V1 V2 : LD)
    (hok : (cond b ((0 : ℤ), 1, true) (diagR FT W1 W2 V1 V2)).2.2 = true)
    (h1 : W1.2.2 ≠ 0) (h2 : W2.2.2 ≠ 0) (h3 : V1.2.2 ≠ 0) (h4 : V2.2.2 ≠ 0) :
    ((cond b ((0 : ℤ), 1, true) (diagR FT W1 W2 V1 V2)).2.1 : ℝ) ≠ 0 := by
  cases b
  · exact Nat.cast_ne_zero.mpr (diagR_den hFT W1 W2 V1 V2 hok h1 h2 h3 h4)
  · simp
theorem off_sound {FT : ℕ} (hFT : FTok FT) (a1 a2 c1 c2 : ℕ) (ha1 : a1 ≤ 8) (ha2 : a2 ≤ 8) (hc1 : c1 ≤ 8)
    (hc2 : c2 ≤ 8) {s : ℕ} (hs : (lgetLD lets c1).1 + (lgetLD lets c2).1 = s)
    (hr : (lgetLD lets a1).1 + (lgetLD lets a2).1 = s + 1) (hok : (offR FT lets flats a1 a2 c1 c2).2.2 = true) :
    -(((s.factorial : ℝ))⁻¹ * ∫ w in Set.Ici (0 : Fin (s + 1) → ℝ), (∏ i, w i) *
      ((skL (lgetLD lets a1) * skL (lgetLD lets a2)).f (s + 1) w *
        (skL (lgetLD lets c1) * skL (lgetLD lets c2)).f s (Fin.init w))) =
      ((offR FT lets flats a1 a2 c1 c2).1 : ℝ) / ((offR FT lets flats a1 a2 c1 c2).2.1 : ℝ) := by
  set P1 := cond (Nat.beq (lgetLD lets a2).1 0) ((0 : ℤ), 1, true)
    (diagR FT (lgetLD lets a1) (lgetLD flats a2) (lgetLD lets c1) (lgetLD lets c2)) with hP1
  set P2 := cond (Nat.beq (lgetLD lets a1).1 0) ((0 : ℤ), 1, true)
    (diagR FT (lgetLD flats a1) (lgetLD lets a2) (lgetLD lets c1) (lgetLD lets c2)) with hP2
  have hoff : offR FT lets flats a1 a2 c1 c2 = rneg (radd P1 P2) := rfl
  rw [hoff] at hok ⊢
  have hok1 : P1.2.2 = true := by
    simp only [rneg, radd, Bool.and_eq_true] at hok; exact hok.1
  have hok2 : P2.2.2 = true := by
    simp only [rneg, radd, Bool.and_eq_true] at hok; exact hok.2
  have dF : ∀ k, k ≤ 8 → (lgetLD flats k).2.2 ≠ 0 := by
    intro k hk
    by_cases hd : (lgetLD lets k).1 = 0
    · interval_cases k <;> decide
    · exact (flat_ok k hk hd).2.1
  have hD1 : (P1.2.1 : ℝ) ≠ 0 := cond_den hFT _ _ _ _ _ hok1 (lets_den a1 ha1) (dF a2 ha2) (lets_den c1 hc1)
    (lets_den c2 hc2)
  have hD2 : (P2.2.1 : ℝ) ≠ 0 := cond_den hFT _ _ _ _ _ hok2 (dF a1 ha1) (lets_den a2 ha2) (lets_den c1 hc1)
    (lets_den c2 hc2)
  unfold skL
  rw [off_int (fLD_N1 _) (fLD_N1 _) (fLD_N1 _) (fLD_N1 _),
    flat_part_right hFT a1 a2 c1 c2 ha2 hs hr hok1, flat_part_left hFT a1 a2 c1 c2 ha1 hs hr hok2]
  rw [← hP1, ← hP2]
  simp only [rneg, radd, imul, iadd, ineg, nmul, Int.ofNat_eq_natCast]
  push_cast
  have hs0 : (s.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  try ring
theorem wordIdx_le {w : List ℕ} {p : ℕ × ℕ} (h : wordIdx w = some p) : p.1 ≤ 8 ∧ p.2 ≤ 8 := by
  match w, h with
  | [a], h =>
    simp only [wordIdx] at h
    split_ifs at h with ha
    cases h; exact ⟨by norm_num, by omega⟩
  | [a, b], h =>
    simp only [wordIdx] at h
    split_ifs at h with hab
    cases h; exact ⟨by omega, by omega⟩
theorem pair_sound {FT : ℕ} (hFT : FTok FT) (w w' : List ℕ) (p p' : ℕ × ℕ) (hw : wordIdx w = some p)
    (hw' : wordIdx w' = some p') (hok : (pairR FT lets flats p.1 p.2 p'.1 p'.2).2.2 = true) :
    pairing (wkern w) (wkern w') =
      ((pairR FT lets flats p.1 p.2 p'.1 p'.2).1 : ℝ) / ((pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 : ℝ) := by
  obtain ⟨hA, hdA⟩ := word_KEq w p hw
  obtain ⟨hC, hdC⟩ := word_KEq w' p' hw'
  obtain ⟨hp1, hp2⟩ := wordIdx_le hw
  obtain ⟨hq1, hq2⟩ := wordIdx_le hw'
  have cA := wkern_conc w
  have cC := wkern_conc w'
  rw [hdA] at cA
  rw [hdC] at cC
  set r := (lgetLD lets p.1).1 + (lgetLD lets p.2).1 with hr
  set s := (lgetLD lets p'.1).1 + (lgetLD lets p'.2).1 with hs
  have hpR : pairR FT lets flats p.1 p.2 p'.1 p'.2 = cond (Nat.beq r s)
      (diagR FT (lgetLD lets p.1) (lgetLD lets p.2) (lgetLD lets p'.1) (lgetLD lets p'.2))
      (cond (Nat.beq r (Nat.succ s)) (offR FT lets flats p.1 p.2 p'.1 p'.2)
        (cond (Nat.beq s (Nat.succ r)) (offR FT lets flats p'.1 p'.2 p.1 p.2) (0, 1, true))) := rfl
  rw [hpR] at hok ⊢
  by_cases h1 : r = s
  · rw [nbeq_true h1, cond_true] at hok ⊢
    rw [← h1] at cC
    rw [pairing_conc_eq cA cC, setIntegral_KEq hA hC, diag_pair hFT _ _ _ _ (r := r) hr.symm (by omega) hok]
    have : (r.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [nbeq_false h1, cond_false] at hok ⊢
    by_cases h2 : r = s + 1
    · rw [nbeq_true h2, cond_true] at hok ⊢
      rw [h2] at cA
      rw [pairing_conc_succ cA cC, setIntegral_KEq_succ hA hC]
      exact off_sound hFT _ _ _ _ hp1 hp2 hq1 hq2 rfl (by omega) hok
    · rw [nbeq_false h2, cond_false] at hok ⊢
      by_cases h3 : s = r + 1
      · rw [nbeq_true h3, cond_true] at hok ⊢
        rw [h3] at cC
        rw [pairing_comm, pairing_conc_succ cC cA, setIntegral_KEq_succ hC hA]
        exact off_sound hFT _ _ _ _ hq1 hq2 hp1 hp2 rfl (by omega) hok
      · rw [nbeq_false h3, cond_false]
        rw [pairing_conc_far cA cC (by omega)]
        simp
theorem pairOK_sound {FT : ℕ} (hFT : FTok FT) {D : ℕ} (hD : D ≠ 0) (w w' : List ℕ) (e : ℤ × ℕ)
    (h : pairOK FT lets flats D w w' e = true) : ev e D = pairing (wkern w) (wkern w') := by
  unfold pairOK at h
  rcases hw : wordIdx w with _ | p
  · rw [hw] at h; simp at h
  rcases hw' : wordIdx w' with _ | p'
  · rw [hw, hw'] at h; simp at h
  rw [hw, hw'] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hok, hne, heq⟩ := h
  have hne' : (pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 ≠ 0 := by
    intro h0; rw [h0] at hne; exact absurd hne (by decide)
  rw [pair_sound hFT w w' p p' hw hw' hok, ev]
  have hR : ((e.1 : ℝ) * ((2 ^ e.2 : ℕ) : ℝ)) * ((pairR FT lets flats p.1 p.2 p'.1 p'.2).2.1 : ℝ) =
      ((pairR FT lets flats p.1 p.2 p'.1 p'.2).1 : ℝ) * (D : ℝ) := by exact_mod_cast heq
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hD) (Nat.cast_ne_zero.mpr hne')]
  push_cast at hR
  linarith
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAASPair
section Src_Distinct67_WPF_MomAAHatComp
namespace Distinct67.WPF.MAA
def pAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: pAdd a b
def pScale (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: a => (s * x) :: pScale s a
def pMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => pAdd (pScale x b) (0 :: pMul a b)
def pPowX : ℕ → List ℚ → List ℚ
  | 0, p => p
  | e + 1, p => 0 :: pPowX e p
def pEvalQ (p : List ℚ) (x : ℚ) : ℚ :=
  p.foldr (fun c acc => c + x * acc) 0
def pAntiderivGo (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (c / ((k + 1 : ℕ) : ℚ)) :: pAntiderivGo (k + 1) cs
def pAntideriv (p : List ℚ) : List ℚ := 0 :: pAntiderivGo 0 p
def pCompTenSub (p : List ℚ) : List ℚ :=
  p.foldr (fun c acc => pAdd [c] (pMul [10, -1] acc)) []
def zipAddP : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => pAdd x y :: zipAddP a b
def pExpandAdd : List ℚ → List (List ℚ)
  | [] => []
  | c :: rest =>
    let bs := pExpandAdd rest
    let shifted := bs.map (fun b => 0 :: b)
    let withC := match shifted with | [] => [[c]] | b0 :: bs' => pAdd [c] b0 :: bs'
    zipAddP withC ([] :: bs)
def pwMul (a b : List (List ℚ)) : List (List ℚ) :=
  (List.range 10).map fun c => pMul (a.getD c []) (b.getD c [])
def pwIntCell (e c : ℕ) (q : List ℚ) : ℚ :=
  if q.isEmpty then 0
  else
    let F := pAntideriv (pPowX e q)
    pEvalQ F (((c + 1 : ℕ) : ℚ)) - pEvalQ F ((c : ℚ))
def sumQ : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + sumQ xs
def pwInt (E : ℕ) (pw : List (List ℚ)) : ℚ :=
  match E with
  | 0 => pEvalQ (pw.getD 0 []) 0
  | e + 1 =>
    let sc : ℚ := 1 / ((20 : ℚ) ^ (e + 1) * (e.factorial : ℚ))
    sc * sumQ ((List.range 10).map fun c => pwIntCell e c (pw.getD c []))
def ldPolyGo (d : ℕ) (den : ℕ) : List ℤ → List ℚ
  | [] => []
  | a :: as => ((a : ℚ) / ((10 : ℚ) ^ d * (den : ℚ))) :: ldPolyGo (d + 1) den as
def ldPoly (L : LD) : List ℚ := ldPolyGo 0 L.2.2 L.2.1
def ldPW (L : LD) : List (List ℚ) := List.replicate 10 (ldPoly L)
def pwInnerFullCell (e k : ℕ) (rs : List (List ℚ)) (qk : List ℚ) : List ℚ :=
  if qk.isEmpty then []
  else rs.map fun Rr =>
    let F := pAntideriv (pPowX e (pMul Rr qk))
    pEvalQ F (((k + 1 : ℕ) : ℚ)) - pEvalQ F ((k : ℚ))
def pwInnerPartCellGo (e k : ℕ) (qk : List ℚ) : List (List ℚ) → List ℚ
  | [] => []
  | Rr :: rs =>
    let F := pAntideriv (pPowX e (pMul Rr qk))
    let pU := pAdd (pCompTenSub F) [-pEvalQ F ((k : ℚ))]
    pAdd pU (0 :: pwInnerPartCellGo e k qk rs)
def pwInnerPartCell (e k : ℕ) (rs : List (List ℚ)) (qk : List ℚ) : List ℚ :=
  if qk.isEmpty then [] else pwInnerPartCellGo e k qk rs
def sumPolyList : List (List ℚ) → List ℚ
  | [] => []
  | p :: ps => pAdd p (sumPolyList ps)
def pwInner (E : ℕ) (P : List ℚ) (g2 : List (List ℚ)) : List (List ℚ) :=
  match E with
  | 0 => List.replicate 10 (pScale (pEvalQ (g2.getD 0 []) 0) P)
  | e + 1 =>
    let sc : ℚ := 1 / ((20 : ℚ) ^ (e + 1) * (e.factorial : ℚ))
    let rs := pExpandAdd P
    (List.range 10).map fun c =>
      let fulls := (List.range (9 - c)).map fun k => pwInnerFullCell e k rs (g2.getD k [])
      let part := pwInnerPartCell e (9 - c) rs (g2.getD (9 - c) [])
      pScale sc (pAdd (sumPolyList fulls) part)
def hatPW (m : ℕ) : List (List ℚ) :=
  (List.range 10).map fun c =>
    if m = 0 then (if c = 0 then [1, -1] else [])
    else if c + 1 = m then [(1 : ℚ) - (m : ℚ), 1]
    else if c = m then [(1 : ℚ) + (m : ℚ), -1]
    else []
def hatFlatLD (m : ℕ) : LD :=
  if m = 0 then (0, [1], 2400) else (0, [(m : ℤ)], 400)
inductive ArgH : Type
  | ld (L : LD)
  | hat (m : ℕ)
def ArgH.deg : ArgH → ℕ
  | .ld L => L.1
  | .hat _ => 1
def ArgH.pw : ArgH → List (List ℚ)
  | .ld L => ldPW L
  | .hat m => hatPW m
def ceC (m : ℕ) : ℕ := if m = 0 then 0 else 2 * m
def dopHatQ (L1 : LD) (g2 : List (List ℚ)) (L3 : LD) (a4 : ArgH) (m0 m1 m2 m3 : ℕ) : ℚ :=
  if m3 = 0 then
    pwInt (ceC m2) (pwMul (pwInner (ceC m0) (ldPoly L1) a4.pw) (pwInner (ceC m1) (ldPoly L3) g2))
  else
    match a4 with
    | .ld L4 =>
      pwInt (ceC m0) (pwMul (pwInner (ceC m2) (ldPoly L1) (ldPW L3)) (pwInner (ceC m3) (ldPoly L4) g2))
    | .hat m4 =>
      pwInt (ceC m2) (pwMul (ldPW L1) (ldPW L3)) * pwInt (ceC m3) (pwMul (hatPW m4) g2)
def diagHatQ (L1 : LD) (d2 : ℕ) (g2 : List (List ℚ)) (L3 : LD) (a4 : ArgH) : ℚ :=
  let d1 := L1.1
  let d3 := L3.1
  let invF : ℚ := 1 / ((d1.factorial * d2.factorial : ℕ) : ℚ)
  invF * sumQ ((List.range (d1 + 1)).map fun j =>
    if j ≤ d3 ∧ d3 - j ≤ d2 then
      ((d1.choose j * d2.choose (d3 - j) : ℕ) : ℚ) *
        dopHatQ L1 g2 L3 a4 (d1 - j) (d3 - j) j (d2 + j - d3)
    else 0)
def letsC : List LD :=
  [(0, [1], 1), (1, [1], 1), (1, [0, 1], 2), (1, [3, 1, -1], 3), (1, [0, 0, 0, 1], 8),
   (2, [1], 1), (3, [1], 1), (2, [0, 1], 4), (3, [0, 1], 6)]
def flatsC : List LD :=
  [(0, [], 1), (0, [1], 8), (0, [1], 24), (0, [19], 144), (0, [1], 160),
   (1, [1, -2, 1], 8), (2, [1, -2, 1], 8), (1, [2, -3, 0, 1], 96), (2, [2, -3, 0, 1], 144)]
def getLDC (L : List LD) (k : ℕ) : LD := L.getD k (0, [1], 1)
def offHatRightTerm (L1 : LD) (m2 : ℕ) (L3 : LD) (a4 : ArgH) (f4opt : Option LD) : ℚ :=
  match a4, f4opt with
  | .ld L4, some F4 => if L4.1 = 0 then 0 else diagHatQ L1 1 (hatPW m2) L3 (.ld F4)
  | .hat m4, _ => diagHatQ L1 1 (hatPW m2) L3 (.ld (hatFlatLD m4))
  | _, _ => 0
def pairHatWordQ (a h : ℕ) (w' : List ℕ) : Option ℚ :=
  if !(4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17) then none
  else
    let L1 := getLDC letsC (a + 1)
    let F1 := getLDC flatsC (a + 1)
    let m2 := h - 8
    let g2 := hatPW m2
    let F2 := ldPW (hatFlatLD m2)
    let r := L1.1 + 1
    let rhs : Option (LD × LD × ArgH × Option LD) :=
      match w' with
      | [b] => if b < 8 then some (getLDC letsC 0, getLDC flatsC 0, .ld (getLDC letsC (b + 1)), some (getLDC flatsC (b + 1))) else none
      | [b1, b2] =>
        if b1 < 8 ∧ b2 < 8 then some (getLDC letsC (b1 + 1), getLDC flatsC (b1 + 1), .ld (getLDC letsC (b2 + 1)), some (getLDC flatsC (b2 + 1)))
        else if 4 ≤ b1 ∧ b1 < 8 ∧ 8 ≤ b2 ∧ b2 < 17 then some (getLDC letsC (b1 + 1), getLDC flatsC (b1 + 1), .hat (b2 - 8), none)
        else none
      | _ => none
    match rhs with
    | none => none
    | some (L3, F3, a4, f4opt) =>
      let s := L3.1 + a4.deg
      if r = s then
        some (diagHatQ L1 1 g2 L3 a4)
      else if r = s + 1 then
        let tA := diagHatQ L1 0 F2 L3 a4
        let tB := if L1.1 = 0 then 0 else diagHatQ F1 1 g2 L3 a4
        some (-(tA + tB))
      else if s = r + 1 then
        let tA := offHatRightTerm L1 m2 L3 a4 f4opt
        let tB := if L3.1 = 0 then 0 else diagHatQ L1 1 g2 F3 a4
        some (-(tA + tB))
      else
        some 0
def pairHatQ (w w' : List ℕ) : Option ℚ :=
  match w with
  | [a, h] =>
    if 4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17 then pairHatWordQ a h w'
    else match w' with
      | [a', h'] => pairHatWordQ a' h' w
      | _ => none
  | _ =>
    match w' with
    | [a', h'] => pairHatWordQ a' h' w
    | _ => none
def isJbC (w : List ℕ) : Bool :=
  w.all fun i => decide (i % 28 < 4 ∨ 8 ≤ i % 28)
def pairHatOK (D : ℕ) (w w' : List ℕ) (e : ℤ × ℕ) : Bool :=
  match pairHatQ w w' with
  | some q => decide (e.1 * ((2 ^ e.2 : ℕ) : ℤ) * (q.den : ℤ) = q.num * (D : ℤ))
  | none => false
def aaHatCol (D : ℕ) (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))) (j : ℕ) : Bool :=
  (List.range (j + 1)).all fun i =>
    if isJbC (ws.getD i []) then true
    else pairHatOK D (ws.getD i []) (ws.getD j []) ((rows.getD i []).getD (j - i) (0, 0))
def aaHatRange (D : ℕ) (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))) (j lo len : ℕ) : Bool :=
  (List.range len).all fun k =>
    let i := lo + k
    if isJbC (ws.getD i []) then true
    else pairHatOK D (ws.getD i []) (ws.getD j []) ((rows.getD i []).getD (j - i) (0, 0))
end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAAHatComp
section Src_Distinct67_WPF_MomAAHat
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
theorem letsC_eq : letsC = lets := rfl
theorem flatsC_eq : flatsC = flats := rfl
theorem getLDC_eq (L : List LD) (k : ℕ) : getLDC L k = lgetLD L k := by
  induction L generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem ceC_eq (m : ℕ) : ceC m = ce m := rfl
theorem sumQ_append (a b : List ℚ) : sumQ (a ++ b) = sumQ a + sumQ b := by
  induction a with
  | nil => simp [sumQ]
  | cons x xs ih => simp [sumQ, ih, add_assoc]
theorem sumQ_map_range (f : ℕ → ℚ) : ∀ n, sumQ ((List.range n).map f) = ∑ c ∈ Finset.range n, f c
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumQ_append, sumQ_map_range f n, Finset.sum_range_succ]
    simp [sumQ]
theorem map_range10_getD {α : Type*} (d : α) (f : ℕ → α) {c : ℕ} (hc : c < 10) :
    ((List.range 10).map f).getD c d = f c := by
  rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getElem_range]
theorem replicate10_getD {α : Type*} (d x : α) {c : ℕ} (hc : c < 10) :
    (List.replicate 10 x).getD c d = x := by
  rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_replicate]
def pEval (p : List ℚ) (x : ℝ) : ℝ :=
  p.foldr (fun c acc => (c : ℝ) + x * acc) 0
def pEvalList (ps : List (List ℚ)) (u t : ℝ) : ℝ :=
  ps.foldr (fun p acc => pEval p t + u * acc) 0
theorem pEval_nil (x : ℝ) : pEval [] x = 0 := rfl
theorem pEval_cons (c : ℚ) (p : List ℚ) (x : ℝ) : pEval (c :: p) x = (c : ℝ) + x * pEval p x := rfl
theorem pEval_continuous (p : List ℚ) : Continuous (pEval p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih =>
    show Continuous fun x => (c : ℝ) + x * pEval cs x
    exact continuous_const.add (continuous_id.mul ih)
theorem pEval_pAdd (a b : List ℚ) (x : ℝ) : pEval (pAdd a b) x = pEval a x + pEval b x := by
  induction a generalizing b with
  | nil => simp [pAdd, pEval]
  | cons c cs ih =>
    cases b with
    | nil => simp [pAdd, pEval]
    | cons d ds =>
      simp only [pAdd, pEval_cons, ih ds]
      push_cast; ring
theorem pEval_pScale (s : ℚ) (a : List ℚ) (x : ℝ) : pEval (pScale s a) x = (s : ℝ) * pEval a x := by
  induction a with
  | nil => simp [pScale, pEval]
  | cons c cs ih =>
    simp only [pScale, pEval_cons, ih]
    push_cast; ring
theorem pEval_pMul (a b : List ℚ) (x : ℝ) : pEval (pMul a b) x = pEval a x * pEval b x := by
  induction a with
  | nil => simp [pMul, pEval]
  | cons c cs ih =>
    simp only [pMul, pEval_pAdd, pEval_pScale, pEval_cons, ih]
    push_cast; ring
theorem pEval_pPowX (e : ℕ) (p : List ℚ) (x : ℝ) : pEval (pPowX e p) x = x ^ e * pEval p x := by
  induction e with
  | zero => simp [pPowX]
  | succ e ih =>
    simp only [pPowX, pEval_cons, ih, Rat.cast_zero, zero_add, pow_succ]
    ring
theorem pEval_rat (p : List ℚ) (q : ℚ) : pEval p (q : ℝ) = (pEvalQ p q : ℝ) := by
  induction p with
  | nil => simp [pEval, pEvalQ]
  | cons c cs ih =>
    simp only [pEval_cons, pEvalQ, List.foldr_cons] at ih ⊢
    rw [ih]; push_cast; rfl
theorem pEval_pCompTenSub (p : List ℚ) (u : ℝ) : pEval (pCompTenSub p) u = pEval p (10 - u) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [pCompTenSub, List.foldr_cons, pEval_pAdd, pEval_pMul, pEval_cons, pEval_nil] at ih ⊢
    rw [ih]; push_cast; ring
theorem pEvalList_nil (u t : ℝ) : pEvalList [] u t = 0 := rfl
theorem pEvalList_cons (p : List ℚ) (ps : List (List ℚ)) (u t : ℝ) :
    pEvalList (p :: ps) u t = pEval p t + u * pEvalList ps u t := rfl
theorem pEvalList_zipAddP (a b : List (List ℚ)) (u t : ℝ) :
    pEvalList (zipAddP a b) u t = pEvalList a u t + pEvalList b u t := by
  induction a generalizing b with
  | nil => simp [zipAddP, pEvalList]
  | cons p ps ih =>
    cases b with
    | nil => simp [zipAddP, pEvalList]
    | cons q qs =>
      simp only [zipAddP, pEvalList_cons, pEval_pAdd, ih qs]
      ring
theorem pEvalList_map_zero (bs : List (List ℚ)) (u t : ℝ) :
    pEvalList (bs.map fun b => 0 :: b) u t = t * pEvalList bs u t := by
  induction bs with
  | nil => simp [pEvalList]
  | cons b bs ih =>
    simp only [List.map_cons, pEvalList_cons, pEval_cons, Rat.cast_zero, zero_add, ih]
    ring
theorem pEval_pExpandAdd (p : List ℚ) (u t : ℝ) :
    pEval p (u + t) = pEvalList (pExpandAdd p) u t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [pEval_cons, pExpandAdd, pEvalList_zipAddP, pEvalList_cons, pEval_nil, zero_add, ih]
    set bs := pExpandAdd cs
    have hwithC : pEvalList (match bs.map fun b => 0 :: b with | [] => [[c]] | b0 :: bs' => pAdd [c] b0 :: bs') u t =
        (c : ℝ) + t * pEvalList bs u t := by
      cases bs with
      | nil => simp [pEvalList, pEval]
      | cons b0 bs' =>
        simp only [List.map_cons, pEvalList_cons, pEval_pAdd, pEval_cons, pEval_nil,
          Rat.cast_zero, zero_add, mul_zero, add_zero, pEvalList_map_zero]
        ring
    rw [hwithC]
    ring
theorem hasDerivAt_pAntiderivGo (k : ℕ) (p : List ℚ) (t : ℝ) :
    HasDerivAt (fun x => x ^ (k + 1) * pEval (pAntiderivGo k p) x) (t ^ k * pEval p t) t := by
  induction p generalizing k with
  | nil =>
    simp only [pAntiderivGo, pEval_nil, mul_zero]
    exact hasDerivAt_const t 0
  | cons c cs ih =>
    have h1 : (fun x : ℝ => x ^ (k + 1) * pEval (pAntiderivGo k (c :: cs)) x) =
        fun x => ((c / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) * x ^ (k + 1) +
          x ^ (k + 2) * pEval (pAntiderivGo (k + 1) cs) x := by
      funext x
      simp only [pAntiderivGo, pEval_cons, pow_succ]
      ring
    rw [h1]
    have hd1 : HasDerivAt (fun x : ℝ => ((c / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) * x ^ (k + 1))
        (((c / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k)) t :=
      (hasDerivAt_pow (k + 1) t).const_mul _
    have hd2 := ih (k + 1)
    convert hd1.add hd2 using 1
    simp only [pEval_cons, Rat.cast_div, Rat.cast_natCast, pow_succ]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
theorem hasDerivAt_pAntideriv (p : List ℚ) (t : ℝ) :
    HasDerivAt (fun x => pEval (pAntideriv p) x) (pEval p t) t := by
  have h1 : (fun x : ℝ => pEval (pAntideriv p) x) = fun x => x ^ 1 * pEval (pAntiderivGo 0 p) x := by
    funext x
    simp [pAntideriv, pEval_cons]
  rw [h1]
  simpa using hasDerivAt_pAntiderivGo 0 p t
theorem integral_pEval (p : List ℚ) (a b : ℝ) :
    ∫ t in a..b, pEval p t = pEval (pAntideriv p) b - pEval (pAntideriv p) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_pAntideriv p t)
    ((pEval_continuous p).intervalIntegrable a b)
theorem pEval_sumPolyList (ps : List (List ℚ)) (u : ℝ) :
    pEval (sumPolyList ps) u = (ps.map fun p => pEval p u).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumPolyList, pEval_pAdd, ih]
def cellSet (c : ℕ) : Set ℝ :=
  if c = 9 then Set.Icc ((9 : ℝ) / 20) (1 / 2)
  else Set.Ico ((c : ℝ) / 20) (((c + 1 : ℕ) : ℝ) / 20)
theorem measurableSet_cellSet (c : ℕ) : MeasurableSet (cellSet c) := by
  unfold cellSet; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico
theorem cellSet_subset_Icc {c : ℕ} (hc : c < 10) : cellSet c ⊆ Set.Icc (0 : ℝ) (1 / 2) := by
  intro x hx
  unfold cellSet at hx
  split_ifs at hx with h9
  · exact ⟨by linarith [hx.1], hx.2⟩
  · have hc0 : (0 : ℝ) ≤ (c : ℝ) / 20 := by positivity
    have hc1 : (((c + 1 : ℕ) : ℝ) / 20) ≤ 1 / 2 := by
      have : (c + 1 : ℕ) ≤ 10 := by omega
      have : ((c + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast this
      linarith
    exact ⟨hc0.trans hx.1, hx.2.le.trans hc1⟩
theorem cellSet_bounds {c : ℕ} {x : ℝ} (hxc : x ∈ cellSet c) :
    (c : ℝ) ≤ 20 * x ∧ 20 * x ≤ (c : ℝ) + 1 := by
  unfold cellSet at hxc
  split_ifs at hxc with h9
  · subst h9
    have h1 := hxc.1
    have h2 := hxc.2
    push_cast
    exact ⟨by linarith, by linarith⟩
  · have h1 := hxc.1
    have h2 := hxc.2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
theorem cellSet_disjoint {c c' : ℕ} (hc : c < 10) (hc' : c' < 10) (hne : c ≠ c') :
    Disjoint (cellSet c) (cellSet c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hlt : ∀ {a b : ℕ}, a < b → b < 10 → x ∈ cellSet a → x ∈ cellSet b → False := by
    intro a b hab _ ha hxB
    have ha9 : a ≠ 9 := by omega
    unfold cellSet at ha hxB
    rw [if_neg ha9] at ha
    have ha1 : (((a + 1 : ℕ) : ℝ) / 20) ≤ (b : ℝ) / 20 := by
      have : a + 1 ≤ b := by omega
      have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    split_ifs at hxB with hb9
    · subst hb9; have ha2 := ha.2; push_cast at ha1 ha2; linarith [hxB.1]
    · linarith [ha.2, hxB.1]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h hc' hx hx'
  · exact hlt h hc hx' hx
theorem mem_cellSet_unique {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    ∃ c < 10, x ∈ cellSet c := by
  by_cases h9 : (9 : ℝ) / 20 ≤ x
  · exact ⟨9, by omega, by unfold cellSet; rw [if_pos rfl]; exact ⟨h9, h1⟩⟩
  · push Not at h9
    set c := Nat.floor (20 * x) with hc_def
    have hc9 : c < 9 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    refine ⟨c, by omega, ?_⟩
    rw [cellSet, if_neg (by omega)]
    have hlo : (c : ℝ) ≤ 20 * x := Nat.floor_le (by linarith)
    have hhi : 20 * x < (c : ℝ) + 1 := Nat.lt_floor_add_one (20 * x)
    exact ⟨by linarith, by push_cast; linarith⟩
theorem zero_mem_cellSet0 : (0 : ℝ) ∈ cellSet 0 := by
  unfold cellSet; rw [if_neg (by omega)]; norm_num
def evalPW (pw : List (List ℚ)) (x : ℝ) : ℝ :=
  ∑ c ∈ Finset.range 10, Set.indicator (cellSet c) (fun y => pEval (pw.getD c []) (20 * y)) x
theorem evalPW_of_mem {pw : List (List ℚ)} {c : ℕ} (hc : c < 10) {x : ℝ} (hx : x ∈ cellSet c) :
    evalPW pw x = pEval (pw.getD c []) (20 * x) := by
  unfold evalPW
  rw [Finset.sum_eq_single c]
  · rw [Set.indicator_of_mem hx]
  · intro c' hc' hne
    have hnot : x ∉ cellSet c' := Set.disjoint_left.mp (cellSet_disjoint hc (Finset.mem_range.mp hc') hne.symm) hx
    rw [Set.indicator_of_notMem hnot]
  · intro h; exact absurd (Finset.mem_range.mpr hc) h
theorem evalPW_zero_of_gt {pw : List (List ℚ)} {x : ℝ} (hx : 1 / 2 < x) : evalPW pw x = 0 := by
  unfold evalPW
  refine Finset.sum_eq_zero fun c hc => ?_
  have hnot : x ∉ cellSet c := fun h => by linarith [(cellSet_subset_Icc (Finset.mem_range.mp hc) h).2]
  rw [Set.indicator_of_notMem hnot]
theorem evalPW_zero (pw : List (List ℚ)) : evalPW pw 0 = (pEvalQ (pw.getD 0 []) 0 : ℝ) := by
  rw [evalPW_of_mem (c := 0) (by omega) zero_mem_cellSet0, mul_zero,
    show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, pEval_rat]
theorem evalPW_N1 (pw : List (List ℚ)) : N1 (evalPW pw) := by
  refine ⟨?_, ?_, ⟨1 / 2, fun y _ hne => ?_⟩⟩
  · refine Finset.measurable_sum _ fun c _ => ?_
    exact ((pEval_continuous _).comp (continuous_const.mul continuous_id)).measurable.indicator
      (measurableSet_cellSet c)
  · have hbdd : ∀ c : ℕ, ∃ C, ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), |pEval (pw.getD c []) (20 * x)| ≤ C := by
      intro c
      have hc : Continuous (fun x : ℝ => |pEval (pw.getD c []) (20 * x)|) :=
        ((pEval_continuous _).comp (continuous_const.mul continuous_id)).abs
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
    choose C hC using hbdd
    refine ⟨∑ c ∈ Finset.range 10, max (C c) 0, fun y _ => ?_⟩
    unfold evalPW
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    by_cases hy : y ∈ cellSet c
    · rw [Set.indicator_of_mem hy]
      exact (hC c y (cellSet_subset_Icc (Finset.mem_range.mp hc) hy)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hne (evalPW_zero_of_gt h)
theorem evalPW_mul (a b : List (List ℚ)) {x : ℝ} (hx : 0 ≤ x) :
    evalPW a x * evalPW b x = evalPW (pwMul a b) x := by
  by_cases h1 : x ≤ 1 / 2
  · obtain ⟨c, hc, hxc⟩ := mem_cellSet_unique hx h1
    rw [evalPW_of_mem hc hxc, evalPW_of_mem hc hxc, evalPW_of_mem hc hxc,
      pwMul, map_range10_getD [] _ hc, pEval_pMul]
  · push Not at h1
    rw [evalPW_zero_of_gt h1, evalPW_zero_of_gt h1, evalPW_zero_of_gt h1, zero_mul]
theorem integral_cellSet (c : ℕ) (hc : c < 10) (g : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), Set.indicator (cellSet c) g x =
      ∫ x in ((c : ℝ) / 20)..(((c + 1 : ℕ) : ℝ) / 20), g x := by
  have hsub : cellSet c ⊆ Set.Ici (0 : ℝ) := fun x hx => (cellSet_subset_Icc hc hx).1
  rw [setIntegral_indicator (measurableSet_cellSet c), Set.inter_eq_right.mpr hsub]
  have hle : ((c : ℝ) / 20) ≤ (((c + 1 : ℕ) : ℝ) / 20) := by push_cast; linarith
  unfold cellSet
  split_ifs with h9
  · subst h9
    rw [show (((9 + 1 : ℕ) : ℝ) / 20) = (1 / 2 : ℝ) by norm_num, show ((9 : ℕ) : ℝ) = (9 : ℝ) by norm_num,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  · rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hle]
theorem integral_scale20 (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in (a / 20)..(b / 20), f (20 * x) = (1 / 20 : ℝ) * ∫ t in a..b, f t := by
  have h := intervalIntegral.integral_comp_mul_left f (a := a / 20) (b := b / 20) (show (20 : ℝ) ≠ 0 by norm_num)
  rw [show (20 : ℝ) * (a / 20) = a by ring, show (20 : ℝ) * (b / 20) = b by ring, smul_eq_mul] at h
  simpa [one_div] using h
theorem integrableOn_cellSet_indicator {c : ℕ} (hc : c < 10) {f : ℝ → ℝ}
    (hf : IntegrableOn f (cellSet c)) :
    IntegrableOn (Set.indicator (cellSet c) f) (Set.Ici 0) := by
  rw [IntegrableOn, integrable_indicator_iff (measurableSet_cellSet c),
    IntegrableOn, Measure.restrict_restrict (measurableSet_cellSet c),
    Set.inter_eq_left.mpr (show cellSet c ⊆ Set.Ici (0 : ℝ) from fun x hx => (cellSet_subset_Icc hc hx).1)]
  exact hf
theorem pwInt_sound (E : ℕ) (pw : List (List ℚ)) :
    ∫ x in Set.Ici (0 : ℝ), nw E x * evalPW pw (sv E x) = (pwInt E pw : ℝ) := by
  cases E with
  | zero =>
    simp only [nw, sv, if_true, pwInt]
    rw [evalPW_zero, integral_mul_const, int_ind_one, one_mul]
  | succ e =>
    simp only [nw, sv, Nat.succ_ne_zero, if_false, pwInt]
    have hpt : ∀ x : ℝ, x ^ e / (e.factorial : ℝ) * evalPW pw x =
        ∑ c ∈ Finset.range 10, Set.indicator (cellSet c)
          (fun y => y ^ e / (e.factorial : ℝ) * pEval (pw.getD c []) (20 * y)) x := by
      intro x
      unfold evalPW
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hx : x ∈ cellSet c <;> simp [hx]
    simp_rw [hpt]
    have hint : ∀ c ∈ Finset.range 10,
        IntegrableOn (Set.indicator (cellSet c)
          (fun y => y ^ e / (e.factorial : ℝ) * pEval (pw.getD c []) (20 * y))) (Set.Ici 0) := by
      intro c hc
      have hcont : Continuous fun y : ℝ => y ^ e / (e.factorial : ℝ) * pEval (pw.getD c []) (20 * y) :=
        ((continuous_pow e).div_const _).mul ((pEval_continuous _).comp (continuous_const.mul continuous_id))
      exact integrableOn_cellSet_indicator (Finset.mem_range.mp hc)
        (hcont.integrableOn_Icc.mono_set (cellSet_subset_Icc (Finset.mem_range.mp hc)))
    rw [integral_finsetSum _ hint, sumQ_map_range]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [integral_cellSet c (Finset.mem_range.mp hc)]
    unfold pwIntCell
    cases hq : pw.getD c [] with
    | nil =>
      simp [List.isEmpty, pEval]
    | cons a as =>
      simp only [List.isEmpty, Bool.false_eq_true, if_false]
      have hre : ∀ y : ℝ, y ^ e / (e.factorial : ℝ) * pEval (a :: as) (20 * y) =
          (1 / ((20 : ℝ) ^ e * (e.factorial : ℝ))) * pEval (pPowX e (a :: as)) (20 * y) := by
        intro y
        rw [pEval_pPowX, mul_pow]
        have h20 : (20 : ℝ) ^ e ≠ 0 := by positivity
        have hf : (e.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_scale20, integral_pEval]
      simp only [Rat.cast_sub, ← pEval_rat, Rat.cast_natCast]
      rw [pow_succ]
      ring
theorem pEval_ldPolyGo (den : ℕ) (cs : List ℤ) :
    ∀ (d : ℕ) (y : ℝ), pEval (ldPolyGo d den cs) (20 * y) = hev cs (2 * y) / ((10 : ℝ) ^ d * (den : ℝ)) := by
  induction cs with
  | nil => intro d y; simp [ldPolyGo, pEval, hev]
  | cons a as ih =>
    intro d y
    simp only [ldPolyGo, pEval_cons, hev_cons, ih (d + 1) y, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, pow_succ]
    by_cases hden : (den : ℝ) = 0
    · simp [hden]
    · have h10 : (10 : ℝ) ^ d ≠ 0 := by positivity
      field_simp
      ring
theorem fLD_eq_pEval (L : LD) (y : ℝ) :
    fLD L y = if y ≤ 1 / 2 then pEval (ldPoly L) (20 * y) else 0 := by
  unfold fLD ldPoly
  rw [pEval_ldPolyGo]
  simp
theorem fLD_eq_evalPW (L : LD) {y : ℝ} (hy : 0 ≤ y) : fLD L y = evalPW (ldPW L) y := by
  by_cases h1 : y ≤ 1 / 2
  · obtain ⟨c, hc, hyc⟩ := mem_cellSet_unique hy h1
    rw [fLD_eq_pEval, if_pos h1, evalPW_of_mem hc hyc, ldPW, replicate10_getD [] _ hc]
  · push Not at h1
    rw [fLD_eq_pEval, if_neg (not_le.mpr h1), evalPW_zero_of_gt h1]
theorem pEval_pwInnerFullCell (e k : ℕ) (rs : List (List ℚ)) (qk : List ℚ) (u : ℝ) :
    pEval (pwInnerFullCell e k rs qk) u =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ e * pEvalList rs u t * pEval qk t := by
  unfold pwInnerFullCell
  cases hq : qk with
  | nil =>
    simp only [List.isEmpty_nil, if_true, pEval_nil, mul_zero, intervalIntegral.integral_zero]
  | cons a as =>
    simp only [List.isEmpty, Bool.false_eq_true, if_false]
    set q := a :: as
    induction rs with
    | nil => simp [pEval_nil, pEvalList_nil]
    | cons Rr rs ih =>
      rw [List.map_cons, pEval_cons, ih]
      simp_rw [pEvalList_cons]
      have hadd : ∀ t : ℝ, t ^ e * (pEval Rr t + u * pEvalList rs u t) * pEval q t =
          pEval (pPowX e (pMul Rr q)) t + u * (t ^ e * pEvalList rs u t * pEval q t) := by
        intro t; rw [pEval_pPowX, pEval_pMul]; ring
      simp_rw [hadd]
      have hi1 : IntervalIntegrable (fun t => pEval (pPowX e (pMul Rr q)) t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (pEval_continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => u * (t ^ e * pEvalList rs u t * pEval q t)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        have hcontL : Continuous fun t => pEvalList rs u t := by
          clear hi1 ih hadd
          induction rs with
          | nil => exact continuous_const
          | cons p ps ihp => exact (pEval_continuous p).add (continuous_const.mul ihp)
        exact (continuous_const.mul (((continuous_pow e).mul hcontL).mul (pEval_continuous _))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_pEval]
      simp only [Rat.cast_sub, ← pEval_rat, Rat.cast_natCast]
theorem pEval_pwInnerPartCell (e k : ℕ) (rs : List (List ℚ)) (qk : List ℚ) (u : ℝ) :
    pEval (pwInnerPartCell e k rs qk) u =
      ∫ t in (k : ℝ)..(10 - u), t ^ e * pEvalList rs u t * pEval qk t := by
  unfold pwInnerPartCell
  cases hq : qk with
  | nil =>
    simp only [List.isEmpty_nil, if_true, pEval_nil, mul_zero, intervalIntegral.integral_zero]
  | cons a as =>
    simp only [List.isEmpty, Bool.false_eq_true, if_false]
    set q := a :: as
    induction rs with
    | nil => simp [pwInnerPartCellGo, pEval_nil, pEvalList_nil]
    | cons Rr rs ih =>
      rw [pwInnerPartCellGo, pEval_pAdd, pEval_pAdd, pEval_cons, pEval_nil, pEval_cons,
        Rat.cast_zero, zero_add, mul_zero, add_zero, pEval_pCompTenSub, ih]
      simp_rw [pEvalList_cons]
      have hadd : ∀ t : ℝ, t ^ e * (pEval Rr t + u * pEvalList rs u t) * pEval q t =
          pEval (pPowX e (pMul Rr q)) t + u * (t ^ e * pEvalList rs u t * pEval q t) := by
        intro t; rw [pEval_pPowX, pEval_pMul]; ring
      simp_rw [hadd]
      have hi1 : IntervalIntegrable (fun t => pEval (pPowX e (pMul Rr q)) t) volume (k : ℝ) (10 - u) :=
        (pEval_continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => u * (t ^ e * pEvalList rs u t * pEval q t)) volume (k : ℝ) (10 - u) := by
        have hcontL : Continuous fun t => pEvalList rs u t := by
          clear hi1 ih hadd
          induction rs with
          | nil => exact continuous_const
          | cons p ps ihp => exact (pEval_continuous p).add (continuous_const.mul ihp)
        exact (continuous_const.mul (((continuous_pow e).mul hcontL).mul (pEval_continuous _))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_pEval]
      simp only [Rat.cast_neg, ← pEval_rat, Rat.cast_natCast]
      ring
theorem pwInner_sound (E : ℕ) (L : LD) (g2 : List (List ℚ)) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Set.Ici (0 : ℝ), nw E y * (fLD L (x + sv E y) * evalPW g2 (sv E y)) =
      evalPW (pwInner E (ldPoly L) g2) x := by
  by_cases hx2 : x ≤ 1 / 2
  · obtain ⟨c, hc, hxc⟩ := mem_cellSet_unique hx hx2
    cases E with
    | zero =>
      simp only [nw, sv, if_true, add_zero, evalPW_zero, pwInner]
      rw [integral_mul_const, int_ind_one, one_mul, fLD_eq_pEval, if_pos hx2, evalPW_of_mem hc hxc,
        replicate10_getD [] _ hc, pEval_pScale]
      ring
    | succ e =>
      simp only [nw, sv, Nat.succ_ne_zero, if_false, pwInner]
      rw [evalPW_of_mem hc hxc, map_range10_getD [] _ hc, pEval_pScale, pEval_pAdd, pEval_sumPolyList, List.map_map]
      obtain ⟨hU_lo, hU_hi⟩ := cellSet_bounds hxc
      have hpt : ∀ y : ℝ, y ^ e / (e.factorial : ℝ) * (fLD L (x + y) * evalPW g2 y) =
          ∑ k ∈ Finset.range 10, Set.indicator (cellSet k)
            (fun y => (y ^ e / (e.factorial : ℝ) * (pEval (ldPoly L) (20 * x + 20 * y) * pEval (g2.getD k []) (20 * y))) *
              ind (y ≤ 1 / 2 - x)) y := by
        intro y
        unfold evalPW
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hy : y ∈ cellSet k
        · simp only [Set.indicator_of_mem hy, fLD_eq_pEval, ind]
          by_cases hxy : y ≤ 1 / 2 - x
          · rw [if_pos (by linarith), if_pos hxy, mul_one, show 20 * (x + y) = 20 * x + 20 * y by ring]
          · rw [if_neg (by intro h; exact hxy (by linarith)), if_neg hxy]; ring
        · simp [Set.indicator_of_notMem hy]
      simp_rw [hpt]
      have hint : ∀ k ∈ Finset.range 10,
          IntegrableOn (Set.indicator (cellSet k)
            (fun y => (y ^ e / (e.factorial : ℝ) * (pEval (ldPoly L) (20 * x + 20 * y) * pEval (g2.getD k []) (20 * y))) *
              ind (y ≤ 1 / 2 - x))) (Set.Ici 0) := by
        intro k hk
        set Fk : ℝ → ℝ := fun y => y ^ e / (e.factorial : ℝ) * (pEval (ldPoly L) (20 * x + 20 * y) * pEval (g2.getD k []) (20 * y))
        have hcont : Continuous Fk :=
          ((continuous_pow e).div_const _).mul
            (((pEval_continuous _).comp (continuous_const.add (continuous_const.mul continuous_id))).mul
              ((pEval_continuous _).comp (continuous_const.mul continuous_id)))
        have hcell : IntegrableOn (fun y => Fk y * ind (y ≤ 1 / 2 - x)) (cellSet k) := by
          have hIcc : Integrable Fk (volume.restrict (cellSet k)) :=
            hcont.integrableOn_Icc.mono_set (cellSet_subset_Icc (Finset.mem_range.mp hk))
          refine hIcc.mono ?_ ?_
          · exact (hcont.measurable.mul (measurable_ind_le measurable_id measurable_const)).aestronglyMeasurable
          · filter_upwards with y
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_ind_le _)
        exact integrableOn_cellSet_indicator (Finset.mem_range.mp hk) hcell
      rw [integral_finsetSum _ hint]
      have hterm : ∀ k ∈ Finset.range 10,
          ∫ y in Set.Ici (0 : ℝ), Set.indicator (cellSet k)
            (fun y => (y ^ e / (e.factorial : ℝ) * (pEval (ldPoly L) (20 * x + 20 * y) * pEval (g2.getD k []) (20 * y))) *
              ind (y ≤ 1 / 2 - x)) y =
          (1 / ((20 : ℝ) ^ (e + 1) * (e.factorial : ℝ))) *
            (if k < 9 - c then pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
             else if k = 9 - c then pEval (pwInnerPartCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
             else 0) := by
        intro k hk
        have hk10 : k < 10 := Finset.mem_range.mp hk
        rw [integral_cellSet k hk10]
        set Fk : ℝ → ℝ := fun y => y ^ e / (e.factorial : ℝ) * (pEval (ldPoly L) (20 * x + 20 * y) * pEval (g2.getD k []) (20 * y))
        have hre : ∀ y : ℝ, Fk y = (1 / ((20 : ℝ) ^ e * (e.factorial : ℝ))) *
            ((20 * y) ^ e * pEvalList (pExpandAdd (ldPoly L)) (20 * x) (20 * y) * pEval (g2.getD k []) (20 * y)) := by
          intro y
          dsimp only [Fk]
          rw [← pEval_pExpandAdd, mul_pow]
          have h20 : (20 : ℝ) ^ e ≠ 0 := by positivity
          have hf : (e.factorial : ℝ) ≠ 0 := by positivity
          field_simp
        by_cases hlt : k < 9 - c
        · rw [if_pos hlt]
          have hle1 : (((k + 1 : ℕ) : ℝ) / 20) ≤ 1 / 2 - x := by
            have : (k + 1 : ℕ) ≤ 9 - c := by omega
            have : ((k + 1 : ℕ) : ℝ) ≤ (9 : ℝ) - (c : ℝ) := by
              rw [show (9 : ℝ) - (c : ℝ) = ((9 - c : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
              exact_mod_cast this
            linarith
          have hcongr : ∀ y ∈ Set.uIoc ((k : ℝ) / 20) (((k + 1 : ℕ) : ℝ) / 20), Fk y * ind (y ≤ 1 / 2 - x) = Fk y := by
            intro y hy
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hy
            unfold ind; rw [if_pos (hy.2.trans hle1), mul_one]
          have hstep : ∫ y in ((k : ℝ) / 20)..(((k + 1 : ℕ) : ℝ) / 20), Fk y * ind (y ≤ 1 / 2 - x) =
              ∫ y in ((k : ℝ) / 20)..(((k + 1 : ℕ) : ℝ) / 20), Fk y :=
            intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr)
          rw [hstep]
          simp_rw [hre]
          rw [intervalIntegral.integral_const_mul,
            integral_scale20 (fun t => t ^ e * pEvalList (pExpandAdd (ldPoly L)) (20 * x) t * pEval (g2.getD k []) t),
            ← pEval_pwInnerFullCell, pow_succ]
          ring
        · by_cases heq : k = 9 - c
          · rw [if_neg hlt, if_pos heq]
            have hlo : (k : ℝ) / 20 ≤ 1 / 2 - x := by
              have : (k : ℝ) = 9 - (c : ℝ) := by rw [heq, Nat.cast_sub (by omega)]; norm_num
              linarith
            have hhi : 1 / 2 - x ≤ ((k + 1 : ℕ) : ℝ) / 20 := by
              have : ((k + 1 : ℕ) : ℝ) = 10 - (c : ℝ) := by rw [heq]; push_cast; rw [Nat.cast_sub (by omega)]; norm_num; ring
              linarith
            have hcontF : Continuous Fk :=
              ((continuous_pow e).div_const _).mul
                (((pEval_continuous _).comp (continuous_const.add (continuous_const.mul continuous_id))).mul
                  ((pEval_continuous _).comp (continuous_const.mul continuous_id)))
            have hint1 : IntervalIntegrable (fun y => Fk y * ind (y ≤ 1 / 2 - x)) volume ((k : ℝ) / 20) (1 / 2 - x) := by
              refine (hcontF.intervalIntegrable ((k : ℝ) / 20) (1 / 2 - x)).congr_ae ?_
              rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
              refine Filter.Eventually.of_forall fun y hy => ?_
              rw [Set.uIoc_of_le hlo] at hy; unfold ind; rw [if_pos hy.2, mul_one]
            have hint2 : IntervalIntegrable (fun y => Fk y * ind (y ≤ 1 / 2 - x)) volume (1 / 2 - x) (((k + 1 : ℕ) : ℝ) / 20) := by
              refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
              rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
              refine Filter.Eventually.of_forall fun y hy => ?_
              rw [Set.uIoc_of_le hhi] at hy; unfold ind; rw [if_neg (not_le.mpr hy.1), mul_zero]
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
            have hz2 : ∫ y in (1 / 2 - x)..(((k + 1 : ℕ) : ℝ) / 20), Fk y * ind (y ≤ 1 / 2 - x) = 0 := by
              rw [← intervalIntegral.integral_zero (a := 1 / 2 - x) (b := ((k + 1 : ℕ) : ℝ) / 20)]
              refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
              rw [Set.uIoc_of_le hhi] at hy; unfold ind; rw [if_neg (not_le.mpr hy.1), mul_zero]
            have h1eq : ∫ y in ((k : ℝ) / 20)..(1 / 2 - x), Fk y * ind (y ≤ 1 / 2 - x) =
                ∫ y in ((k : ℝ) / 20)..(1 / 2 - x), Fk y := by
              refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
              rw [Set.uIoc_of_le hlo] at hy; unfold ind; rw [if_pos hy.2, mul_one]
            rw [hz2, add_zero, h1eq, show (1 / 2 - x : ℝ) = (10 - 20 * x) / 20 by ring]
            simp_rw [hre]
            rw [intervalIntegral.integral_const_mul,
              integral_scale20 (fun t => t ^ e * pEvalList (pExpandAdd (ldPoly L)) (20 * x) t * pEval (g2.getD k []) t),
              ← pEval_pwInnerPartCell, pow_succ]
            ring
          · rw [if_neg hlt, if_neg heq, mul_zero]
            have hgt : 1 / 2 - x ≤ (k : ℝ) / 20 := by
              have : 10 - c ≤ k := by omega
              have : (10 : ℝ) - (c : ℝ) ≤ (k : ℝ) := by
                rw [show (10 : ℝ) - (c : ℝ) = ((10 - c : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
                exact_mod_cast this
              linarith
            rw [← intervalIntegral.integral_zero (a := (k : ℝ) / 20) (b := ((k + 1 : ℕ) : ℝ) / 20)]
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hy
            have : ¬ y ≤ 1 / 2 - x := not_le.mpr (lt_of_le_of_lt hgt hy.1)
            unfold ind; rw [if_neg this, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsplit : ∑ k ∈ Finset.range 10,
          (if k < 9 - c then pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
           else if k = 9 - c then pEval (pwInnerPartCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
           else 0) =
          (∑ k ∈ Finset.range (9 - c), pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)) +
          pEval (pwInnerPartCell e (9 - c) (pExpandAdd (ldPoly L)) (g2.getD (9 - c) [])) (20 * x) := by
        have h9c : 9 - c < 10 := by omega
        have hsum1 : ∑ k ∈ Finset.range 10,
            (if k < 9 - c then pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
             else if k = 9 - c then pEval (pwInnerPartCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x)
             else 0) =
            (∑ k ∈ Finset.range 10, if k < 9 - c then pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x) else 0) +
            (∑ k ∈ Finset.range 10, if k = 9 - c then pEval (pwInnerPartCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h1 : k < 9 - c
          · simp only [h1, ↓reduceIte, show ¬ k = 9 - c by omega, add_zero]
          · by_cases h2 : k = 9 - c
            · subst h2; simp [lt_irrefl]
            · simp only [h1, h2, ↓reduceIte, add_zero]
        rw [hsum1, Finset.sum_ite_eq' (Finset.range 10) (9 - c), if_pos (Finset.mem_range.mpr h9c)]
        congr 1
        rw [← Finset.sum_filter]
        have hf : (Finset.range 10).filter (fun k => k < 9 - c) = Finset.range (9 - c) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
      rw [hsplit]
      have hlist : (List.map ((fun p => pEval p (20 * x)) ∘ fun k => pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k []))
            (List.range (9 - c))).sum =
          ∑ k ∈ Finset.range (9 - c), pEval (pwInnerFullCell e k (pExpandAdd (ldPoly L)) (g2.getD k [])) (20 * x) := by
        have aux : ∀ (f : ℕ → ℝ) (n : ℕ), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
          intro f n; induction n with
          | zero => simp
          | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, ihn, Finset.sum_range_succ]; simp
        exact aux _ _
      rw [hlist]
      push_cast; rfl
  · push Not at hx2
    rw [evalPW_zero_of_gt hx2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp only [Set.mem_Ici] at hy
    have hge : 1 / 2 < x + sv E y := by linarith [sv_nonneg E hy]
    rw [fLD_eq_pEval, if_neg (not_le.mpr hge), zero_mul, mul_zero]
theorem Dop_Phi_m3_zero {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (m : Fin 4 → ℕ) (hm3 : m 3 = 0) :
    Dop m (Phi f1 f2 f3 f4) =
      ∫ x in Set.Ici (0 : ℝ), nw (ce (m 2)) x *
        ((∫ y in Set.Ici (0 : ℝ), nw (ce (m 0)) y * (f1 (sv (ce (m 2)) x + sv (ce (m 0)) y) * f4 (sv (ce (m 0)) y))) *
         (∫ z in Set.Ici (0 : ℝ), nw (ce (m 1)) z * (f3 (sv (ce (m 2)) x + sv (ce (m 1)) z) * f2 (sv (ce (m 1)) z)))) := by
  rw [Dop, splitAt (2 : Fin 4) _ (dop_integrable m (Phi_nice h1 h2 h3 h4))]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ => ?_
  have hp : ∀ y : Fin 3 → ℝ,
      (∏ k, nw (ce (m k)) ((Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) k)) *
        Phi f1 f2 f3 f4 (fun k => sv (ce (m k)) ((Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) k)) =
      nw (ce (m 2)) x * ∏ i : Fin 3,
        (![fun t => nw (ce (m 0)) t * (f1 (sv (ce (m 2)) x + sv (ce (m 0)) t) * f4 (sv (ce (m 0)) t)),
          fun t => nw (ce (m 1)) t * (f3 (sv (ce (m 2)) x + sv (ce (m 1)) t) * f2 (sv (ce (m 1)) t)),
          fun t => ind (t ≤ 1)] : Fin 3 → ℝ → ℝ) i (y i) := by
    intro y
    have c0 : (Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) 0 = y 0 := rfl
    have c1 : (Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) 1 = y 1 := rfl
    have c2 : (Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) 2 = x := rfl
    have c3 : (Fin.insertNth (2 : Fin 4) x y : Fin 4 → ℝ) 3 = y 2 := rfl
    simp only [Phi, Fin.prod_univ_four, Fin.prod_univ_three, c0, c1, c2, c3, hm3, ce, if_true,
      nw, sv, add_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hp]
  rw [integral_const_mul, setIntegral_Ici_prod]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, int_ind_one, mul_one]
theorem Dop_Phi_m1_zero {f1 f2 f3 f4 : ℝ → ℝ} (h1 : N1 f1) (h2 : N1 f2) (h3 : N1 f3) (h4 : N1 f4)
    (m : Fin 4 → ℕ) (hm1 : m 1 = 0) :
    Dop m (Phi f1 f2 f3 f4) =
      ∫ x in Set.Ici (0 : ℝ), nw (ce (m 0)) x *
        ((∫ y in Set.Ici (0 : ℝ), nw (ce (m 2)) y * (f1 (sv (ce (m 0)) x + sv (ce (m 2)) y) * f3 (sv (ce (m 2)) y))) *
         (∫ z in Set.Ici (0 : ℝ), nw (ce (m 3)) z * (f4 (sv (ce (m 0)) x + sv (ce (m 3)) z) * f2 (sv (ce (m 3)) z)))) := by
  rw [Dop, split0 _ (dop_integrable m (Phi_nice h1 h2 h3 h4))]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ => ?_
  have hp : ∀ y : Fin 3 → ℝ,
      (∏ k, nw (ce (m k)) ((Fin.cons x y : Fin 4 → ℝ) k)) *
        Phi f1 f2 f3 f4 (fun k => sv (ce (m k)) ((Fin.cons x y : Fin 4 → ℝ) k)) =
      nw (ce (m 0)) x * ∏ i : Fin 3,
        (![fun t => ind (t ≤ 1),
          fun t => nw (ce (m 2)) t * (f1 (sv (ce (m 0)) x + sv (ce (m 2)) t) * f3 (sv (ce (m 2)) t)),
          fun t => nw (ce (m 3)) t * (f4 (sv (ce (m 0)) x + sv (ce (m 3)) t) * f2 (sv (ce (m 3)) t))] : Fin 3 → ℝ → ℝ) i (y i) := by
    intro y
    have c0 : (Fin.cons x y : Fin 4 → ℝ) 0 = x := rfl
    have c1 : (Fin.cons x y : Fin 4 → ℝ) 1 = y 0 := rfl
    have c2 : (Fin.cons x y : Fin 4 → ℝ) 2 = y 1 := rfl
    have c3 : (Fin.cons x y : Fin 4 → ℝ) 3 = y 2 := rfl
    simp only [Phi, Fin.prod_univ_four, Fin.prod_univ_three, c0, c1, c2, c3, hm1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hce0 : ce 0 = 0 := rfl
    have hnw0 : nw 0 (y 0) = ind (y 0 ≤ 1) := rfl
    have hsv0 : sv 0 (y 0) = 0 := rfl
    rw [hce0, hnw0, hsv0, zero_add, add_zero, add_comm (sv (ce (m 2)) (y 1))]
    ring
  simp_rw [hp]
  rw [integral_const_mul, setIntegral_Ici_prod]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, int_ind_one, one_mul]
def fHat (m : ℕ) : ℝ → ℝ := evalPW (hatPW m)
theorem fHat_N1 (m : ℕ) : N1 (fHat m) := evalPW_N1 (hatPW m)
theorem fHat_eq_hat {m : ℕ} (hm : m < 9) {x : ℝ} (hx : 0 < x) :
    Distinct67.hat 20 m x = fHat m x := by
  unfold fHat
  by_cases hx2 : x ≤ 1 / 2
  · obtain ⟨c, hc, hxc⟩ := mem_cellSet_unique hx.le hx2
    rw [evalPW_of_mem hc hxc, hatPW, map_range10_getD [] _ hc]
    obtain ⟨hlo, hhi⟩ := cellSet_bounds hxc
    have hhi_lt : c ≠ 9 → 20 * x < (c : ℝ) + 1 := by
      intro h9; unfold cellSet at hxc; rw [if_neg h9] at hxc; have := hxc.2; push_cast at this; linarith
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Distinct67.hat, if_true, Nat.cast_ofNat]
      by_cases hc0 : c = 0
      · subst hc0
        have hlt1 : 20 * x < 1 := by simpa using hhi_lt (by omega)
        rw [if_pos ⟨hx, by linarith⟩, if_pos rfl]
        simp [pEval]; ring
      · rw [if_neg hc0]
        have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
        by_cases heq1 : x ≤ 1 / 20
        · rw [if_pos ⟨hx, heq1⟩, pEval_nil]; linarith
        · rw [if_neg (fun h => heq1 h.2), pEval_nil]
    · simp only [Distinct67.hat, if_neg hm0, Nat.cast_ofNat]
      by_cases h1 : c + 1 = m
      · rw [if_pos h1]
        have hcm : (c : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h1
        simp only [pEval_cons, pEval_nil, mul_zero, add_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rw [if_neg h1]
        by_cases h2 : c = m
        · rw [if_pos h2]
          subst h2
          simp only [pEval_cons, pEval_nil, mul_zero, add_zero, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Rat.cast_neg]
          rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
          ring
        · rw [if_neg h2, pEval_nil]
          have hcase : c + 1 < m ∨ m + 1 ≤ c := by omega
          rcases hcase with hlt | hge
          · have : (c : ℝ) + 1 ≤ (m : ℝ) - 1 := by
              have : c + 2 ≤ m := by omega
              have : ((c + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
              push_cast at this; linarith
            rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
          · have : (m : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hge
            rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  · push Not at hx2
    rw [evalPW_zero_of_gt hx2]
    unfold Distinct67.hat
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have hbad : ¬ (0 < x ∧ x ≤ 1 / ((20 : ℕ) : ℝ)) := by
        intro h; have h2 := h.2; norm_num at h2; linarith
      rw [if_neg hbad]
    · rw [if_neg hm0]
      have hm8 : (m : ℝ) ≤ 8 := by exact_mod_cast (show m ≤ 8 by omega)
      have h20 : ((20 : ℕ) : ℝ) * x - (m : ℝ) > 2 := by norm_num; linarith
      rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
theorem hat_KEq (h : ℕ) (hh1 : 8 ≤ h) (hh2 : h < 17) :
    KEq (letterOf h).kern (sk 1 (fHat (h - 8))) := by
  have hJ : h % 28 < 4 ∨ 8 ≤ h % 28 := Or.inr (by omega)
  rw [letterOf_kern_J hJ]
  have hjf : jfun h = Distinct67.hat 20 (h - 8) := by
    interval_cases h <;> rfl
  have hjk : jk (jfun h) = Kern.single 1 (fun u => Distinct67.hat 20 (h - 8) (u 0)) := by
    unfold jk; rw [hjf]
  rw [hjk]
  unfold sk
  refine KEq.single fun v hv => ?_
  simp only [Fin.sum_univ_one]
  exact fHat_eq_hat (by omega) (hv 0)
theorem hat_ldeg (h : ℕ) (hh1 : 8 ≤ h) (hh2 : h < 17) : ldeg h = 1 := by
  interval_cases h <;> rfl
theorem Hf_fHat_zero (m : ℕ) (hm : m < 9) :
    Hf (fHat m) 0 = fLD (hatFlatLD m) 0 := by
  have h1 : Hf (fHat m) 0 = ∫ v in Set.Ici (0 : ℝ), nw 2 v * evalPW (hatPW m) (sv 2 v) := by
    unfold Hf fHat
    refine setIntegral_congr_fun measurableSet_Ici fun v _ => ?_
    simp [nw, sv]
  rw [h1, pwInt_sound 2 (hatPW m)]
  have hq : pwInt 2 (hatPW m) = if m = 0 then 1 / 2400 else (m : ℚ) / 400 := by
    interval_cases m <;> decide +kernel
  rw [hq]
  unfold hatFlatLD fLD
  by_cases hm0 : m = 0
  · subst hm0; norm_num [hev]
  · rw [if_neg hm0, if_neg hm0, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp [hev_cons, hev_nil]
def ArgH.fn : ArgH → ℝ → ℝ
  | .ld L => fLD L
  | .hat m => fHat m
theorem ArgH.fn_N1 : ∀ a : ArgH, N1 a.fn
  | .ld L => fLD_N1 L
  | .hat m => fHat_N1 m
theorem ArgH.fn_eq_evalPW : ∀ (a : ArgH) {x : ℝ}, 0 ≤ x → a.fn x = evalPW a.pw x
  | .ld L, _, hx => fLD_eq_evalPW L hx
  | .hat _, _, _ => rfl
theorem dopHatQ_sound (L1 : LD) (g2 : List (List ℚ)) (L3 : LD) (a4 : ArgH)
    (m0 m1 m2 m3 : ℕ) (hcond : m3 = 0 ∨ (m1 = 0 ∧ ∀ m4, a4 = .hat m4 → m0 = 0)) :
    Dop ![m0, m1, m2, m3] (Phi (fLD L1) (evalPW g2) (fLD L3) a4.fn) =
      (dopHatQ L1 g2 L3 a4 m0 m1 m2 m3 : ℝ) := by
  unfold dopHatQ
  simp only [ceC_eq]
  by_cases hm3 : m3 = 0
  · rw [if_pos hm3, Dop_Phi_m3_zero (fLD_N1 L1) (evalPW_N1 g2) (fLD_N1 L3) a4.fn_N1 _ hm3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have hcongr : ∀ x ∈ Set.Ici (0 : ℝ),
        nw (ce m2) x *
          ((∫ y in Set.Ici (0 : ℝ), nw (ce m0) y * (fLD L1 (sv (ce m2) x + sv (ce m0) y) * a4.fn (sv (ce m0) y))) *
           (∫ z in Set.Ici (0 : ℝ), nw (ce m1) z * (fLD L3 (sv (ce m2) x + sv (ce m1) z) * evalPW g2 (sv (ce m1) z)))) =
        nw (ce m2) x * evalPW (pwMul (pwInner (ce m0) (ldPoly L1) a4.pw) (pwInner (ce m1) (ldPoly L3) g2)) (sv (ce m2) x) := by
      intro x hx
      have hs2 : 0 ≤ sv (ce m2) x := sv_nonneg _ hx
      have hA : ∫ y in Set.Ici (0 : ℝ), nw (ce m0) y * (fLD L1 (sv (ce m2) x + sv (ce m0) y) * a4.fn (sv (ce m0) y)) =
          evalPW (pwInner (ce m0) (ldPoly L1) a4.pw) (sv (ce m2) x) := by
        rw [← pwInner_sound (ce m0) L1 a4.pw hs2]
        refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
        rw [a4.fn_eq_evalPW (sv_nonneg _ hy)]
      rw [hA, pwInner_sound (ce m1) L3 g2 hs2, evalPW_mul _ _ hs2]
    rw [setIntegral_congr_fun measurableSet_Ici hcongr, pwInt_sound]
  · rw [if_neg hm3]
    have hrest := hcond.resolve_left hm3
    have hm1 : m1 = 0 := hrest.1
    rw [Dop_Phi_m1_zero (fLD_N1 L1) (evalPW_N1 g2) (fLD_N1 L3) a4.fn_N1 _ hm1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    cases a4 with
    | ld L4 =>
      dsimp only [ArgH.fn]
      have hcongr : ∀ x ∈ Set.Ici (0 : ℝ),
          nw (ce m0) x *
            ((∫ y in Set.Ici (0 : ℝ), nw (ce m2) y * (fLD L1 (sv (ce m0) x + sv (ce m2) y) * fLD L3 (sv (ce m2) y))) *
             (∫ z in Set.Ici (0 : ℝ), nw (ce m3) z * (fLD L4 (sv (ce m0) x + sv (ce m3) z) * evalPW g2 (sv (ce m3) z)))) =
          nw (ce m0) x * evalPW (pwMul (pwInner (ce m2) (ldPoly L1) (ldPW L3)) (pwInner (ce m3) (ldPoly L4) g2)) (sv (ce m0) x) := by
        intro x hx
        have hs0 : 0 ≤ sv (ce m0) x := sv_nonneg _ hx
        have hA : ∫ y in Set.Ici (0 : ℝ), nw (ce m2) y * (fLD L1 (sv (ce m0) x + sv (ce m2) y) * fLD L3 (sv (ce m2) y)) =
            evalPW (pwInner (ce m2) (ldPoly L1) (ldPW L3)) (sv (ce m0) x) := by
          rw [← pwInner_sound (ce m2) L1 (ldPW L3) hs0]
          refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
          rw [fLD_eq_evalPW L3 (sv_nonneg _ hy)]
        rw [hA, pwInner_sound (ce m3) L4 g2 hs0, evalPW_mul _ _ hs0]
      rw [setIntegral_congr_fun measurableSet_Ici hcongr, pwInt_sound]
    | hat m4 =>
      have hm0 : m0 = 0 := hrest.2 m4 rfl
      subst hm0
      dsimp only [ArgH.fn]
      have hce0 : ce 0 = 0 := rfl
      have hnw0 : ∀ x, nw 0 x = ind (x ≤ 1) := fun _ => rfl
      have hsv0 : ∀ x, sv 0 x = 0 := fun _ => rfl
      simp only [hce0, hnw0, hsv0, zero_add, Rat.cast_mul]
      rw [integral_mul_const, int_ind_one, one_mul]
      have hA : ∫ y in Set.Ici (0 : ℝ), nw (ce m2) y * (fLD L1 (sv (ce m2) y) * fLD L3 (sv (ce m2) y)) =
          (pwInt (ce m2) (pwMul (ldPW L1) (ldPW L3)) : ℝ) := by
        rw [← pwInt_sound (ce m2) (pwMul (ldPW L1) (ldPW L3))]
        refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
        have hsy := sv_nonneg (ce m2) hy
        rw [fLD_eq_evalPW L1 hsy, fLD_eq_evalPW L3 hsy, evalPW_mul _ _ hsy]
      have hB : ∫ z in Set.Ici (0 : ℝ), nw (ce m3) z * (fHat m4 (sv (ce m3) z) * evalPW g2 (sv (ce m3) z)) =
          (pwInt (ce m3) (pwMul (hatPW m4) g2) : ℝ) := by
        rw [← pwInt_sound (ce m3) (pwMul (hatPW m4) g2)]
        refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
        dsimp only [fHat]
        rw [evalPW_mul _ _ (sv_nonneg (ce m3) hz)]
      rw [hA, hB]
theorem diagHatQ_sound (L1 : LD) (d2 : ℕ) (g2 : List (List ℚ)) (L3 : LD) (a4 : ArgH)
    (hd2 : d2 ≤ 1) (hr : L1.1 + d2 = L3.1 + a4.deg) :
    ((L1.1 + d2).factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin (L1.1 + d2) → ℝ), (∏ i, u i) *
        ((sk L1.1 (fLD L1) * sk d2 (evalPW g2)).f (L1.1 + d2) u *
          (sk L3.1 (fLD L3) * sk a4.deg a4.fn).f (L1.1 + d2) u) =
      (diagHatQ L1 d2 g2 L3 a4 : ℝ) := by
  rw [diag_int (fLD_N1 L1) (evalPW_N1 g2) (fLD_N1 L3) a4.fn_N1 rfl hr.symm]
  unfold diagHatQ
  dsimp only
  rw [sumQ_map_range]
  push_cast
  rw [← mul_assoc]
  have hc : (((L1.1 + d2).factorial : ℝ))⁻¹ * (((L1.1 + d2).choose L1.1 : ℕ) : ℝ) =
      ((L1.1.factorial : ℝ) * (d2.factorial : ℝ))⁻¹ := by
    rw [choose_real']
    have h1 : ((L1.1 + d2).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (L1.1.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (d2.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hc, one_div]
  simp only [mul_inv_rev, mul_comm]
  rw [mul_comm ((d2.factorial : ℝ)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : j ≤ L1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hle : j ≤ L3.1 ∧ L3.1 - j ≤ d2
  · rw [if_pos hle.1, if_pos hle]
    push_cast
    congr 1
    have hcond : (d2 + j - L3.1 = 0) ∨ (L3.1 - j = 0 ∧ ∀ m4, a4 = .hat m4 → L1.1 - j = 0) := by
      rcases Nat.eq_zero_or_pos (d2 + j - L3.1) with hz | hpos
      · exact Or.inl hz
      · refine Or.inr ⟨by omega, fun m4 ha4 => ?_⟩
        subst ha4; simp only [ArgH.deg] at hr; omega
    rw [mj]
    exact dopHatQ_sound L1 g2 L3 a4 (L1.1 - j) (L3.1 - j) j (d2 + j - L3.1) hcond
  · rw [if_neg hle, Rat.cast_zero]
    by_cases h1 : j ≤ L3.1
    · have h2 : d2 < L3.1 - j := by omega
      rw [if_pos h1, Nat.choose_eq_zero_of_lt h2]
      simp
    · rw [if_neg h1, zero_mul]
def ArgHFlatOK : ArgH → Option LD → Prop
  | .ld L4, some F4 => ∃ k4 ≤ 8, L4 = lgetLD lets k4 ∧ F4 = lgetLD flats k4
  | .hat m4, none => m4 < 9
  | _, _ => False
theorem lets_a_pos (a : ℕ) (ha1 : 4 ≤ a) (ha2 : a < 8) : (lgetLD lets (a + 1)).1 ≠ 0 := by
  interval_cases a <;>
    simp [show lgetLD lets 5 = (2, [1], 1) from rfl, show lgetLD lets 6 = (3, [1], 1) from rfl,
          show lgetLD lets 7 = (2, [0, 1], 4) from rfl, show lgetLD lets 8 = (3, [0, 1], 6) from rfl]
theorem off_diag_hat_left (a : ℕ) (ha1 : 4 ≤ a) (ha2 : a < 8) (m2 : ℕ) (hm2 : m2 < 9)
    (L3 : LD) (a4 : ArgH) {s : ℕ} (hs : L3.1 + a4.deg = s) (hr : (lgetLD lets (a + 1)).1 + 1 = s + 1) :
    -((s.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (s + 1) → ℝ), (∏ i, w i) *
      ((sk (lgetLD lets (a + 1)).1 (fLD (lgetLD lets (a + 1))) * sk 1 (fHat m2)).f (s + 1) w *
        (sk L3.1 (fLD L3) * sk a4.deg a4.fn).f s (Fin.init w))) =
      -((diagHatQ (lgetLD lets (a + 1)) 0 (ldPW (hatFlatLD m2)) L3 a4 +
          (if (lgetLD lets (a + 1)).1 = 0 then 0 else diagHatQ (lgetLD flats (a + 1)) 1 (hatPW m2) L3 a4) : ℚ) : ℝ) := by
  have hd1 : (lgetLD lets (a + 1)).1 ≠ 0 := lets_a_pos a ha1 ha2
  obtain ⟨e1, _, e3⟩ := flat_ok (a + 1) (by omega) hd1
  rw [off_int (fLD_N1 _) (fHat_N1 m2) (fLD_N1 L3) a4.fn_N1]
  have h1 : (s.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) *
      ((sk (lgetLD lets (a + 1)).1 (fLD (lgetLD lets (a + 1))) * skm 1 (Hf (fHat m2))).f s u * (sk L3.1 (fLD L3) * sk a4.deg a4.fn).f s u) =
      (diagHatQ (lgetLD lets (a + 1)) 0 (ldPW (hatFlatLD m2)) L3 a4 : ℝ) := by
    have hsk : skm 1 (Hf (fHat m2)) = sk 0 (Hf (fHat m2)) := rfl
    rw [hsk]
    have hs1 : (lgetLD lets (a + 1)).1 + 0 = s := by omega
    subst hs1
    rw [← diagHatQ_sound (lgetLD lets (a + 1)) 0 (ldPW (hatFlatLD m2)) L3 a4 (by omega) hs.symm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_right _ _ _ _ (evalPW (ldPW (hatFlatLD m2))) (fun y _ h0 => by
      rw [h0 rfl, Hf_fHat_zero m2 hm2, fLD_eq_evalPW _ le_rfl]) _ u fun i => hu i]
  have h2 : (s.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin s → ℝ), (∏ i, u i) *
      ((skm (lgetLD lets (a + 1)).1 (Hf (fLD (lgetLD lets (a + 1)))) * sk 1 (fHat m2)).f s u * (sk L3.1 (fLD L3) * sk a4.deg a4.fn).f s u) =
      (diagHatQ (lgetLD flats (a + 1)) 1 (hatPW m2) L3 a4 : ℝ) := by
    have hsk : skm (lgetLD lets (a + 1)).1 (Hf (fLD (lgetLD lets (a + 1)))) =
        sk (lgetLD flats (a + 1)).1 (Hf (fLD (lgetLD lets (a + 1)))) := by
      simp only [skm, hd1, if_false, e1]
    rw [hsk]
    have hs2 : (lgetLD flats (a + 1)).1 + 1 = s := by omega
    subst hs2
    rw [← diagHatQ_sound (lgetLD flats (a + 1)) 1 (hatPW m2) L3 a4 le_rfl hs.symm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
    simp only [Set.mem_Ici] at hu
    rw [skk_congr_left _ _ _ (fLD (lgetLD flats (a + 1))) _ (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm) _ u fun i => hu i]
    rfl
  rw [mul_add, h1, h2, if_neg hd1]
  push_cast; ring
theorem off_diag_hat_right (L1 : LD) (m2 : ℕ) (k3 : ℕ) (hk3 : k3 ≤ 8) (a4 : ArgH) (f4opt : Option LD)
    (h4 : ArgHFlatOK a4 f4opt)
    {r : ℕ} (hr : L1.1 + 1 = r) (hs : (lgetLD lets k3).1 + a4.deg = r + 1) :
    -((r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), (∏ i, w i) *
      ((sk (lgetLD lets k3).1 (fLD (lgetLD lets k3)) * sk a4.deg a4.fn).f (r + 1) w *
        (sk L1.1 (fLD L1) * sk 1 (fHat m2)).f r (Fin.init w))) =
      -((offHatRightTerm L1 m2 (lgetLD lets k3) a4 f4opt +
          (if (lgetLD lets k3).1 = 0 then 0 else diagHatQ L1 1 (hatPW m2) (lgetLD flats k3) a4) : ℚ) : ℝ) := by
  rw [off_int (fLD_N1 _) a4.fn_N1 (fLD_N1 L1) (fHat_N1 m2)]
  have h1 : (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
      ((sk (lgetLD lets k3).1 (fLD (lgetLD lets k3)) * skm a4.deg (Hf a4.fn)).f r u * (sk L1.1 (fLD L1) * sk 1 (fHat m2)).f r u) =
      (offHatRightTerm L1 m2 (lgetLD lets k3) a4 f4opt : ℝ) := by
    cases a4 with
    | ld L4 =>
      cases f4opt with
      | none => exact False.elim h4
      | some F4 =>
        obtain ⟨k4, hk4, rfl, rfl⟩ := h4
        unfold offHatRightTerm
        by_cases hd4 : (lgetLD lets k4).1 = 0
        · simp [ArgH.deg, skm, hd4, mul_zero, Kern.zero_f]
        · simp only [ArgH.deg, if_neg hd4]
          obtain ⟨e1, _, e3⟩ := flat_ok k4 hk4 hd4
          have hsk : skm (lgetLD lets k4).1 (Hf (fLD (lgetLD lets k4))) = sk (lgetLD flats k4).1 (Hf (fLD (lgetLD lets k4))) := by
            simp only [skm, hd4, if_false, e1]
          rw [ArgH.fn, hsk]
          subst hr
          have hdeg : L1.1 + 1 = (lgetLD lets k3).1 + (ArgH.ld (lgetLD flats k4)).deg := by
            simp only [ArgH.deg] at hs ⊢; omega
          rw [← diagHatQ_sound L1 1 (hatPW m2) (lgetLD lets k3) (.ld (lgetLD flats k4)) le_rfl hdeg]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
          simp only [Set.mem_Ici] at hu
          dsimp only [ArgH.deg, ArgH.fn]
          rw [skk_congr_right _ _ _ _ (fLD (lgetLD flats k4)) (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm) _ u fun i => hu i,
            mul_comm ((sk (lgetLD lets k3).1 (fLD (lgetLD lets k3)) * sk (lgetLD flats k4).1 (fLD (lgetLD flats k4))).f _ u)]
          rfl
    | hat m4 =>
      cases f4opt with
      | some _ => exact False.elim h4
      | none =>
        unfold offHatRightTerm
        have hm4 : m4 < 9 := h4
        have hsk : skm 1 (Hf (fHat m4)) = sk 0 (Hf (fHat m4)) := rfl
        rw [ArgH.deg, ArgH.fn, hsk]
        subst hr
        have hd0 : (hatFlatLD m4).1 = 0 := by unfold hatFlatLD; split_ifs <;> rfl
        have hdeg : L1.1 + 1 = (lgetLD lets k3).1 + (ArgH.ld (hatFlatLD m4)).deg := by
          simp only [ArgH.deg] at hs ⊢; omega
        rw [← diagHatQ_sound L1 1 (hatPW m2) (lgetLD lets k3) (.ld (hatFlatLD m4)) le_rfl hdeg]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
        simp only [Set.mem_Ici] at hu
        dsimp only [ArgH.deg, ArgH.fn]
        rw [hd0, skk_congr_right _ _ _ _ (fLD (hatFlatLD m4)) (fun y _ h0 => by rw [h0 rfl, Hf_fHat_zero m4 hm4]) _ u fun i => hu i,
          mul_comm ((sk (lgetLD lets k3).1 (fLD (lgetLD lets k3)) * sk 0 (fLD (hatFlatLD m4))).f _ u)]
        rfl
  have h2 : (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (∏ i, u i) *
      ((skm (lgetLD lets k3).1 (Hf (fLD (lgetLD lets k3))) * sk a4.deg a4.fn).f r u * (sk L1.1 (fLD L1) * sk 1 (fHat m2)).f r u) =
      ((if (lgetLD lets k3).1 = 0 then 0 else diagHatQ L1 1 (hatPW m2) (lgetLD flats k3) a4 : ℚ) : ℝ) := by
    by_cases hd3 : (lgetLD lets k3).1 = 0
    · simp [skm, hd3, zero_mul, Kern.zero_f]
    · simp only [if_neg hd3]
      obtain ⟨e1, _, e3⟩ := flat_ok k3 hk3 hd3
      have hsk : skm (lgetLD lets k3).1 (Hf (fLD (lgetLD lets k3))) = sk (lgetLD flats k3).1 (Hf (fLD (lgetLD lets k3))) := by
        simp only [skm, hd3, if_false, e1]
      rw [hsk]
      subst hr
      have hdeg : L1.1 + 1 = (lgetLD flats k3).1 + a4.deg := by omega
      rw [← diagHatQ_sound L1 1 (hatPW m2) (lgetLD flats k3) a4 le_rfl hdeg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
      simp only [Set.mem_Ici] at hu
      rw [skk_congr_left _ _ _ (fLD (lgetLD flats k3)) _ (fun y hy h0 => (e3 y hy (by rw [← e1]; exact h0)).symm) _ u fun i => hu i,
        mul_comm ((sk (lgetLD flats k3).1 (fLD (lgetLD flats k3)) * sk a4.deg a4.fn).f _ u)]
      rfl
  rw [mul_add, h1, h2]
  push_cast; ring
theorem pairHatWordQ_sound (a h : ℕ) (w' : List ℕ) (q : ℚ) (hq : pairHatWordQ a h w' = some q) :
    pairing (wkern [a, h]) (wkern w') = (q : ℝ) := by
  unfold pairHatWordQ at hq
  simp only [getLDC_eq, letsC_eq, flatsC_eq] at hq
  by_cases hok : 4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17
  · simp only [hok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq
    obtain ⟨ha1, ha2, hh1, hh2⟩ := hok
    have hA : KEq (wkern [a, h]) (sk (lgetLD lets (a + 1)).1 (fLD (lgetLD lets (a + 1))) * sk 1 (fHat (h - 8))) := by
      rw [wkern_cons, wkern_cons, wkern_nil, mul_one]
      exact KEq.mul (letter_KEq a ha2) (hat_KEq h hh1 hh2)
    have hdA : wdeg [a, h] = (lgetLD lets (a + 1)).1 + 1 := by
      simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ldeg_eq a ha2, hat_ldeg h hh1 hh2]
    set L1 := lgetLD lets (a + 1)
    set m2 := h - 8
    have hm2 : m2 < 9 := by omega
    have hcore : ∀ (k3 : ℕ) (hk3 : k3 ≤ 8) (a4 : ArgH) (f4opt : Option LD),
        ArgHFlatOK a4 f4opt →
        KEq (wkern w') (sk (lgetLD lets k3).1 (fLD (lgetLD lets k3)) * sk a4.deg a4.fn) →
        wdeg w' = (lgetLD lets k3).1 + a4.deg →
        (let L3 := lgetLD lets k3
         let F3 := lgetLD flats k3
         let F1 := lgetLD flats (a + 1)
         let g2 := hatPW m2
         let F2 := ldPW (hatFlatLD m2)
         let r := L1.1 + 1
         let s := L3.1 + a4.deg
         if r = s then some (diagHatQ L1 1 g2 L3 a4)
         else if r = s + 1 then
           let tA := diagHatQ L1 0 F2 L3 a4
           let tB := if L1.1 = 0 then 0 else diagHatQ F1 1 g2 L3 a4
           some (-(tA + tB))
         else if s = r + 1 then
           let tA := offHatRightTerm L1 m2 L3 a4 f4opt
           let tB := if L3.1 = 0 then 0 else diagHatQ L1 1 g2 F3 a4
           some (-(tA + tB))
         else some 0) = some q →
        pairing (wkern [a, h]) (wkern w') = (q : ℝ) := by
      intro k3 hk3 a4 f4opt h4 hC hdC hval
      have cA := wkern_conc [a, h]; rw [hdA] at cA
      have cC := wkern_conc w'; rw [hdC] at cC
      dsimp only at hval
      by_cases h1 : L1.1 + 1 = (lgetLD lets k3).1 + a4.deg
      · rw [if_pos h1] at hval; cases hval
        rw [← h1] at cC
        rw [pairing_conc_eq cA cC, setIntegral_KEq hA hC]
        exact diagHatQ_sound L1 1 (hatPW m2) (lgetLD lets k3) a4 le_rfl h1
      · rw [if_neg h1] at hval
        by_cases h2 : L1.1 + 1 = (lgetLD lets k3).1 + a4.deg + 1
        · rw [if_pos h2] at hval; cases hval
          rw [h2] at cA
          rw [pairing_conc_succ cA cC, setIntegral_KEq_succ hA hC, Rat.cast_neg]
          exact off_diag_hat_left a ha1 ha2 m2 hm2 (lgetLD lets k3) a4 rfl h2
        · rw [if_neg h2] at hval
          by_cases h3 : (lgetLD lets k3).1 + a4.deg = L1.1 + 1 + 1
          · rw [if_pos h3] at hval; cases hval
            rw [h3] at cC
            rw [pairing_comm, pairing_conc_succ cC cA, setIntegral_KEq_succ hC hA, Rat.cast_neg]
            exact off_diag_hat_right L1 m2 k3 hk3 a4 f4opt h4 rfl h3
          · rw [if_neg h3] at hval; cases hval
            rw [pairing_conc_far cA cC (by omega), Rat.cast_zero]
    match w', hq with
    | [b], hq =>
      dsimp only at hq
      by_cases hb : b < 8
      · rw [if_pos hb] at hq
        refine hcore 0 (by omega) (.ld (lgetLD lets (b + 1))) (some (lgetLD flats (b + 1)))
          ⟨b + 1, by omega, rfl, rfl⟩ ?_ ?_ hq
        · rw [wkern_cons, wkern_nil, mul_comm]
          exact KEq.mul one_KEq (letter_KEq b hb)
        · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ldeg_eq b hb, ArgH.deg]
          rw [show lgetLD lets 0 = (0, [1], 1) from rfl]; simp
      · rw [if_neg hb] at hq; cases hq
    | [b1, b2], hq =>
      dsimp only at hq
      by_cases hb12 : b1 < 8 ∧ b2 < 8
      · rw [if_pos hb12] at hq
        refine hcore (b1 + 1) (by omega) (.ld (lgetLD lets (b2 + 1))) (some (lgetLD flats (b2 + 1)))
          ⟨b2 + 1, by omega, rfl, rfl⟩ ?_ ?_ hq
        · rw [wkern_cons, wkern_cons, wkern_nil, mul_one]
          exact KEq.mul (letter_KEq b1 hb12.1) (letter_KEq b2 hb12.2)
        · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            ldeg_eq b1 hb12.1, ldeg_eq b2 hb12.2, ArgH.deg]
      · rw [if_neg hb12] at hq
        by_cases hbh : 4 ≤ b1 ∧ b1 < 8 ∧ 8 ≤ b2 ∧ b2 < 17
        · rw [if_pos hbh] at hq
          refine hcore (b1 + 1) (by omega) (.hat (b2 - 8)) none (show b2 - 8 < 9 by omega) ?_ ?_ hq
          · rw [wkern_cons, wkern_cons, wkern_nil, mul_one]
            exact KEq.mul (letter_KEq b1 hbh.2.1) (hat_KEq b2 hbh.2.2.1 hbh.2.2.2)
          · simp only [wdeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              ldeg_eq b1 hbh.2.1, hat_ldeg b2 hbh.2.2.1 hbh.2.2.2, ArgH.deg]
        · rw [if_neg hbh] at hq; cases hq
  · simp only [hok, decide_false, Bool.not_false, ↓reduceIte] at hq
    cases hq
theorem pairHatQ_sound (w w' : List ℕ) (q : ℚ) (hq : pairHatQ w w' = some q) :
    pairing (wkern w) (wkern w') = (q : ℝ) := by
  unfold pairHatQ at hq
  match w, hq with
  | [a, h], hq =>
    dsimp only at hq
    split_ifs at hq with hh
    · exact pairHatWordQ_sound a h w' q hq
    · match w', hq with
      | [a', h'], hq =>
        rw [pairing_comm]
        exact pairHatWordQ_sound a' h' [a, h] q hq
  | [], hq =>
    match w', hq with
    | [a', h'], hq =>
      rw [pairing_comm]; exact pairHatWordQ_sound a' h' [] q hq
  | [b], hq =>
    match w', hq with
    | [a', h'], hq =>
      rw [pairing_comm]; exact pairHatWordQ_sound a' h' [b] q hq
  | _ :: _ :: _ :: _, hq =>
    match w', hq with
    | [a', h'], hq =>
      rw [pairing_comm]; exact pairHatWordQ_sound a' h' _ q hq
private theorem nat_beq_self_h (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl
private theorem nat_beq_false_h {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
def ieqH (a b : ℤ) : Bool :=
  Int.casesOn a
    (fun m => Int.casesOn b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn b (fun _ => false) (fun n => Nat.beq m n))
private theorem ieqH_iff (a b : ℤ) : ieqH a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ieqH]
def isZeroZ (a : ℤ) : Bool :=
  Int.casesOn a (fun m => Nat.beq m 0) (fun _ => false)
private theorem isZeroZ_iff (a : ℤ) : isZeroZ a = true ↔ a = 0 := by
  cases a <;> simp [isZeroZ]
def toPolyQ (S : ℕ) (p : List ℤ) : List ℚ :=
  p.map fun (z : ℤ) => (z : ℚ) / (S : ℚ)
def toPWQ (S : ℕ) (pw : List (List ℤ)) : List (List ℚ) :=
  pw.map (toPolyQ S)
private theorem toPolyQ_nil (S : ℕ) : toPolyQ S [] = [] := rfl
private theorem toPolyQ_cons (S : ℕ) (c : ℤ) (cs : List ℤ) :
    toPolyQ S (c :: cs) = ((c : ℚ) / (S : ℚ)) :: toPolyQ S cs := rfl
private theorem toPolyQ_isEmpty (S : ℕ) (p : List ℤ) : (toPolyQ S p).isEmpty = p.isEmpty := by
  cases p <;> rfl
private theorem getD_toPWQ (S : ℕ) : ∀ (pw : List (List ℤ)) (c : ℕ),
    (toPWQ S pw).getD c [] = toPolyQ S (pw.getD c [])
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, c + 1 => getD_toPWQ S xs c
def pAddZ : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => Int.add x y :: pAddZ a b
private theorem toPolyQ_pAddZ (S : ℕ) : ∀ (a b : List ℤ),
    toPolyQ S (pAddZ a b) = pAdd (toPolyQ S a) (toPolyQ S b)
  | [], b => by simp [pAddZ, toPolyQ, pAdd]
  | _ :: _, [] => by simp [pAddZ, toPolyQ, pAdd]
  | x :: a, y :: b => by
    change toPolyQ S ((x + y) :: pAddZ a b) = pAdd (toPolyQ S (x :: a)) (toPolyQ S (y :: b))
    simp only [toPolyQ_cons, pAdd, toPolyQ_pAddZ S a b, Int.cast_add, add_div]
def pScaleZ (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => Int.mul s x :: pScaleZ s a
private theorem toPolyQ_pScaleZ (S1 S2 : ℕ) (s : ℤ) : ∀ (a : List ℤ),
    toPolyQ (S1 * S2) (pScaleZ s a) = pScale ((s : ℚ) / (S1 : ℚ)) (toPolyQ S2 a)
  | [] => rfl
  | x :: a => by
    change toPolyQ (S1 * S2) ((s * x) :: pScaleZ s a) = pScale ((s : ℚ) / (S1 : ℚ)) (toPolyQ S2 (x :: a))
    simp only [toPolyQ_cons, pScale, toPolyQ_pScaleZ S1 S2 s a,
      Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
def pMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => pAddZ (pScaleZ x b) (0 :: pMulZ a b)
private theorem toPolyQ_pMulZ (S1 S2 : ℕ) : ∀ (a b : List ℤ),
    toPolyQ (S1 * S2) (pMulZ a b) = pMul (toPolyQ S1 a) (toPolyQ S2 b)
  | [], _ => rfl
  | x :: a, b => by
    simp only [pMulZ, pMul, toPolyQ_pAddZ, toPolyQ_pScaleZ, toPolyQ_cons,
      Int.cast_zero, zero_div, toPolyQ_pMulZ S1 S2 a b]
def pPowXZ : ℕ → List ℤ → List ℤ
  | 0, p => p
  | e + 1, p => 0 :: pPowXZ e p
private theorem toPolyQ_pPowXZ (S : ℕ) : ∀ (e : ℕ) (p : List ℤ),
    toPolyQ S (pPowXZ e p) = pPowX e (toPolyQ S p)
  | 0, _ => rfl
  | e + 1, p => by simp only [pPowXZ, pPowX, toPolyQ_cons, Int.cast_zero, zero_div, toPolyQ_pPowXZ S e p]
def pEvalZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => Int.add c (Int.mul x (pEvalZ cs x))
private theorem pEvalZ_eq (S : ℕ) : ∀ (p : List ℤ) (x : ℤ),
    ((pEvalZ p x : ℤ) : ℚ) / (S : ℚ) = pEvalQ (toPolyQ S p) (x : ℚ)
  | [], _ => by simp [pEvalZ, pEvalQ, toPolyQ]
  | c :: cs, x => by
    change ((c + x * pEvalZ cs x : ℤ) : ℚ) / (S : ℚ) =
      (c : ℚ) / (S : ℚ) + (x : ℚ) * pEvalQ (toPolyQ S cs) (x : ℚ)
    rw [← pEvalZ_eq S cs x]
    push_cast
    rw [add_div, mul_div_assoc]
def pCompTenSubZ : List ℤ → List ℤ
  | [] => []
  | c :: cs => pAddZ [c] (pMulZ [10, -1] (pCompTenSubZ cs))
private theorem toPolyQ_one_tenSub : toPolyQ 1 [10, -1] = [10, -1] := by
  simp [toPolyQ]
private theorem toPolyQ_pCompTenSubZ (S : ℕ) : ∀ (p : List ℤ),
    toPolyQ S (pCompTenSubZ p) = pCompTenSub (toPolyQ S p)
  | [] => rfl
  | c :: cs => by
    change toPolyQ S (pAddZ [c] (pMulZ [10, -1] (pCompTenSubZ cs))) =
      pAdd [(c : ℚ) / (S : ℚ)] (pMul [10, -1] (pCompTenSub (toPolyQ S cs)))
    have hmul : toPolyQ S (pMulZ [10, -1] (pCompTenSubZ cs)) =
        pMul [10, -1] (pCompTenSub (toPolyQ S cs)) := by
      have h1 := toPolyQ_pMulZ 1 S [10, -1] (pCompTenSubZ cs)
      rw [Nat.one_mul, toPolyQ_one_tenSub, toPolyQ_pCompTenSubZ S cs] at h1
      exact h1
    rw [toPolyQ_pAddZ, hmul]; rfl
def zipAddPZ : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => pAddZ x y :: zipAddPZ a b
private theorem toPWQ_zipAddPZ (S : ℕ) : ∀ (a b : List (List ℤ)),
    toPWQ S (zipAddPZ a b) = zipAddP (toPWQ S a) (toPWQ S b)
  | [], b => by simp [zipAddPZ, zipAddP, toPWQ]
  | _ :: _, [] => by simp [zipAddPZ, zipAddP, toPWQ]
  | x :: a, y :: b => by
    change toPolyQ S (pAddZ x y) :: toPWQ S (zipAddPZ a b) =
      pAdd (toPolyQ S x) (toPolyQ S y) :: zipAddP (toPWQ S a) (toPWQ S b)
    rw [toPolyQ_pAddZ, toPWQ_zipAddPZ S a b]
def pExpandAddZ : List ℤ → List (List ℤ)
  | [] => []
  | c :: rest =>
    let bs := pExpandAddZ rest
    let shifted := bs.map (fun b => 0 :: b)
    let withC := match shifted with | [] => [[c]] | b0 :: bs' => pAddZ [c] b0 :: bs'
    zipAddPZ withC ([] :: bs)
private theorem toPWQ_pExpandAddZ (S : ℕ) : ∀ (p : List ℤ),
    toPWQ S (pExpandAddZ p) = pExpandAdd (toPolyQ S p)
  | [] => rfl
  | c :: rest => by
    simp only [pExpandAddZ, pExpandAdd, toPolyQ_cons, toPWQ_zipAddPZ]
    rw [← toPWQ_pExpandAddZ S rest]
    cases pExpandAddZ rest with
    | nil => rfl
    | cons b0 bs' =>
      have hsh : List.map (toPolyQ S) (List.map (fun b => 0 :: b) bs') =
          List.map (fun b => 0 :: b) (List.map (toPolyQ S) bs') := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun b _ => ?_
        simp [toPolyQ_cons]
      simp only [toPWQ, List.map_cons, toPolyQ_pAddZ, toPolyQ_cons, toPolyQ_nil, Int.cast_zero, zero_div, hsh]
def pwMulZ (a b : List (List ℤ)) : List (List ℤ) :=
  (List.range 10).map fun c => pMulZ (a.getD c []) (b.getD c [])
private theorem toPWQ_pwMulZ (S1 S2 : ℕ) (a b : List (List ℤ)) :
    toPWQ (S1 * S2) (pwMulZ a b) = pwMul (toPWQ S1 a) (toPWQ S2 b) := by
  unfold pwMulZ pwMul
  rw [show toPWQ (S1 * S2) ((List.range 10).map fun c => pMulZ (a.getD c []) (b.getD c [])) =
    (List.range 10).map (fun c => toPolyQ (S1 * S2) (pMulZ (a.getD c []) (b.getD c []))) by
      unfold toPWQ; rw [List.map_map]; rfl]
  refine List.map_congr_left fun c _ => ?_
  rw [toPolyQ_pMulZ, ← getD_toPWQ S1 a c, ← getD_toPWQ S2 b c]
def sumPolyListZ : List (List ℤ) → List ℤ
  | [] => []
  | p :: ps => pAddZ p (sumPolyListZ ps)
private theorem toPolyQ_sumPolyListZ (S : ℕ) : ∀ (ps : List (List ℤ)),
    toPolyQ S (sumPolyListZ ps) = sumPolyList (toPWQ S ps)
  | [] => rfl
  | p :: ps => by
    change toPolyQ S (pAddZ p (sumPolyListZ ps)) = pAdd (toPolyQ S p) (sumPolyList (toPWQ S ps))
    rw [toPolyQ_pAddZ, toPolyQ_sumPolyListZ S ps]
def sumListZ : List ℤ → ℤ
  | [] => 0
  | x :: xs => Int.add x (sumListZ xs)
private theorem sumListZ_eq (S : ℕ) : ∀ (xs : List ℤ),
    ((sumListZ xs : ℤ) : ℚ) / (S : ℚ) = sumQ (xs.map fun (z : ℤ) => (z : ℚ) / (S : ℚ))
  | [] => by simp [sumListZ, sumQ]
  | x :: xs => by
    change ((x + sumListZ xs : ℤ) : ℚ) / (S : ℚ) =
      (x : ℚ) / (S : ℚ) + sumQ (xs.map fun (z : ℤ) => (z : ℚ) / (S : ℚ))
    rw [Int.cast_add, add_div, sumListZ_eq S xs]
def pAntiderivGoZ (M k : ℕ) : List ℤ → List ℤ × Bool
  | [] => ([], true)
  | c :: cs =>
    let k1 := Nat.add k 1
    let r := pAntiderivGoZ M k1 cs
    (Int.mul (Int.ofNat (Nat.div M k1)) c :: r.1, and (Nat.beq (Nat.mod M k1) 0) r.2)
def pAntiderivZ (M : ℕ) (p : List ℤ) : List ℤ × Bool :=
  let r := pAntiderivGoZ M 0 p
  (0 :: r.1, r.2)
private theorem toPolyQ_pAntiderivGoZ {M : ℕ} (hM : 0 < M) (S : ℕ) :
    ∀ (k : ℕ) (p : List ℤ), (pAntiderivGoZ M k p).2 = true →
      toPolyQ (M * S) (pAntiderivGoZ M k p).1 = pAntiderivGo k (toPolyQ S p)
  | _, [], _ => rfl
  | k, c :: cs, hok => by
    change (Nat.beq (M % (k + 1)) 0 && (pAntiderivGoZ M (k + 1) cs).2) = true at hok
    rw [Bool.and_eq_true] at hok
    have hmod : M % (k + 1) = 0 := Nat.eq_of_beq_eq_true hok.1
    have hrest := hok.2
    rw [pAntiderivGoZ, toPolyQ_cons, toPolyQ_cons, pAntiderivGo, toPolyQ_pAntiderivGoZ hM S (k + 1) cs hrest]
    congr 1
    have hdvd : (k + 1) ∣ M := Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hmul : (M / (k + 1)) * (k + 1) = M := Nat.div_mul_cancel hdvd
    have hq_pos : 0 < M / (k + 1) := by
      rcases Nat.eq_zero_or_pos (M / (k + 1)) with h0 | hp
      · rw [h0, Nat.zero_mul] at hmul; omega
      · exact hp
    have hq0 : ((M / (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq_pos)
    have hMS : ((M * S : ℕ) : ℚ) = ((M / (k + 1) : ℕ) : ℚ) * ((S : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
      have hmR : ((M / (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hmul
      rw [Nat.cast_mul, ← hmR]; ring
    change (((((M / (k + 1) : ℕ) : ℤ) * c : ℤ) : ℚ) / ((M * S : ℕ) : ℚ)) = ((c : ℚ) / (S : ℚ)) / ((k + 1 : ℕ) : ℚ)
    rw [hMS, Int.cast_mul, Int.cast_natCast, mul_div_mul_left _ _ hq0, div_div]
private theorem toPolyQ_pAntiderivZ {M : ℕ} (hM : 0 < M) (S : ℕ) (p : List ℤ)
    (hok : (pAntiderivZ M p).2 = true) :
    toPolyQ (M * S) (pAntiderivZ M p).1 = pAntideriv (toPolyQ S p) := by
  simp only [pAntiderivZ, pAntideriv, toPolyQ_cons, Int.cast_zero, zero_div]
  congr 1
  exact toPolyQ_pAntiderivGoZ hM S 0 p hok
def SLD_Z : ℕ := 14400000
def M_ANTI1 : ℕ := 720720
def M_ANTI2 : ℕ := 144403552893600
private theorem SLD_Z_pos : 0 < SLD_Z := by decide
private theorem M_ANTI1_pos : 0 < M_ANTI1 := by decide
private theorem M_ANTI2_pos : 0 < M_ANTI2 := by decide
def factM (n : ℕ) : ℕ :=
  cond (Nat.ble n 4)
    (cond (Nat.ble n 1) 1 (cond (Nat.beq n 2) 2 (cond (Nat.beq n 3) 6 24)))
    (cond (Nat.ble n 8)
      (cond (Nat.ble n 6) (cond (Nat.beq n 5) 120 720) (cond (Nat.beq n 7) 5040 40320))
      n.factorial)
private theorem factM_lt9 : ∀ n < 9, factM n = n.factorial := by decide +kernel
private theorem factM_eq (n : ℕ) : factM n = n.factorial := by
  by_cases h : n < 9
  · exact factM_lt9 n h
  · unfold factM
    have h4 : Nat.ble n 4 = false := by
      cases hb : Nat.ble n 4
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    have h8 : Nat.ble n 8 = false := by
      cases hb : Nat.ble n 8
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [h4, h8]; rfl
def chooseM : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, _ + 1 => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, _ + 2 => 0
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1 | 2, _ + 3 => 0
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1 | 3, _ + 4 => 0
  | n + 4, k => (n + 4).choose k
private theorem chooseM_eq : ∀ n k, chooseM n k = n.choose k
  | 0, 0 => rfl | 0, _ + 1 => rfl
  | 1, 0 => rfl | 1, 1 => rfl | 1, _ + 2 => rfl
  | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl | 2, _ + 3 => rfl
  | 3, 0 => rfl | 3, 1 => rfl | 3, 2 => rfl | 3, 3 => rfl | 3, _ + 4 => rfl
  | _ + 4, _ => rfl
def ldPolyGoZ (d den : ℕ) : List ℤ → List ℤ × Bool
  | [] => ([], true)
  | a :: as =>
    let dv := Nat.mul (Nat.pow 10 d) den
    let r := ldPolyGoZ (Nat.add d 1) den as
    (Int.mul (Int.ofNat (Nat.div SLD_Z dv)) a :: r.1,
     and (and (not (Nat.beq dv 0)) (Nat.beq (Nat.mod SLD_Z dv) 0)) r.2)
def ldPolyZ (L : LD) : List ℤ × Bool := ldPolyGoZ 0 L.2.2 L.2.1
private theorem toPolyQ_ldPolyGoZ (den : ℕ) : ∀ (d : ℕ) (cs : List ℤ),
    (ldPolyGoZ d den cs).2 = true → toPolyQ SLD_Z (ldPolyGoZ d den cs).1 = ldPolyGo d den cs
  | _, [], _ => rfl
  | d, a :: as, hok => by
    change (((!(Nat.beq (10 ^ d * den) 0)) && Nat.beq (SLD_Z % (10 ^ d * den)) 0) &&
      (ldPolyGoZ (d + 1) den as).2) = true at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hmod : SLD_Z % (10 ^ d * den) = 0 := Nat.eq_of_beq_eq_true hok.1.2
    have hrest := hok.2
    rw [ldPolyGoZ, toPolyQ_cons, ldPolyGo, toPolyQ_ldPolyGoZ den (d + 1) as hrest]
    congr 1
    have hdvd : (10 ^ d * den) ∣ SLD_Z := Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hmul : (SLD_Z / (10 ^ d * den)) * (10 ^ d * den) = SLD_Z := Nat.div_mul_cancel hdvd
    have hq_pos : 0 < SLD_Z / (10 ^ d * den) := by
      have hS := SLD_Z_pos
      rcases Nat.eq_zero_or_pos (SLD_Z / (10 ^ d * den)) with h0 | hp
      · rw [h0, Nat.zero_mul] at hmul; omega
      · exact hp
    have hq0 : ((SLD_Z / (10 ^ d * den) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq_pos)
    have hS_eq : (SLD_Z : ℚ) = ((SLD_Z / (10 ^ d * den) : ℕ) : ℚ) * (10 ^ d * (den : ℚ)) := by
      have hmR : ((SLD_Z / (10 ^ d * den) : ℕ) : ℚ) * ((10 ^ d * den : ℕ) : ℚ) = (SLD_Z : ℚ) := by
        exact_mod_cast hmul
      rw [← hmR]; push_cast; rfl
    show (((((SLD_Z / (10 ^ d * den) : ℕ) : ℤ) * a : ℤ) : ℚ) / (SLD_Z : ℚ)) = (a : ℚ) / (10 ^ d * (den : ℚ))
    rw [hS_eq, Int.cast_mul, Int.cast_natCast, mul_div_mul_left _ _ hq0]
private theorem toPolyQ_ldPolyZ (L : LD) (hok : (ldPolyZ L).2 = true) :
    toPolyQ SLD_Z (ldPolyZ L).1 = ldPoly L :=
  toPolyQ_ldPolyGoZ L.2.2 0 L.2.1 hok
def ldPWZ (L : LD) : List (List ℤ) × ℕ × Bool :=
  let r := ldPolyZ L
  (List.replicate 10 r.1, SLD_Z, r.2)
private theorem toPWQ_ldPWZ (L : LD) (hok : (ldPWZ L).2.2 = true) :
    (ldPWZ L).2.1 ≠ 0 ∧ toPWQ (ldPWZ L).2.1 (ldPWZ L).1 = ldPW L := by
  refine ⟨Nat.pos_iff_ne_zero.mp SLD_Z_pos, ?_⟩
  simp only [ldPWZ, ldPW, toPWQ, List.map_replicate, toPolyQ_ldPolyZ L hok]
def hatPWZ (m : ℕ) : List (List ℤ) :=
  (List.range 10).map fun c =>
    cond (Nat.beq m 0) (cond (Nat.beq c 0) [1, -1] [])
      (cond (Nat.beq (Nat.add c 1) m) [Int.sub 1 (Int.ofNat m), 1]
        (cond (Nat.beq c m) [Int.add 1 (Int.ofNat m), -1] []))
private theorem toPWQ_hatPWZ (m : ℕ) : toPWQ 1 (hatPWZ m) = hatPW m := by
  unfold toPWQ hatPWZ hatPW
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, Nat.add_eq]
  by_cases hm : m = 0
  · subst hm
    by_cases hc : c = 0
    · subst hc; simp [toPolyQ]
    · simp [hc, nat_beq_false_h hc, toPolyQ]
  · rw [nat_beq_false_h hm, Bool.cond_false]
    simp only [hm, ↓reduceIte]
    by_cases hc1 : c + 1 = m
    · rw [Nat.beq_eq.mpr hc1, Bool.cond_true]
      simp only [hc1, ↓reduceIte]
      change toPolyQ 1 [(1 - (m : ℤ) : ℤ), 1] = [1 - (m : ℚ), 1]
      simp [toPolyQ]
    · rw [nat_beq_false_h hc1, Bool.cond_false]
      simp only [hc1, ↓reduceIte]
      by_cases hcm : c = m
      · rw [Nat.beq_eq.mpr hcm, Bool.cond_true]
        simp only [hcm, ↓reduceIte]
        change toPolyQ 1 [(1 + (m : ℤ) : ℤ), -1] = [1 + (m : ℚ), -1]
        simp [toPolyQ]
      · rw [nat_beq_false_h hcm, Bool.cond_false]
        simp only [hcm, ↓reduceIte]
        rfl
def ArgH.pwZ : ArgH → List (List ℤ) × ℕ × Bool
  | .ld L => ldPWZ L
  | .hat m => (hatPWZ m, 1, true)
private theorem toPWQ_argH (a : ArgH) (hok : a.pwZ.2.2 = true) :
    a.pwZ.2.1 ≠ 0 ∧ toPWQ a.pwZ.2.1 a.pwZ.1 = a.pw := by
  cases a with
  | ld L => exact toPWQ_ldPWZ L hok
  | hat m => exact ⟨Nat.one_ne_zero, toPWQ_hatPWZ m⟩
def pwInnerFullCellZ (e k : ℕ) (rs : List (List ℤ)) (qk : List ℤ) : List ℤ × Bool :=
  if qk.isEmpty then ([], true)
  else
    let fs := rs.map fun Rr => pAntiderivZ M_ANTI1 (pPowXZ e (pMulZ Rr qk))
    (fs.map fun r => Int.sub (pEvalZ r.1 (Int.ofNat (Nat.add k 1))) (pEvalZ r.1 (Int.ofNat k)),
     fs.all fun r => r.2)
private theorem toPolyQ_pwInnerFullCellZ (e k : ℕ) (rs : List (List ℤ)) (SP : ℕ)
    (qk : List ℤ) (Sg : ℕ) (hok : (pwInnerFullCellZ e k rs qk).2 = true) :
    toPolyQ (M_ANTI1 * (SP * Sg)) (pwInnerFullCellZ e k rs qk).1 =
      pwInnerFullCell e k (toPWQ SP rs) (toPolyQ Sg qk) := by
  unfold pwInnerFullCellZ at hok ⊢
  unfold pwInnerFullCell
  rw [toPolyQ_isEmpty]
  cases hq : qk.isEmpty with
  | true => simp [toPolyQ]
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte, List.all_map, List.all_eq_true] at hok ⊢
    unfold toPolyQ toPWQ
    simp only [List.map_map]
    refine List.map_congr_left fun Rr hRr => ?_
    simp only [Function.comp_apply, Nat.add_eq]
    have hr := hok Rr hRr
    have hF := toPolyQ_pAntiderivZ M_ANTI1_pos (SP * Sg) (pPowXZ e (pMulZ Rr qk)) hr
    rw [toPolyQ_pPowXZ, toPolyQ_pMulZ] at hF
    show ((pEvalZ _ ((k + 1 : ℕ) : ℤ) - pEvalZ _ (k : ℤ) : ℤ) : ℚ) / ((M_ANTI1 * (SP * Sg) : ℕ) : ℚ) = _
    rw [Int.cast_sub, sub_div, pEvalZ_eq, pEvalZ_eq, hF]
    push_cast; rfl
def pwInnerPartCellGoZ (e k : ℕ) (qk : List ℤ) : List (List ℤ) → List ℤ × Bool
  | [] => ([], true)
  | Rr :: rs =>
    let F := pAntiderivZ M_ANTI1 (pPowXZ e (pMulZ Rr qk))
    let pU := pAddZ (pCompTenSubZ F.1) [Int.neg (pEvalZ F.1 (Int.ofNat k))]
    let rest := pwInnerPartCellGoZ e k qk rs
    (pAddZ pU (0 :: rest.1), and F.2 rest.2)
def pwInnerPartCellZ (e k : ℕ) (rs : List (List ℤ)) (qk : List ℤ) : List ℤ × Bool :=
  if qk.isEmpty then ([], true) else pwInnerPartCellGoZ e k qk rs
private theorem toPolyQ_pwInnerPartCellGoZ (e k : ℕ) (SP : ℕ) (qk : List ℤ) (Sg : ℕ) :
    ∀ (rs : List (List ℤ)), (pwInnerPartCellGoZ e k qk rs).2 = true →
      toPolyQ (M_ANTI1 * (SP * Sg)) (pwInnerPartCellGoZ e k qk rs).1 =
        pwInnerPartCellGo e k (toPolyQ Sg qk) (toPWQ SP rs)
  | [], _ => rfl
  | Rr :: rs, hok => by
    simp only [pwInnerPartCellGoZ, Bool.and_eq_true] at hok ⊢
    obtain ⟨hFok, hrok⟩ := hok
    have hF := toPolyQ_pAntiderivZ M_ANTI1_pos (SP * Sg) (pPowXZ e (pMulZ Rr qk)) hFok
    rw [toPolyQ_pPowXZ, toPolyQ_pMulZ] at hF
    change toPolyQ (M_ANTI1 * (SP * Sg))
        (pAddZ (pAddZ (pCompTenSubZ _) [-pEvalZ _ (k : ℤ)]) (0 :: (pwInnerPartCellGoZ e k qk rs).1)) =
      pwInnerPartCellGo e k (toPolyQ Sg qk) (toPolyQ SP Rr :: toPWQ SP rs)
    simp only [pwInnerPartCellGo, toPolyQ_pAddZ, toPolyQ_pCompTenSubZ,
      toPolyQ_cons, toPolyQ_nil, Int.cast_neg, neg_div, pEvalZ_eq, Int.cast_zero, zero_div,
      toPolyQ_pwInnerPartCellGoZ e k SP qk Sg rs hrok, hF, Int.cast_natCast]
private theorem toPolyQ_pwInnerPartCellZ (e k : ℕ) (rs : List (List ℤ)) (SP : ℕ)
    (qk : List ℤ) (Sg : ℕ) (hok : (pwInnerPartCellZ e k rs qk).2 = true) :
    toPolyQ (M_ANTI1 * (SP * Sg)) (pwInnerPartCellZ e k rs qk).1 =
      pwInnerPartCell e k (toPWQ SP rs) (toPolyQ Sg qk) := by
  unfold pwInnerPartCellZ at hok ⊢
  unfold pwInnerPartCell
  rw [toPolyQ_isEmpty]
  cases hq : qk.isEmpty with
  | true => rfl
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact toPolyQ_pwInnerPartCellGoZ e k SP qk Sg rs hok
private theorem toPolyQ_scale_den (D S : ℕ) (p : List ℤ) :
    toPolyQ (D * S) p = pScale (1 / (D : ℚ)) (toPolyQ S p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [toPolyQ_cons, pScale, ih, Nat.cast_mul, one_div_mul_eq_div, div_div, mul_comm (D : ℚ)]
def pwInnerZ (E : ℕ) (P : List ℤ) (SP : ℕ) (g2 : List (List ℤ)) (Sg : ℕ) : List (List ℤ) × ℕ × Bool :=
  match E with
  | 0 =>
    let v0 := pEvalZ (g2.getD 0 []) 0
    (List.replicate 10 (pScaleZ v0 P), Nat.mul Sg SP, true)
  | e + 1 =>
    let Dsc := Nat.mul (Nat.pow 20 (Nat.add e 1)) (factM e)
    let rs := pExpandAddZ P
    let allFulls := (List.range 9).map fun k => pwInnerFullCellZ e k rs (g2.getD k [])
    let cells := (List.range 10).map fun c =>
      let fulls := allFulls.take (Nat.sub 9 c)
      let part := pwInnerPartCellZ e (Nat.sub 9 c) rs (g2.getD (Nat.sub 9 c) [])
      (pAddZ (sumPolyListZ (fulls.map Prod.fst)) part.1,
       and (fulls.all Prod.snd) part.2)
    (cells.map Prod.fst, Nat.mul Dsc (Nat.mul M_ANTI1 (Nat.mul SP Sg)), cells.all Prod.snd)
private theorem map_range_take {α : Type} (n m : ℕ) (h : m ≤ n) (f : ℕ → α) :
    ((List.range n).map f).take m = (List.range m).map f := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]
private theorem toPWQ_pwInnerZ (E : ℕ) (P : List ℤ) (SP : ℕ) (hSP : SP ≠ 0)
    (g2 : List (List ℤ)) (Sg : ℕ) (hSg : Sg ≠ 0)
    (hok : (pwInnerZ E P SP g2 Sg).2.2 = true) :
    (pwInnerZ E P SP g2 Sg).2.1 ≠ 0 ∧
      toPWQ (pwInnerZ E P SP g2 Sg).2.1 (pwInnerZ E P SP g2 Sg).1 =
        pwInner E (toPolyQ SP P) (toPWQ Sg g2) := by
  cases E with
  | zero =>
    refine ⟨Nat.mul_ne_zero hSg hSP, ?_⟩
    show List.map (toPolyQ (Sg * SP)) (List.replicate 10 (pScaleZ (pEvalZ (g2.getD 0 []) 0) P)) =
      List.replicate 10 (pScale (pEvalQ ((toPWQ Sg g2).getD 0 []) 0) (toPolyQ SP P))
    have hev := pEvalZ_eq Sg (g2.getD 0 []) 0
    simp only [Int.cast_zero] at hev
    rw [List.map_replicate, toPolyQ_pScaleZ, getD_toPWQ, ← hev]
  | succ e =>
    have hDsc : 20 ^ (e + 1) * factM e ≠ 0 := by
      rw [factM_eq]
      exact Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero e)
    have hden : (20 ^ (e + 1) * factM e) * (M_ANTI1 * (SP * Sg)) ≠ 0 :=
      Nat.mul_ne_zero hDsc (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp M_ANTI1_pos) (Nat.mul_ne_zero hSP hSg))
    refine ⟨by simpa only [pwInnerZ, Nat.mul_eq, Nat.pow_eq, Nat.add_eq] using hden, ?_⟩
    have hcells : ∀ c ∈ List.range 10,
        ((List.range (9 - c)).all fun k => (pwInnerFullCellZ e k (pExpandAddZ P) (g2.getD k [])).2) = true ∧
        (pwInnerPartCellZ e (9 - c) (pExpandAddZ P) (g2.getD (9 - c) [])).2 = true := by
      intro c hc
      have hle : 9 - c ≤ 9 := Nat.sub_le 9 c
      have hall := List.all_eq_true.mp hok
      simp only [Nat.sub_eq, List.mem_map] at hall
      have hc' := hall _ ⟨c, hc, rfl⟩
      dsimp only at hc'
      rw [map_range_take 9 (9 - c) hle, List.all_map] at hc'
      change (_ && _) = true at hc'
      rwa [Bool.and_eq_true] at hc'
    unfold pwInnerZ pwInner
    dsimp only
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq]
    rw [show toPWQ ((20 ^ (e + 1) * factM e) * (M_ANTI1 * (SP * Sg))) _ =
        ((List.range 10).map fun c =>
          toPolyQ ((20 ^ (e + 1) * factM e) * (M_ANTI1 * (SP * Sg)))
            (pAddZ (sumPolyListZ ((((List.range 9).map fun k => pwInnerFullCellZ e k (pExpandAddZ P) (g2.getD k [])).take (9 - c)).map Prod.fst))
              (pwInnerPartCellZ e (9 - c) (pExpandAddZ P) (g2.getD (9 - c) [])).1)) by
      unfold toPWQ; simp only [List.map_map]; rfl]
    refine List.map_congr_left fun c hc => ?_
    have hle : 9 - c ≤ 9 := Nat.sub_le 9 c
    rw [map_range_take 9 (9 - c) hle]
    obtain ⟨hfulls, hpart⟩ := hcells c hc
    have hfulls' := List.all_eq_true.mp hfulls
    have hcastD : (20 : ℚ) ^ (e + 1) * (e.factorial : ℚ) = ((20 ^ (e + 1) * e.factorial : ℕ) : ℚ) := by
      push_cast; rfl
    rw [factM_eq, hcastD, toPolyQ_scale_den]
    congr 1
    rw [toPolyQ_pAddZ, toPolyQ_sumPolyListZ,
      toPolyQ_pwInnerPartCellZ e (9 - c) _ SP _ Sg hpart, toPWQ_pExpandAddZ, getD_toPWQ]
    congr 2
    change List.map (toPolyQ (M_ANTI1 * (SP * Sg)))
        (List.map Prod.fst (List.map (fun k => pwInnerFullCellZ e k (pExpandAddZ P) (g2.getD k [])) (List.range (9 - c)))) =
      List.map (fun k => pwInnerFullCell e k (pExpandAdd (toPolyQ SP P)) ((toPWQ Sg g2).getD k [])) (List.range (9 - c))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply]
    rw [toPolyQ_pwInnerFullCellZ e k _ SP _ Sg (hfulls' k hk), toPWQ_pExpandAddZ, getD_toPWQ]
def pwIntCellZ (e c : ℕ) (q : List ℤ) : ℤ × Bool :=
  if q.isEmpty then (0, true)
  else
    let F := pAntiderivZ M_ANTI2 (pPowXZ e q)
    (Int.sub (pEvalZ F.1 (Int.ofNat (Nat.add c 1))) (pEvalZ F.1 (Int.ofNat c)), F.2)
private theorem pwIntCellZ_eq (e c : ℕ) (q : List ℤ) (S : ℕ) (hok : (pwIntCellZ e c q).2 = true) :
    (((pwIntCellZ e c q).1 : ℤ) : ℚ) / ((M_ANTI2 * S : ℕ) : ℚ) = pwIntCell e c (toPolyQ S q) := by
  unfold pwIntCellZ at hok ⊢
  unfold pwIntCell
  rw [toPolyQ_isEmpty]
  cases hq : q.isEmpty with
  | true => simp
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte, Nat.add_eq] at hok ⊢
    have hF := toPolyQ_pAntiderivZ M_ANTI2_pos S (pPowXZ e q) hok
    rw [toPolyQ_pPowXZ] at hF
    show ((pEvalZ _ ((c + 1 : ℕ) : ℤ) - pEvalZ _ (c : ℤ) : ℤ) : ℚ) / ((M_ANTI2 * S : ℕ) : ℚ) = _
    rw [Int.cast_sub, sub_div, pEvalZ_eq, pEvalZ_eq, hF]
    push_cast; rfl
def FracOK (f : ℤ × ℕ × Bool) (r : ℚ) : Prop :=
  f.2.2 = true → f.2.1 ≠ 0 ∧ (f.1 : ℚ) / (f.2.1 : ℚ) = r
def fZero : ℤ × ℕ × Bool := (0, 1, true)
private theorem fZero_ok : FracOK fZero 0 := by intro _; exact ⟨Nat.one_ne_zero, by simp [fZero]⟩
def fNeg (a : ℤ × ℕ × Bool) : ℤ × ℕ × Bool := (Int.neg a.1, a.2.1, a.2.2)
private theorem fNeg_ok {a : ℤ × ℕ × Bool} {ra : ℚ} (ha : FracOK a ra) : FracOK (fNeg a) (-ra) := by
  intro h; obtain ⟨hd, heq⟩ := ha h
  exact ⟨hd, by show ((-a.1 : ℤ) : ℚ) / (a.2.1 : ℚ) = -ra; rw [Int.cast_neg, neg_div, heq]⟩
def fAdd (a b : ℤ × ℕ × Bool) : ℤ × ℕ × Bool :=
  let ok := and a.2.2 b.2.2
  if isZeroZ a.1 then (b.1, b.2.1, ok)
  else if isZeroZ b.1 then (a.1, a.2.1, ok)
  else if Nat.beq a.2.1 b.2.1 then (Int.add a.1 b.1, a.2.1, ok)
  else (Int.add (Int.mul a.1 (Int.ofNat b.2.1)) (Int.mul b.1 (Int.ofNat a.2.1)), Nat.mul a.2.1 b.2.1, ok)
private theorem fAdd_ok {a b : ℤ × ℕ × Bool} {ra rb : ℚ}
    (ha : FracOK a ra) (hb : FracOK b rb) : FracOK (fAdd a b) (ra + rb) := by
  intro h
  unfold fAdd at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with ha0 hb0 heqD
  · change (a.2.2 && b.2.2) = true at h; rw [Bool.and_eq_true] at h
    obtain ⟨_, ea⟩ := ha h.1
    obtain ⟨db, eb⟩ := hb h.2
    rw [(isZeroZ_iff _).mp ha0, Int.cast_zero, zero_div] at ea
    exact ⟨db, by rw [← ea, zero_add, eb]⟩
  · change (a.2.2 && b.2.2) = true at h; rw [Bool.and_eq_true] at h
    obtain ⟨da, ea⟩ := ha h.1
    obtain ⟨_, eb⟩ := hb h.2
    rw [(isZeroZ_iff _).mp hb0, Int.cast_zero, zero_div] at eb
    exact ⟨da, by rw [← eb, add_zero, ea]⟩
  · change (a.2.2 && b.2.2) = true at h; rw [Bool.and_eq_true] at h
    obtain ⟨da, ea⟩ := ha h.1
    obtain ⟨_, eb⟩ := hb h.2
    have hd : a.2.1 = b.2.1 := Nat.beq_eq.mp heqD
    rw [← hd] at eb
    exact ⟨da, by show ((a.1 + b.1 : ℤ) : ℚ) / (a.2.1 : ℚ) = ra + rb; rw [Int.cast_add, add_div, ea, eb]⟩
  · change (a.2.2 && b.2.2) = true at h; rw [Bool.and_eq_true] at h
    obtain ⟨da, ea⟩ := ha h.1
    obtain ⟨db, eb⟩ := hb h.2
    have daQ : (a.2.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr da
    have dbQ : (b.2.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr db
    refine ⟨Nat.mul_ne_zero da db, ?_⟩
    show ((a.1 * (b.2.1 : ℤ) + b.1 * (a.2.1 : ℤ) : ℤ) : ℚ) / ((a.2.1 * b.2.1 : ℕ) : ℚ) = ra + rb
    rw [← ea, ← eb, div_add_div _ _ daQ dbQ]
    push_cast; ring
def fMul (a b : ℤ × ℕ × Bool) : ℤ × ℕ × Bool :=
  (Int.mul a.1 b.1, Nat.mul a.2.1 b.2.1, and a.2.2 b.2.2)
private theorem fMul_ok {a b : ℤ × ℕ × Bool} {ra rb : ℚ}
    (ha : FracOK a ra) (hb : FracOK b rb) : FracOK (fMul a b) (ra * rb) := by
  intro h
  change (a.2.2 && b.2.2) = true at h; rw [Bool.and_eq_true] at h
  obtain ⟨da, ea⟩ := ha h.1
  obtain ⟨db, eb⟩ := hb h.2
  refine ⟨Nat.mul_ne_zero da db, ?_⟩
  show ((a.1 * b.1 : ℤ) : ℚ) / ((a.2.1 * b.2.1 : ℕ) : ℚ) = ra * rb
  rw [← ea, ← eb, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
def fScaleNat (k d : ℕ) (a : ℤ × ℕ × Bool) : ℤ × ℕ × Bool :=
  (Int.mul (Int.ofNat k) a.1, Nat.mul d a.2.1, and (not (Nat.beq d 0)) a.2.2)
private theorem fScaleNat_ok (k d : ℕ) {a : ℤ × ℕ × Bool} {ra : ℚ}
    (ha : FracOK a ra) : FracOK (fScaleNat k d a) (((k : ℚ) / (d : ℚ)) * ra) := by
  intro h
  unfold fScaleNat at h ⊢
  simp only [Nat.mul_eq, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨hdb, haok⟩ := h
  have hd : d ≠ 0 := Nat.ne_of_beq_eq_false hdb
  obtain ⟨da, ea⟩ := ha haok
  refine ⟨Nat.mul_ne_zero hd da, ?_⟩
  show (((k : ℤ) * a.1 : ℤ) : ℚ) / ((d * a.2.1 : ℕ) : ℚ) = ((k : ℚ) / (d : ℚ)) * ra
  rw [← ea]; push_cast; rw [div_mul_div_comm]
def pwIntZ (E : ℕ) (pw : List (List ℤ)) (Spw : ℕ) (ok_pw : Bool) : ℤ × ℕ × Bool :=
  match E with
  | 0 => (pEvalZ (pw.getD 0 []) 0, Spw, and (not (Nat.beq Spw 0)) ok_pw)
  | e + 1 =>
    let Dsc := Nat.mul (Nat.pow 20 (Nat.add e 1)) (factM e)
    let cs := (List.range 10).map fun c => pwIntCellZ e c (pw.getD c [])
    (sumListZ (cs.map Prod.fst), Nat.mul Dsc (Nat.mul M_ANTI2 Spw),
     and (and (not (Nat.beq Spw 0)) ok_pw) (cs.all Prod.snd))
private theorem pwIntZ_ok (E : ℕ) (pw : List (List ℤ)) (Spw : ℕ) (ok_pw : Bool)
    {pwq : List (List ℚ)} (hpw : ok_pw = true → Spw ≠ 0 ∧ toPWQ Spw pw = pwq) :
    FracOK (pwIntZ E pw Spw ok_pw) (pwInt E pwq) := by
  cases E with
  | zero =>
    intro h
    simp only [pwIntZ, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    obtain ⟨hS, heq⟩ := hpw h.2
    refine ⟨hS, ?_⟩
    rw [← heq, pwInt, getD_toPWQ]
    simpa only [Int.cast_zero] using pEvalZ_eq Spw (pw.getD 0 []) 0
  | succ e =>
    intro h
    simp only [pwIntZ, Nat.mul_eq, Nat.pow_eq, Nat.add_eq,
      Bool.and_eq_true, Bool.not_eq_true', List.all_map, List.all_eq_true] at h ⊢
    obtain ⟨⟨_, hok_pw⟩, hcs⟩ := h
    obtain ⟨hS, heq⟩ := hpw hok_pw
    have hDsc : 20 ^ (e + 1) * factM e ≠ 0 := by
      rw [factM_eq]; exact Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero e)
    have hden : (20 ^ (e + 1) * factM e) * (M_ANTI2 * Spw) ≠ 0 :=
      Nat.mul_ne_zero hDsc (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp M_ANTI2_pos) hS)
    refine ⟨hden, ?_⟩
    rw [← heq, pwInt, factM_eq]
    have hsum : ((sumListZ (((List.range 10).map fun c => pwIntCellZ e c (pw.getD c [])).map Prod.fst) : ℤ) : ℚ) /
        ((M_ANTI2 * Spw : ℕ) : ℚ) =
        sumQ ((List.range 10).map fun c => pwIntCell e c ((toPWQ Spw pw).getD c [])) := by
      rw [sumListZ_eq (M_ANTI2 * Spw)]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left fun c hc => ?_
      simp only [Function.comp_apply, getD_toPWQ]
      exact pwIntCellZ_eq e c (pw.getD c []) Spw (hcs c hc)
    rw [← hsum]
    push_cast
    rw [one_div_mul_eq_div, div_div, mul_comm (((M_ANTI2 : ℚ) * (Spw : ℚ)))]
def dopHatZ (L1 : LD) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    (L3 : LD) (a4 : ArgH) (m0 m1 m2 m3 : ℕ) : ℤ × ℕ × Bool :=
  let p1 := ldPolyZ L1
  let p3 := ldPolyZ L3
  if m3 = 0 then
    let w4 := a4.pwZ
    let i1 := pwInnerZ (ceC m0) p1.1 SLD_Z w4.1 w4.2.1
    let i2 := pwInnerZ (ceC m1) p3.1 SLD_Z g2 Sg2
    pwIntZ (ceC m2) (pwMulZ i1.1 i2.1) (Nat.mul i1.2.1 i2.2.1)
      (and (and (and (and (and p1.2 p3.2) w4.2.2) ok_g2) i1.2.2) i2.2.2)
  else
    match a4 with
    | .ld L4 =>
      let p4 := ldPolyZ L4
      let w3 := ldPWZ L3
      let i1 := pwInnerZ (ceC m2) p1.1 SLD_Z w3.1 w3.2.1
      let i2 := pwInnerZ (ceC m3) p4.1 SLD_Z g2 Sg2
      pwIntZ (ceC m0) (pwMulZ i1.1 i2.1) (Nat.mul i1.2.1 i2.2.1)
        (and (and (and (and (and p1.2 p4.2) w3.2.2) ok_g2) i1.2.2) i2.2.2)
    | .hat m4 =>
      let w1 := ldPWZ L1
      let w3 := ldPWZ L3
      let t1 := pwIntZ (ceC m2) (pwMulZ w1.1 w3.1) (Nat.mul w1.2.1 w3.2.1) (and w1.2.2 w3.2.2)
      let t2 := pwIntZ (ceC m3) (pwMulZ (hatPWZ m4) g2) (Nat.mul 1 Sg2) ok_g2
      fMul t1 t2
private theorem dopHatZ_ok (L1 : LD) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    {g2q : List (List ℚ)} (hg2 : ok_g2 = true → Sg2 ≠ 0 ∧ toPWQ Sg2 g2 = g2q)
    (L3 : LD) (a4 : ArgH) (m0 m1 m2 m3 : ℕ) :
    FracOK (dopHatZ L1 g2 Sg2 ok_g2 L3 a4 m0 m1 m2 m3) (dopHatQ L1 g2q L3 a4 m0 m1 m2 m3) := by
  unfold dopHatZ dopHatQ
  have hSLD0 : SLD_Z ≠ 0 := Nat.pos_iff_ne_zero.mp SLD_Z_pos
  split_ifs with hm3
  · refine pwIntZ_ok _ _ _ _ fun h => ?_
    simp only [Bool.and_eq_true, Nat.mul_eq] at h ⊢
    obtain ⟨⟨⟨⟨⟨hp1, hp3⟩, hw4⟩, hg2ok⟩, hi1⟩, hi2⟩ := h
    obtain ⟨hSw4, ew4⟩ := toPWQ_argH a4 hw4
    obtain ⟨hSg2, eg2⟩ := hg2 hg2ok
    obtain ⟨hSi1, ei1⟩ := toPWQ_pwInnerZ (ceC m0) _ SLD_Z hSLD0 _ _ hSw4 hi1
    obtain ⟨hSi2, ei2⟩ := toPWQ_pwInnerZ (ceC m1) _ SLD_Z hSLD0 _ _ hSg2 hi2
    rw [toPolyQ_ldPolyZ L1 hp1, ew4] at ei1
    rw [toPolyQ_ldPolyZ L3 hp3, eg2] at ei2
    exact ⟨Nat.mul_ne_zero hSi1 hSi2, by rw [toPWQ_pwMulZ, ei1, ei2]⟩
  · cases a4 with
    | ld L4 =>
      refine pwIntZ_ok _ _ _ _ fun h => ?_
      simp only [Bool.and_eq_true, Nat.mul_eq] at h ⊢
      obtain ⟨⟨⟨⟨⟨hp1, hp4⟩, hw3⟩, hg2ok⟩, hi1⟩, hi2⟩ := h
      obtain ⟨hSw3, ew3⟩ := toPWQ_ldPWZ L3 hw3
      obtain ⟨hSg2, eg2⟩ := hg2 hg2ok
      obtain ⟨hSi1, ei1⟩ := toPWQ_pwInnerZ (ceC m2) _ SLD_Z hSLD0 _ _ hSw3 hi1
      obtain ⟨hSi2, ei2⟩ := toPWQ_pwInnerZ (ceC m3) _ SLD_Z hSLD0 _ _ hSg2 hi2
      rw [toPolyQ_ldPolyZ L1 hp1, ew3] at ei1
      rw [toPolyQ_ldPolyZ L4 hp4, eg2] at ei2
      exact ⟨Nat.mul_ne_zero hSi1 hSi2, by rw [toPWQ_pwMulZ, ei1, ei2]⟩
    | hat m4 =>
      refine fMul_ok (pwIntZ_ok _ _ _ _ fun h => ?_) (pwIntZ_ok _ _ _ _ fun h => ?_)
      · simp only [Bool.and_eq_true, Nat.mul_eq] at h ⊢
        obtain ⟨hS1, e1⟩ := toPWQ_ldPWZ L1 h.1
        obtain ⟨hS3, e3⟩ := toPWQ_ldPWZ L3 h.2
        exact ⟨Nat.mul_ne_zero hS1 hS3, by rw [toPWQ_pwMulZ, e1, e3]⟩
      · simp only [Nat.mul_eq]
        obtain ⟨hSg2, eg2⟩ := hg2 h
        exact ⟨Nat.mul_ne_zero Nat.one_ne_zero hSg2, by rw [toPWQ_pwMulZ, toPWQ_hatPWZ, eg2]⟩
def sumFracList : List (ℤ × ℕ × Bool) → ℤ × ℕ × Bool
  | [] => fZero
  | x :: xs => fAdd x (sumFracList xs)
private theorem sumFracList_ok {α : Type*} : ∀ (l : List α) (f : α → ℤ × ℕ × Bool) (g : α → ℚ),
    (∀ x ∈ l, FracOK (f x) (g x)) → FracOK (sumFracList (l.map f)) (sumQ (l.map g))
  | [], _, _, _ => fZero_ok
  | x :: xs, f, g, h =>
    fAdd_ok (h x (List.mem_cons.mpr (Or.inl rfl)))
      (sumFracList_ok xs f g fun y hy => h y (List.mem_cons_of_mem _ hy))
def diagHatZ (L1 : LD) (d2 : ℕ) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    (L3 : LD) (a4 : ArgH) : ℤ × ℕ × Bool :=
  let d1 := L1.1
  let d3 := L3.1
  let s := sumFracList ((List.range (d1 + 1)).map fun j =>
    if j ≤ d3 ∧ d3 - j ≤ d2 then
      fScaleNat (Nat.mul (chooseM d1 j) (chooseM d2 (Nat.sub d3 j))) 1
        (dopHatZ L1 g2 Sg2 ok_g2 L3 a4 (Nat.sub d1 j) (Nat.sub d3 j) j (Nat.sub (Nat.add d2 j) d3))
    else fZero)
  fScaleNat 1 (Nat.mul (factM d1) (factM d2)) s
private theorem diagHatZ_ok (L1 : LD) (d2 : ℕ) (g2 : List (List ℤ)) (Sg2 : ℕ) (ok_g2 : Bool)
    {g2q : List (List ℚ)} (hg2 : ok_g2 = true → Sg2 ≠ 0 ∧ toPWQ Sg2 g2 = g2q)
    (L3 : LD) (a4 : ArgH) :
    FracOK (diagHatZ L1 d2 g2 Sg2 ok_g2 L3 a4) (diagHatQ L1 d2 g2q L3 a4) := by
  unfold diagHatZ diagHatQ
  dsimp only
  simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  rw [← factM_eq L1.1, ← factM_eq d2, show (1 : ℚ) / (((factM L1.1 * factM d2 : ℕ) : ℚ)) =
    ((1 : ℕ) : ℚ) / ((factM L1.1 * factM d2 : ℕ) : ℚ) by simp]
  refine fScaleNat_ok 1 (factM L1.1 * factM d2) ?_
  refine sumFracList_ok (List.range (L1.1 + 1)) _ _ fun j _ => ?_
  split_ifs
  · rw [← chooseM_eq L1.1 j, ← chooseM_eq d2 (L3.1 - j),
      show (((chooseM L1.1 j * chooseM d2 (L3.1 - j) : ℕ) : ℚ)) =
        (((chooseM L1.1 j * chooseM d2 (L3.1 - j) : ℕ) : ℚ)) / ((1 : ℕ) : ℚ) by simp]
    exact fScaleNat_ok _ 1 (dopHatZ_ok L1 g2 Sg2 ok_g2 hg2 L3 a4 _ _ _ _)
  · exact fZero_ok
def offHatRightTermZ (L1 : LD) (m2 : ℕ) (L3 : LD) (a4 : ArgH) (f4opt : Option LD) : ℤ × ℕ × Bool :=
  match a4, f4opt with
  | .ld L4, some F4 => if L4.1 = 0 then fZero else diagHatZ L1 1 (hatPWZ m2) 1 true L3 (.ld F4)
  | .hat m4, _ => diagHatZ L1 1 (hatPWZ m2) 1 true L3 (.ld (hatFlatLD m4))
  | _, _ => fZero
private theorem offHatRightTermZ_ok (L1 : LD) (m2 : ℕ) (L3 : LD) (a4 : ArgH) (f4opt : Option LD) :
    FracOK (offHatRightTermZ L1 m2 L3 a4 f4opt) (offHatRightTerm L1 m2 L3 a4 f4opt) := by
  have hg2 : (true = true) → (1 : ℕ) ≠ 0 ∧ toPWQ 1 (hatPWZ m2) = hatPW m2 :=
    fun _ => ⟨Nat.one_ne_zero, toPWQ_hatPWZ m2⟩
  cases a4 with
  | ld L4 =>
    cases f4opt with
    | none => exact fZero_ok
    | some F4 =>
      dsimp only [offHatRightTermZ, offHatRightTerm]
      split_ifs
      · exact fZero_ok
      · exact diagHatZ_ok L1 1 (hatPWZ m2) 1 true hg2 L3 (.ld F4)
  | hat m4 =>
    dsimp only [offHatRightTermZ, offHatRightTerm]
    exact diagHatZ_ok L1 1 (hatPWZ m2) 1 true hg2 L3 (.ld (hatFlatLD m4))
def pairHatRhs (w' : List ℕ) : Option (LD × LD × ArgH × Option LD) :=
  match w' with
  | [b] => if b < 8 then some (getLDC letsC 0, getLDC flatsC 0, .ld (getLDC letsC (b + 1)), some (getLDC flatsC (b + 1))) else none
  | [b1, b2] =>
    if b1 < 8 ∧ b2 < 8 then some (getLDC letsC (b1 + 1), getLDC flatsC (b1 + 1), .ld (getLDC letsC (b2 + 1)), some (getLDC flatsC (b2 + 1)))
    else if 4 ≤ b1 ∧ b1 < 8 ∧ 8 ≤ b2 ∧ b2 < 17 then some (getLDC letsC (b1 + 1), getLDC flatsC (b1 + 1), .hat (b2 - 8), none)
    else none
  | _ => none
def pairHatWordZ (a h : ℕ) (w' : List ℕ) : Option (ℤ × ℕ × Bool) :=
  if !(4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17) then none
  else
    let L1 := getLDC letsC (a + 1)
    let F1 := getLDC flatsC (a + 1)
    let m2 := h - 8
    let g2 := hatPWZ m2
    let F2 := ldPWZ (hatFlatLD m2)
    let r := L1.1 + 1
    match pairHatRhs w' with
    | none => none
    | some tup =>
      let L3 := tup.1
      let F3 := tup.2.1
      let a4 := tup.2.2.1
      let f4opt := tup.2.2.2
      let s := L3.1 + a4.deg
      if r = s then
        some (diagHatZ L1 1 g2 1 true L3 a4)
      else if r = s + 1 then
        let tA := diagHatZ L1 0 F2.1 F2.2.1 F2.2.2 L3 a4
        let tB := if L1.1 = 0 then fZero else diagHatZ F1 1 g2 1 true L3 a4
        some (fNeg (fAdd tA tB))
      else if s = r + 1 then
        let tA := offHatRightTermZ L1 m2 L3 a4 f4opt
        let tB := if L3.1 = 0 then fZero else diagHatZ L1 1 g2 1 true F3 a4
        some (fNeg (fAdd tA tB))
      else
        some fZero
private theorem pairHatWordQ_eq_rhs (a h : ℕ) (w' : List ℕ) :
    pairHatWordQ a h w' =
      if !(4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17) then none
      else
        let L1 := getLDC letsC (a + 1)
        let F1 := getLDC flatsC (a + 1)
        let m2 := h - 8
        let g2 := hatPW m2
        let F2 := ldPW (hatFlatLD m2)
        let r := L1.1 + 1
        match pairHatRhs w' with
        | none => none
        | some tup =>
          let L3 := tup.1
          let F3 := tup.2.1
          let a4 := tup.2.2.1
          let f4opt := tup.2.2.2
          let s := L3.1 + a4.deg
          if r = s then some (diagHatQ L1 1 g2 L3 a4)
          else if r = s + 1 then
            let tA := diagHatQ L1 0 F2 L3 a4
            let tB := if L1.1 = 0 then 0 else diagHatQ F1 1 g2 L3 a4
            some (-(tA + tB))
          else if s = r + 1 then
            let tA := offHatRightTerm L1 m2 L3 a4 f4opt
            let tB := if L3.1 = 0 then 0 else diagHatQ L1 1 g2 F3 a4
            some (-(tA + tB))
          else some 0 := by
  match w' with
  | [] => rfl
  | [b] => unfold pairHatWordQ pairHatRhs; dsimp only; split_ifs <;> rfl
  | [b1, b2] => unfold pairHatWordQ pairHatRhs; dsimp only; split_ifs <;> rfl
  | _ :: _ :: _ :: _ => rfl
private theorem pairHatWordZ_eq (a h : ℕ) (w' : List ℕ) (f : ℤ × ℕ × Bool)
    (hz : pairHatWordZ a h w' = some f) (hok : f.2.2 = true) :
    f.2.1 ≠ 0 ∧ pairHatWordQ a h w' = some ((f.1 : ℚ) / (f.2.1 : ℚ)) := by
  rw [pairHatWordQ_eq_rhs]
  unfold pairHatWordZ at hz
  split_ifs at hz ⊢ with hnot
  have hg2 : (true = true) → (1 : ℕ) ≠ 0 ∧ toPWQ 1 (hatPWZ (h - 8)) = hatPW (h - 8) :=
    fun _ => ⟨Nat.one_ne_zero, toPWQ_hatPWZ (h - 8)⟩
  have hF2 : (ldPWZ (hatFlatLD (h - 8))).2.2 = true →
      (ldPWZ (hatFlatLD (h - 8))).2.1 ≠ 0 ∧
        toPWQ (ldPWZ (hatFlatLD (h - 8))).2.1 (ldPWZ (hatFlatLD (h - 8))).1 = ldPW (hatFlatLD (h - 8)) :=
    toPWQ_ldPWZ (hatFlatLD (h - 8))
  dsimp only at hz ⊢
  generalize pairHatRhs w' = rhs at hz ⊢
  cases rhs with
  | none => cases hz
  | some tup =>
    rcases tup with ⟨L3, F3, a4, f4opt⟩
    dsimp only at hz ⊢
    by_cases hrs : (getLDC letsC (a + 1)).1 + 1 = L3.1 + a4.deg
    · simp only [hrs, ↓reduceIte] at hz ⊢
      injection hz with hf; subst hf
      obtain ⟨hd, heq⟩ := diagHatZ_ok _ 1 _ 1 true hg2 L3 a4 hok
      exact ⟨hd, congrArg some heq.symm⟩
    · simp only [hrs, ↓reduceIte] at hz ⊢
      by_cases hrs1 : (getLDC letsC (a + 1)).1 + 1 = L3.1 + a4.deg + 1
      · simp only [hrs1, ↓reduceIte] at hz ⊢
        injection hz with hf; subst hf
        have hB : FracOK (if (getLDC letsC (a + 1)).1 = 0 then fZero
            else diagHatZ (getLDC flatsC (a + 1)) 1 (hatPWZ (h - 8)) 1 true L3 a4)
            (if (getLDC letsC (a + 1)).1 = 0 then 0
            else diagHatQ (getLDC flatsC (a + 1)) 1 (hatPW (h - 8)) L3 a4) := by
          split_ifs
          · exact fZero_ok
          · exact diagHatZ_ok _ 1 _ 1 true hg2 L3 a4
        obtain ⟨hd, heq⟩ := fNeg_ok (fAdd_ok (diagHatZ_ok _ 0 _ _ _ hF2 L3 a4) hB) hok
        exact ⟨hd, congrArg some heq.symm⟩
      · simp only [hrs1, ↓reduceIte] at hz ⊢
        by_cases hsr1 : L3.1 + a4.deg = (getLDC letsC (a + 1)).1 + 1 + 1
        · simp only [hsr1, ↓reduceIte] at hz ⊢
          injection hz with hf; subst hf
          have hB : FracOK (if L3.1 = 0 then fZero
              else diagHatZ (getLDC letsC (a + 1)) 1 (hatPWZ (h - 8)) 1 true F3 a4)
              (if L3.1 = 0 then 0
              else diagHatQ (getLDC letsC (a + 1)) 1 (hatPW (h - 8)) F3 a4) := by
            split_ifs
            · exact fZero_ok
            · exact diagHatZ_ok _ 1 _ 1 true hg2 F3 a4
          obtain ⟨hd, heq⟩ := fNeg_ok (fAdd_ok (offHatRightTermZ_ok _ (h - 8) L3 a4 f4opt) hB) hok
          exact ⟨hd, congrArg some heq.symm⟩
        · simp only [hsr1, ↓reduceIte] at hz ⊢
          injection hz with hf; subst hf
          obtain ⟨hd, heq⟩ := fZero_ok hok
          exact ⟨hd, congrArg some heq.symm⟩
def pairHatZ (w w' : List ℕ) : Option (ℤ × ℕ × Bool) :=
  match w with
  | [a, h] =>
    if 4 ≤ a ∧ a < 8 ∧ 8 ≤ h ∧ h < 17 then pairHatWordZ a h w'
    else match w' with
      | [a', h'] => pairHatWordZ a' h' w
      | _ => none
  | _ =>
    match w' with
    | [a', h'] => pairHatWordZ a' h' w
    | _ => none
private theorem pairHatZ_eq (w w' : List ℕ) (f : ℤ × ℕ × Bool)
    (hz : pairHatZ w w' = some f) (hok : f.2.2 = true) :
    f.2.1 ≠ 0 ∧ pairHatQ w w' = some ((f.1 : ℚ) / (f.2.1 : ℚ)) := by
  unfold pairHatZ at hz
  unfold pairHatQ
  match w with
  | [a, h] =>
    dsimp only at hz ⊢
    split_ifs at hz ⊢ with hh
    · exact pairHatWordZ_eq a h w' f hz hok
    · match w' with
      | [] => cases hz
      | [_] => cases hz
      | [a', h'] => exact pairHatWordZ_eq a' h' [a, h] f hz hok
      | _ :: _ :: _ :: _ => cases hz
  | [] =>
    match w' with
    | [] => cases hz
    | [_] => cases hz
    | [a', h'] => exact pairHatWordZ_eq a' h' [] f hz hok
    | _ :: _ :: _ :: _ => cases hz
  | [b] =>
    match w' with
    | [] => cases hz
    | [_] => cases hz
    | [a', h'] => exact pairHatWordZ_eq a' h' [b] f hz hok
    | _ :: _ :: _ :: _ => cases hz
  | c1 :: c2 :: c3 :: cs =>
    match w' with
    | [] => cases hz
    | [_] => cases hz
    | [a', h'] => exact pairHatWordZ_eq a' h' (c1 :: c2 :: c3 :: cs) f hz hok
    | _ :: _ :: _ :: _ => cases hz
def pairHatOKFast (D : ℕ) (w w' : List ℕ) (e : ℤ × ℕ) : Bool :=
  match pairHatZ w w' with
  | some f =>
      and f.2.2
        (ieqH (Int.mul (Int.mul e.1 (Int.ofNat (Nat.pow 2 e.2))) (Int.ofNat f.2.1))
              (Int.mul f.1 (Int.ofNat D)))
  | none => false
theorem pairHatOKFast_sound {D : ℕ} (hD : D ≠ 0) (w w' : List ℕ) (e : ℤ × ℕ)
    (h : pairHatOKFast D w w' e = true) : ev e D = pairing (wkern w) (wkern w') := by
  unfold pairHatOKFast at h
  rcases hz : pairHatZ w w' with _ | f
  · rw [hz] at h; simp at h
  rw [hz] at h
  simp only [Bool.and_eq_true, ieqH_iff, Nat.pow_eq] at h
  obtain ⟨hok, heq⟩ := h
  have heq' : e.1 * ((2 ^ e.2 : ℕ) : ℤ) * (f.2.1 : ℤ) = f.1 * (D : ℤ) := heq
  obtain ⟨hden0, hq⟩ := pairHatZ_eq w w' f hz hok
  rw [pairHatQ_sound w w' ((f.1 : ℚ) / (f.2.1 : ℚ)) hq, ev]
  have hdenR : (f.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hR : (e.1 : ℝ) * (2 : ℝ) ^ e.2 * (f.2.1 : ℝ) = (f.1 : ℝ) * (D : ℝ) := by
    have hc : (((e.1 * ((2 ^ e.2 : ℕ) : ℤ) * (f.2.1 : ℤ) : ℤ)) : ℝ) = (((f.1 * (D : ℤ) : ℤ)) : ℝ) :=
      congrArg (fun z : ℤ => (z : ℝ)) heq'
    push_cast at hc
    exact hc
  push_cast
  rw [div_eq_div_iff hDR hdenR]
  exact hR
theorem isJbC_eq (w : List ℕ) : isJbC w = isJ w := rfl
def aaHatRowFast (D : ℕ) (w : List ℕ) : List (List ℕ) → List (ℤ × ℕ) → Bool
  | [], _ => true
  | w' :: ws, row =>
      and (pairHatOKFast D w w' (hdE row)) (aaHatRowFast D w ws (tlE row))
theorem aaHatRowFast_spec (D : ℕ) (w : List ℕ) :
    ∀ (ws : List (List ℕ)) (row : List (ℤ × ℕ)), aaHatRowFast D w ws row = true →
      ∀ k, k < ws.length → pairHatOKFast D w (ws.getD k []) (row.getD k (0, 0)) = true
  | [], _, _, k, hk => by simp at hk
  | w' :: ws, row, h, k, hk => by
    change (pairHatOKFast D w w' (hdE row) && aaHatRowFast D w ws (tlE row)) = true at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero =>
      cases row <;> exact h.1
    | succ k =>
      have ih := aaHatRowFast_spec D w ws (tlE row) h.2 k (by simpa using hk)
      cases row <;> simpa [tlE] using ih
def aaHatRowsTop (D : ℕ) (wsHat : List (List ℕ)) :
    ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | _, [], _ => true
  | skip, w :: ws, rows =>
      and (aaHatRowFast D w wsHat ((hdR rows).drop skip))
          (aaHatRowsTop D wsHat (Nat.sub skip 1) ws (tlR rows))
theorem aaHatRowsTop_spec (D : ℕ) (wsHat : List (List ℕ)) :
    ∀ (skip : ℕ) (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))),
      ws.length ≤ skip →
      aaHatRowsTop D wsHat skip ws rows = true →
      ∀ i < ws.length, ∀ k < wsHat.length,
        pairHatOKFast D (ws.getD i []) (wsHat.getD k []) ((rows.getD i []).getD (skip - i + k) (0, 0)) = true
  | _, [], _, _, _, i, hi, _, _ => by simp at hi
  | skip, w :: ws, rows, hle, h, i, hi, k, hk => by
    change (aaHatRowFast D w wsHat ((hdR rows).drop skip) &&
      aaHatRowsTop D wsHat (skip - 1) ws (tlR rows)) = true at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hr := aaHatRowFast_spec D w wsHat ((hdR rows).drop skip) h.1 k hk
      have hhd : hdR rows = rows.getD 0 [] := by cases rows <;> rfl
      rw [hhd] at hr
      rw [Nat.sub_zero]
      have hdrop : ∀ (l : List (ℤ × ℕ)) (s m : ℕ), (l.drop s).getD m (0, 0) = l.getD (s + m) (0, 0) := by
        intro l; induction l with
        | nil => intro s m; simp
        | cons x xs ih =>
          intro s m; cases s with
          | zero => simp
          | succ s => simp only [List.drop_succ_cons, Nat.succ_add, List.getD_cons_succ, ih s m]
      rwa [hdrop] at hr
    | succ i =>
      have hle' : ws.length ≤ skip - 1 := by simp at hle; omega
      have ih := aaHatRowsTop_spec D wsHat (skip - 1) ws (tlR rows) hle' h.2 i (by simpa using hi) k hk
      have htl : (tlR rows).getD i [] = rows.getD (i + 1) [] := by cases rows <;> simp [tlR]
      rw [htl, show skip - 1 - i + k = skip - (i + 1) + k by simp at hle; omega] at ih
      exact ih
def aaHatRowsBotN (D : ℕ) : ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => true
  | n + 1, w :: ws, rows =>
      and (aaHatRowFast D w (w :: ws) (hdR rows))
          (aaHatRowsBotN D n ws (tlR rows))
theorem aaHatRowsBotN_spec (D : ℕ) :
    ∀ (n : ℕ) (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))),
      aaHatRowsBotN D n ws rows = true →
      ∀ i < n, ∀ k, i + k < ws.length →
        pairHatOKFast D (ws.getD i []) (ws.getD (i + k) []) ((rows.getD i []).getD k (0, 0)) = true
  | 0, _, _, _, i, hi, _, _ => by simp at hi
  | _ + 1, [], _, _, i, _, k, hk => by simp at hk
  | n + 1, w :: ws, rows, h, i, hi, k, hk => by
    change (aaHatRowFast D w (w :: ws) (hdR rows) && aaHatRowsBotN D n ws (tlR rows)) = true at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hr := aaHatRowFast_spec D w (w :: ws) (hdR rows) h.1 k (by simpa using hk)
      have hhd : hdR rows = rows.getD 0 [] := by cases rows <;> rfl
      rw [hhd] at hr
      simpa only [Nat.zero_add, List.getD_cons_zero] using hr
    | succ i =>
      have ih := aaHatRowsBotN_spec D n ws (tlR rows) h.2 i (by omega) k (by simp at hk; omega)
      have htl : (tlR rows).getD i [] = rows.getD (i + 1) [] := by cases rows <;> simp [tlR]
      rw [htl] at ih
      simpa only [List.getD_cons_succ, show i + 1 + k = (i + k) + 1 by omega] using ih
end Distinct67.WPF.MAA
end
end Src_Distinct67_WPF_MomAAHat
