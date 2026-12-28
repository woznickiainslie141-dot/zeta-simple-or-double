/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted the JJ pairing slice from chunk 27. Repartitioned the checks for chkO_ok into 8-row pieces and a final remainder.
-/
import Raw979.Words

section Src_Distinct67_WPF_MomJSPerm
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MJ
def permL (I : ℕ → ℕ → ℝ) : List ℕ → List ℕ → ℝ
  | [], C => if C = [] then 1 else 0
  | a :: A, C => ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j)
theorem permL_nil (I : ℕ → ℕ → ℝ) (C : List ℕ) : permL I [] C = if C = [] then 1 else 0 := by
  simp [permL]
theorem permL_cons (I : ℕ → ℕ → ℝ) (a : ℕ) (A C : List ℕ) :
    permL I (a :: A) C = ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j) := by
  simp [permL]
theorem permL_len_ne (I : ℕ → ℕ → ℝ) : ∀ (A C : List ℕ), A.length ≠ C.length → permL I A C = 0
  | [], C, h => by
    rw [permL_nil, if_neg]
    intro hC
    subst hC
    exact h rfl
  | a :: A, C, h => by
    rw [permL_cons]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [permL_len_ne I A (C.eraseIdx j) (by
      rw [List.length_eraseIdx_of_lt hj']
      simp only [List.length_cons] at h
      omega), mul_zero]
theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj
theorem prod_map_eraseIdx (s : ℕ → ℝ) : ∀ (l : List ℕ) (j : ℕ), j < l.length →
    (l.map s).prod = s (l.getD j 0) * ((l.eraseIdx j).map s).prod
  | [], j, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, j + 1, h => by
    simp only [List.map_cons, List.prod_cons, List.getD_cons_succ, List.eraseIdx_cons_succ]
    rw [prod_map_eraseIdx s l j (by simp at h; omega)]
    ring
theorem permL_scale (I T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (D : ℝ) :
    ∀ (A C : List ℕ), (∀ x ∈ A, ∀ y ∈ C, I x y = s x * s y * T x y / D) →
      permL I A C = (A.map s).prod * (C.map s).prod * permL T A C / D ^ A.length
  | [], C, _ => by
    rw [permL_nil, permL_nil]
    split_ifs with hC
    · subst hC; simp
    · simp
  | a :: A, C, h => by
    rw [permL_cons, permL_cons, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [h a List.mem_cons_self _ (getD_mem hj'),
      permL_scale I T s D A (C.eraseIdx j) (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y
        (List.mem_of_mem_eraseIdx hy)), prod_map_eraseIdx s C j hj']
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    ring
theorem getD_map0 (g : ℕ → ℕ) (hg : g 0 = 0) (C : List ℕ) (j : ℕ) : (C.map g).getD j 0 = g (C.getD j 0) := by
  induction C generalizing j with
  | nil => simp [hg]
  | cons c C ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j
theorem permL_map (T : ℕ → ℕ → ℝ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ∀ (A C : List ℕ), permL T (A.map g) (C.map g) = permL (fun x y => T (g x) (g y)) A C
  | [], C => by
    rw [List.map_nil, permL_nil, permL_nil]
    simp
  | a :: A, C => by
    rw [List.map_cons, permL_cons, permL_cons, List.length_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.eraseIdx_map, permL_map T g hg A (C.eraseIdx j), getD_map0 g hg]
theorem len_eq (l : List ℕ) : Mom.len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem rapp_eq (pre l : List ℕ) : Mom.rapp pre l = pre.reverse ++ l := by
  induction pre generalizing l with
  | nil => rfl
  | cons a pre ih =>
    show Mom.rapp pre (a :: l) = _
    rw [ih]
    simp
def picksGo (F : ℕ → List ℕ → ℤ) (C : List ℕ) : List ℕ → ℤ :=
  List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (Mom.rapp pre C')) (ih (c :: pre))) C
theorem picksGo_eq (F : ℕ → List ℕ → ℤ) (C pre : List ℕ) :
    picksGo F C pre = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (pre.reverse ++ C.eraseIdx j) := by
  induction C generalizing pre with
  | nil => rfl
  | cons c C ih =>
    show F c (Mom.rapp pre C) + picksGo F C (c :: pre) = _
    rw [ih, rapp_eq, List.length_cons, Finset.sum_range_succ', add_comm]
    simp
theorem picks_eq (F : ℕ → List ℕ → ℤ) (C : List ℕ) :
    Mom.picks F C = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (C.eraseIdx j) := by
  show picksGo F C [] = _
  rw [picksGo_eq]
  simp
theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
def tget (TI : List (List ℤ)) (p q : ℕ) : ℝ := ((TI.getD p []).getD q 0 : ℤ)
theorem perm_eq (TI : List (List ℤ)) : ∀ (A C : List ℕ), (Mom.perm TI A C : ℝ) = permL (tget TI) A C
  | [], C => by
    rw [permL_nil]
    cases C with
    | nil => show ((1 : ℤ) : ℝ) = _; simp
    | cons c C => show ((0 : ℤ) : ℝ) = _; simp
  | a :: A, C => by
    show ((Mom.picks (fun c C' => Int.mul (Mom.lgetI (Mom.lgetL TI a) c) (Mom.perm TI A C')) C : ℤ) : ℝ) = _
    rw [picks_eq, permL_cons]
    simp only [show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perm_eq TI A (C.eraseIdx j), lgetI_eq, lgetL_eq]
    rfl
theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · rw [decide_eq_false h]
    cases h' : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') h
theorem pairN_eq (TI : List (List ℤ)) (TJ : List ℤ) (A C : List ℕ) :
    Mom.pairN TI TJ A C =
      if A.length = C.length then Mom.perm TI A C
      else if A.length = C.length + 1 then
        -(∑ j ∈ Finset.range A.length, TJ.getD (A.getD j 0) 0 * Mom.perm TI (A.eraseIdx j) C)
      else if C.length = A.length + 1 then
        -(∑ j ∈ Finset.range C.length, TJ.getD (C.getD j 0) 0 * Mom.perm TI A (C.eraseIdx j))
      else 0 := by
  unfold Mom.pairN
  simp only [len_eq, beq_eq_decide, Nat.succ_eq_add_one, Bool.cond_decide, picks_eq, lgetI_eq,
    show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl, show ∀ x : ℤ, Int.neg x = -x from fun _ => rfl]
end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSPerm
section Src_Distinct67_WPF_MomJSBox
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.Raw
open B16 Distinct67.WPF.MJ
namespace MJ
structure Nice (σ : ℝ → ℝ) : Prop where
  meas : Measurable σ
  bdd : ∃ C, ∀ x, |σ x| ≤ C
  supp : ∀ x, σ x ≠ 0 → 0 ≤ x ∧ x ≤ 1
theorem jfun_nice (i : ℕ) : Nice (jfun i) := by
  have hr := letterOf_regular i
  unfold jfun
  revert hr
  cases letterOf i with
  | J σ len =>
    intro hr
    obtain ⟨-, hle, hreg, hsupp⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · exact hreg.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨C, fun x => hC fun _ => x⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := hsupp x hx
      exact ⟨h1, h2.trans hle⟩
  | A d K len =>
    intro _
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun x hx => absurd rfl hx⟩
structure KGood {n : ℕ} (G : (Fin n → ℝ) → ℝ) : Prop where
  meas : Measurable G
  bdd : ∃ C, ∀ u, |G u| ≤ C
  supp : ∀ u, G u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1
theorem jprod_good (σs : List (ℝ → ℝ)) (hσ : ∀ σ ∈ σs, Nice σ) (n : ℕ) : KGood ((jprod σs).f n) := by
  by_cases hn : n = σs.length
  · subst hn
    have e : (jprod σs).f σs.length = fun u => ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) :=
      funext (jprod_f_self σs)
    rw [e]
    have hn' : ∀ i : Fin σs.length, Nice (σs.get i) := fun i => hσ _ (List.get_mem σs i)
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.measurable_sum _ fun π _ =>
        Finset.measurable_prod _ fun i _ => (hn' i).meas.comp (measurable_pi_apply _)
    · choose C hC using fun i => (hn' i).bdd
      refine ⟨∑ _π : Equiv.Perm (Fin σs.length), ∏ i, C i, fun u => ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hC i _
    · intro u hu k
      obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := Finset.prod_ne_zero_iff.mp hπ (π.symm k) (Finset.mem_univ _)
      have h2 := (hn' (π.symm k)).supp _ h1
      simpa using h2
  · have e : (jprod σs).f n = fun _ => 0 := funext fun u => jprod_f_ne σs hn u
    rw [e]
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun u hu => absurd rfl hu⟩
theorem jprod_symm (σs : List (ℝ → ℝ)) {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    (jprod σs).f n (fun i => u (π i)) = (jprod σs).f n u := by
  by_cases hn : n = σs.length
  · subst hn
    rw [jprod_f_self, jprod_f_self]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => ∏ i, σs.get i (u (ρ i)))
  · rw [jprod_f_ne σs hn, jprod_f_ne σs hn]
theorem jprod_rowLast (F : ℕ → ℝ → ℝ) (A : List ℕ) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (jprod (A.map F)).f (n + 1) u =
      ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init u) := by
  induction A generalizing n with
  | nil => simp [jprod_nil, Kern.one_f]
  | cons a A ih =>
    rw [List.map_cons, jprod_cons, jk_mul_f_succ, Fin.sum_univ_castSucc, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      List.map_cons, jprod_cons, Fin.succAbove_last]
    congr 1
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [jk_mul_f_zero, mul_zero]
    | succ m =>
      have h1 : ∀ b : Fin (m + 1), (jprod (A.map F)).f (m + 1) (fun k => u ((Fin.castSucc b).succAbove k)) =
          ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last (m + 1))) *
            (jprod ((A.eraseIdx j).map F)).f m (fun k => Fin.init u (b.succAbove k)) := by
        intro b
        rw [ih]
        have hl : (Fin.castSucc b).succAbove (Fin.last m) = Fin.last (m + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last b)), Fin.succ_last]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl]
        congr 2
        funext k
        simp [Fin.init, Fin.castSucc_succAbove_castSucc]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [jk_mul_f_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.init]
      ring
theorem kgood_last_init {m : ℕ} {σ : ℝ → ℝ} {G : (Fin m → ℝ) → ℝ} (hσ : Nice σ) (hG : KGood G) :
    KGood (fun u : Fin (m + 1) → ℝ => σ (u (Fin.last m)) * G (Fin.init u)) := by
  obtain ⟨B1, hB1⟩ := hσ.bdd
  obtain ⟨B2, hB2⟩ := hG.bdd
  refine ⟨(hσ.meas.comp (measurable_pi_apply _)).mul (hG.meas.comp (measurable_init m)),
    ⟨B1 * B2, fun u => ?_⟩, fun u hu i => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 (u (Fin.last m))))
  · have h1 : σ (u (Fin.last m)) ≠ 0 := left_ne_zero_of_mul hu
    have h2 : G (Fin.init u) ≠ 0 := right_ne_zero_of_mul hu
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact hσ.supp _ h1
    · exact hG.supp _ h2 k
theorem integrable_goodR {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : Measurable G1) (hb1 : ∃ C, ∀ u, |G1 u| ≤ C)
    (h2 : KGood G2) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨C2, hC2⟩ := h2.bdd
  refine integrableOn_prod_mul (h1.mul h2.meas) (C := C1 * C2) (R := 1) (fun u => ?_)
    (fun u hu => h2.supp u (right_ne_zero_of_mul hu))
  rw [abs_mul]
  exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) ((abs_nonneg _).trans (hC1 u))
theorem integrable_goodL {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : KGood G1) (h2 : Measurable G2)
    (hb2 : ∃ C, ∀ u, |G2 u| ≤ C) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  have := integrable_goodR h2 hb2 h1
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ici
  ring
theorem setIntegral_fin0 (G : (Fin 0 → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin 0 → ℝ), G u = G (fun i => i.elim0) := by
  have hs : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := by
    ext u
    simp only [Set.mem_Ici, Set.mem_univ, iff_true]
    exact fun i => i.elim0
  rw [hs, Measure.restrict_univ]
  have : (fun u : Fin 0 → ℝ => G u) = fun _ => G (fun i => i.elim0) :=
    funext fun u => congrArg G (Subsingleton.elim _ _)
  rw [this, integral_const]
  have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  simp [Measure.real, h1]
def rotTo {m : ℕ} (b : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).trans b.cycleRange.symm
theorem rotTo_last {m : ℕ} (b : Fin (m + 1)) : rotTo b (Fin.last m) = b := by
  simp [rotTo]
theorem rotTo_castSucc {m : ℕ} (b : Fin (m + 1)) (k : Fin m) : rotTo b k.castSucc = b.succAbove k := by
  simp [rotTo, Fin.coeSucc_eq_succ]
section Box
variable (F : ℕ → ℝ → ℝ)
def I2 (a c : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * (F a x * F c x)
def M2 (a : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * F a x
variable (hF : ∀ a, Nice (F a))
include hF
theorem good_map (A : List ℕ) (n : ℕ) : KGood ((jprod (A.map F)).f n) :=
  jprod_good _ (fun σ hσ => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hσ; exact hF a) n
theorem box_eq (A : List ℕ) : ∀ (C : List ℕ) (n : ℕ),
    (n.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin n → ℝ),
      (∏ i, u i) * ((jprod (A.map F)).f n u * (jprod (C.map F)).f n u) =
      if A.length = n then permL (I2 F) A C else 0 := by
  induction A with
  | nil =>
    intro C n
    cases n with
    | zero =>
      rw [setIntegral_fin0]
      simp only [List.map_nil, jprod_nil, Kern.one_f, if_true, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, Finset.univ_eq_empty, Finset.prod_empty, List.length_nil, permL_nil]
      cases C with
      | nil => simp [jprod_nil, Kern.one_f]
      | cons c C => simp [List.map_cons, jprod_cons, jk_mul_f_zero]
    | succ m =>
      have h0 : ∀ u : Fin (m + 1) → ℝ, (jprod (([] : List ℕ).map F)).f (m + 1) u = 0 := fun u => by
        simp [jprod_nil, Kern.one_f]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
  | cons a A ih =>
    intro C n
    cases n with
    | zero =>
      have h0 : ∀ u : Fin 0 → ℝ, (jprod ((a :: A).map F)).f 0 u = 0 := fun u => by
        rw [List.map_cons, jprod_cons, jk_mul_f_zero]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
    | succ m =>
      have hK : KGood ((jprod (A.map F)).f m) := good_map F hF A m
      have hC : KGood ((jprod (C.map F)).f (m + 1)) := good_map F hF C (m + 1)
      obtain ⟨Ba, hBa⟩ := (hF a).bdd
      obtain ⟨BK, hBK⟩ := hK.bdd
      have e1 : ∀ u : Fin (m + 1) → ℝ,
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
            ∑ b : Fin (m + 1), (∏ i, u i) * ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) *
              (jprod (C.map F)).f (m + 1) u) := by
        intro u
        rw [List.map_cons, jprod_cons, jk_mul_f_succ, Finset.sum_mul, Finset.mul_sum]
      have hT : ∀ b : Fin (m + 1), IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u))
          (Set.Ici 0) := fun b =>
        integrable_goodR ((((hF a).meas.comp (measurable_pi_apply b))).mul
          (hK.meas.comp (Measurable.of_eval fun k => measurable_pi_apply _)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u b)))⟩ hC
      have e3 : ∀ b : Fin (m + 1), ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u) =
          ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) := by
        intro b
        rw [← setIntegral_Ici_comp_perm (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u)) (rotTo b)]
        congr 1
        funext u
        have hp : ∏ i, u (rotTo b i) = ∏ i, u i := Equiv.prod_comp (rotTo b) u
        have hi : Fin.init (fun i => u (rotTo b i)) = fun k => u (b.succAbove k) := by
          funext k
          simp [Fin.init, rotTo_castSucc]
        simp only [rotTo_last]
        rw [hp, hi, jprod_symm]
      have e5 : ∀ u : Fin (m + 1) → ℝ, (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) =
          ∑ j ∈ Finset.range C.length, (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
              (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) := by
        intro u
        rw [jprod_rowLast, Finset.mul_sum, Finset.mul_sum]
      have hW : ∀ j, IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u)))) (Set.Ici 0) :=
        fun j => integrable_goodR (((hF a).meas.comp (measurable_pi_apply _)).mul
          (hK.meas.comp (measurable_init m)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u (Fin.last m))))⟩
          (kgood_last_init (hF _) (good_map F hF (C.eraseIdx j) m))
      have e6 : ∀ j, ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) =
          (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        intro j
        rw [I2, ← setIntegral_Ici_init_last]
        congr 1
        funext w
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.init]
        ring
      have hL : ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ),
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
          ((m : ℝ) + 1) * ∑ j ∈ Finset.range C.length, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        simp_rw [e1]
        rw [integral_finsetSum _ (fun b _ => hT b)]
        simp_rw [e3]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        congr 1
        simp_rw [e5]
        rw [integral_finsetSum _ (fun j _ => hW j)]
        simp_rw [e6]
      rw [hL]
      simp only [List.length_cons, permL_cons]
      by_cases hA : A.length = m
      · rw [if_pos (by omega), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := ih (C.eraseIdx j) m
        rw [if_pos hA] at h
        rw [← h, Nat.factorial_succ]
        push_cast
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg (by omega)]
        have h0 : ∀ j, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) = 0 := by
          intro j
          have h := ih (C.eraseIdx j) m
          rw [if_neg hA] at h
          have hf : ((m.factorial : ℝ))⁻¹ ≠ 0 := by positivity
          exact (mul_eq_zero.mp h).resolve_left hf
        simp [h0]
theorem box_succ (A C : List ℕ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ),
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, M2 F (A.getD j 0) *
        (if (A.eraseIdx j).length = n then permL (I2 F) (A.eraseIdx j) C else 0) := by
  have hC := good_map F hF C n
  obtain ⟨BC, hBC⟩ := hC.bdd
  have e1 : ∀ w : Fin (n + 1) → ℝ,
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) := by
    intro w
    rw [jprod_rowLast, Finset.sum_mul, Finset.mul_sum]
  have hW : ∀ j, IntegrableOn (fun w : Fin (n + 1) → ℝ => (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w))) (Set.Ici 0) :=
    fun j => integrable_goodL (kgood_last_init (hF _) (good_map F hF (A.eraseIdx j) n))
      (hC.meas.comp (measurable_init n)) ⟨BC, fun w => hBC _⟩
  have e2 : ∀ j, ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) =
      (∫ v in Set.Ici (0 : Fin n → ℝ), (∏ i, v i) *
        ((jprod ((A.eraseIdx j).map F)).f n v * (jprod (C.map F)).f n v)) * M2 F (A.getD j 0) := by
    intro j
    rw [M2, ← setIntegral_Ici_init_last]
    congr 1
    funext w
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun j _ => hW j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e2, ← box_eq F hF (A.eraseIdx j) C n]
  ring
theorem permL_I2_comm (A C : List ℕ) : permL (I2 F) A C = permL (I2 F) C A := by
  by_cases h : A.length = C.length
  · have h1 := box_eq F hF A C A.length
    have h2 := box_eq F hF C A A.length
    rw [if_pos rfl] at h1
    rw [if_pos h.symm] at h2
    rw [← h1, ← h2]
    congr 2
    funext u
    ring
  · rw [permL_len_ne _ _ _ h, permL_len_ne _ _ _ (Ne.symm h)]
end Box
theorem I1_eq_I2 : I1 = I2 jfun := rfl
theorem M1_eq_M2 : M1 = M2 jfun := rfl
theorem conc_map (a : List ℕ) : Conc (jprod (a.map jfun)) a.length := by
  have := conc_jprod (a.map jfun)
  rwa [List.length_map] at this
theorem pairing_J (a b : List ℕ) (ha : isJ a = true) (hb : isJ b = true) :
    pairing (wkern a) (wkern b) =
      if a.length = b.length then permL I1 a b
      else if a.length = b.length + 1 then
        -(∑ j ∈ Finset.range a.length, M1 (a.getD j 0) * permL I1 (a.eraseIdx j) b)
      else if b.length = a.length + 1 then
        -(∑ j ∈ Finset.range b.length, M1 (b.getD j 0) * permL I1 a (b.eraseIdx j))
      else 0 := by
  rw [wkern_J ha, wkern_J hb]
  have hcA := conc_map a
  have hcB := conc_map b
  split_ifs with h1 h2 h3
  · rw [pairing_conc_eq hcA (by rw [h1]; exact hcB)]
    have := box_eq jfun jfun_nice a b a.length
    rw [if_pos rfl] at this
    exact this
  · rw [pairing_conc_succ (a := b.length) (by rw [← h2]; exact hcA) hcB, box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega)]
    rfl
  · rw [pairing_comm, pairing_conc_succ (a := a.length) (by rw [← h3]; exact hcB) hcA,
      box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega),
      permL_I2_comm jfun jfun_nice]
    rfl
  · exact pairing_conc_far hcA hcB (by omega)
def validL (x : ℕ) : Prop := (x < 4 ∨ 8 ≤ x) ∧ x < 28
def Sc (a : List ℕ) : ℝ := (a.map fun x => (pfScale x : ℝ)).prod
def Dq : ℝ := 400 * 3099044504245996706400
theorem I1_num {x y : ℕ} (hx : validL x) (hy : validL y) :
    I1 x y = (pfScale x : ℝ) * pfScale y * tget Mom.tblI (pfIdx x) (pfIdx y) / Dq := by
  rw [I1_eq hx hy, tget, Dq, LCq]
  push_cast
  ring
theorem M1_num {x : ℕ} (hx : validL x) :
    M1 x = (pfScale x : ℝ) * ((Mom.tblJ.getD (pfIdx x) 0 : ℤ) : ℝ) / Dq := by
  rw [M1_eq hx, Dq, LCq]
  push_cast
  ring
theorem pfIdx_zero : pfIdx 0 = 0 := rfl
theorem permL_I1_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    permL I1 a b = Sc a * Sc b * (Mom.perm Mom.tblI (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ a.length := by
  rw [permL_scale I1 (fun x y => tget Mom.tblI (pfIdx x) (pfIdx y)) (fun x => (pfScale x : ℝ)) Dq a b
    (fun x hx y hy => I1_num (ha x hx) (hb y hy)), perm_eq, permL_map _ pfIdx pfIdx_zero]
  rfl
theorem isJ_of_valid {a : List ℕ} (ha : ∀ x ∈ a, validL x) : isJ a = true := by
  unfold isJ
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨h1, h2⟩ := ha x hx
  rw [Nat.mod_eq_of_lt h2]
  exact decide_eq_true h1
theorem Sc_eraseIdx (a : List ℕ) (j : ℕ) (hj : j < a.length) :
    Sc a = (pfScale (a.getD j 0) : ℝ) * Sc (a.eraseIdx j) :=
  prod_map_eraseIdx (fun x => (pfScale x : ℝ)) a j hj
theorem pairing_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    pairing (wkern a) (wkern b) =
      Sc a * Sc b * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ max a.length b.length := by
  rw [pairing_J a b (isJ_of_valid ha) (isJ_of_valid hb), pairN_eq]
  simp only [List.length_map]
  have hD : Dq ≠ 0 := by norm_num [Dq]
  split_ifs with h1 h2 h3
  · rw [permL_I1_num a b ha hb, h1, max_self]
  · rw [h2, max_eq_left (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < a.length := by have := Finset.mem_range.mp hj; omega
    have hv := ha _ (Distinct67.WPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num (a.eraseIdx j) b (fun x hx => ha x (List.mem_of_mem_eraseIdx hx)) hb,
      List.length_eraseIdx_of_lt hj', getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx a j hj', h2]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  · rw [h3, max_eq_right (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < b.length := by have := Finset.mem_range.mp hj; omega
    have hv := hb _ (Distinct67.WPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num a (b.eraseIdx j) ha (fun x hx => hb x (List.mem_of_mem_eraseIdx hx)),
      getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx b j hj']
    simp only [pow_succ]
    field_simp
  · simp
end MJ
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomJSBox
section Src_Distinct67_WPF_MomJSChk
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.Raw
open B16 Distinct67.WPF.MJ
namespace MJ
def pfDen (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 20 else if x = 2 then 300 else if x = 3 then 8000
  else if x = 27 then 45622886400000000000000000000000000000000000 else 1
def validB (x : ℕ) : Bool := (Nat.blt x 4 || Nat.ble 8 x) && Nat.blt x 28
def denW (a : List ℕ) : ℕ := (a.map pfDen).prod
def DnN : ℕ := 400 * 3099044504245996706400
def chkPair (a b : List ℕ) (x : ℤ × ℕ) (D0 : ℕ) : Bool :=
  a.all validB && b.all validB &&
    Mom.ieq (x.1 * ((2 ^ x.2 * denW a * denW b * DnN ^ max a.length b.length : ℕ) : ℤ))
      ((D0 : ℤ) * Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx))
def chkRow (a : List ℕ) (Ws : List (List ℕ)) : List (ℤ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → Bool)
    (fun row => List.casesOn (motive := fun _ => Bool) row true (fun _ _ => false))
    (fun b _ ih row => List.casesOn (motive := fun _ => Bool) row false
      (fun x row' => (!(isJ a && isJ b) || chkPair a b x oDen) && ih row')) Ws
def chkO (Ws : List (List ℕ)) : List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool)
    (fun rows => List.casesOn (motive := fun _ => Bool) rows true (fun _ _ => false))
    (fun a Ws' ih rows => List.casesOn (motive := fun _ => Bool) rows false
      (fun row rows' => chkRow a (a :: Ws') row && ih rows')) Ws
def chkN (l : List (List ℕ × List ℕ × (ℤ × ℕ))) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => chkPair x.1 x.2.1 x.2.2 nDen && ih) l
theorem ieq_eq {a b : ℤ} (h : Mom.ieq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
    | negSucc n => exact absurd h (by simp [Mom.ieq])
  | negSucc m =>
    cases b with
    | ofNat n => exact absurd h (by simp [Mom.ieq])
    | negSucc n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
theorem pfDen_pos (x : ℕ) : 0 < pfDen x := by
  unfold pfDen; split_ifs <;> norm_num
theorem pfScale_eq (x : ℕ) : (pfScale x : ℝ) = 1 / (pfDen x : ℝ) := by
  unfold pfScale pfDen
  split_ifs <;> norm_num
theorem Sc_eq (a : List ℕ) : Sc a = 1 / (denW a : ℝ) := by
  induction a with
  | nil => simp [Sc, denW]
  | cons x a ih =>
    simp only [Sc, denW, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pfScale_eq]
    push_cast
    have h1 : (pfDen x : ℝ) ≠ 0 := by exact_mod_cast (pfDen_pos x).ne'
    have h2 : ((a.map pfDen).prod : ℝ) ≠ 0 := by
      have : 0 < (a.map pfDen).prod := List.prod_pos fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact pfDen_pos z
      exact_mod_cast this.ne'
    field_simp
theorem denW_pos (a : List ℕ) : 0 < denW a :=
  List.prod_pos fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact pfDen_pos z
theorem validB_valid {x : ℕ} (h : validB x = true) : validL x := by
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨h.1, h.2⟩
theorem chkPair_sound {a b : List ℕ} {x : ℤ × ℕ} {D0 : ℕ} (hD : 0 < D0) (h : chkPair a b x D0 = true) :
    ev x D0 = pairing (wkern a) (wkern b) := by
  unfold chkPair at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  have hval := ieq_eq he
  rw [pairing_num a b (fun x hx => validB_valid (ha x hx)) (fun y hy => validB_valid (hb y hy)), Sc_eq, Sc_eq]
  have hr : (x.1 : ℝ) * ((2 : ℝ) ^ x.2 * (denW a : ℝ) * (denW b : ℝ) * (DnN : ℝ) ^ max a.length b.length) =
      (D0 : ℝ) * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hval
    push_cast at this
    exact this
  have hDq : Dq = (DnN : ℝ) := by simp only [Dq, DnN]; push_cast; ring
  rw [hDq]
  have h1 : (D0 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (denW a : ℝ) ≠ 0 := by exact_mod_cast (denW_pos a).ne'
  have h3 : (denW b : ℝ) ≠ 0 := by exact_mod_cast (denW_pos b).ne'
  have h4 : (DnN : ℝ) ≠ 0 := by simp [DnN]
  unfold ev
  rw [div_eq_div_iff h1 (pow_ne_zero _ h4)]
  field_simp
  linear_combination hr
theorem chkRow_sound (a : List ℕ) : ∀ (Ws : List (List ℕ)) (row : List (ℤ × ℕ)), chkRow a Ws row = true →
    ∀ k, k < Ws.length → isJ a = true → isJ (Ws.getD k []) = true →
      ev (row.getD k (0, 0)) oDen = pairing (wkern a) (wkern (Ws.getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro row _ k hk; simp at hk
  | cons b Ws ih =>
    intro row h k hk hJa hJb
    cases row with
    | nil => exact absurd h (by simp [chkRow])
    | cons x row =>
      have h' : ((!(isJ a && isJ b) || chkPair a b x oDen) && chkRow a Ws row) = true := h
      rw [Bool.and_eq_true] at h'
      cases k with
      | zero =>
        simp only [List.getD_cons_zero] at hJb ⊢
        have := h'.1
        rw [hJa, hJb] at this
        exact chkPair_sound (by simp [oDen]) (by simpa using this)
      | succ k =>
        simp only [List.getD_cons_succ] at hJb ⊢
        exact ih row h'.2 k (by simp at hk; omega) hJa hJb
theorem chkO_sound : ∀ (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), chkO Ws rows = true →
    ∀ i, i < Ws.length → ∀ k, k < (Ws.drop i).length → isJ (Ws.getD i []) = true →
      isJ ((Ws.drop i).getD k []) = true →
      ev ((rows.getD i []).getD k (0, 0)) oDen = pairing (wkern (Ws.getD i [])) (wkern ((Ws.drop i).getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro rows _ i hi; simp at hi
  | cons a Ws ih =>
    intro rows h i hi k hk hJa hJb
    cases rows with
    | nil => exact absurd h (by simp [chkO])
    | cons row rows =>
      have h' : (chkRow a (a :: Ws) row && chkO Ws rows) = true := h
      rw [Bool.and_eq_true] at h'
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.drop_zero] at hJa hJb hk ⊢
        exact chkRow_sound a (a :: Ws) row h'.1 k hk hJa hJb
      | succ i =>
        simp only [List.getD_cons_succ, List.drop_succ_cons] at hJa hJb hk ⊢
        exact ih rows h'.2 i (by simp at hi; omega) k hk hJa hJb
theorem chkN_sound : ∀ (l : List (List ℕ × List ℕ × (ℤ × ℕ))), chkN l = true →
    ∀ x ∈ l, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1) := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    have h' : (chkPair y.1 y.2.1 y.2.2 nDen && chkN l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact chkPair_sound (by simp [nDen]) h'.1
    · exact ih h'.2 x hx
theorem getD_drop (l : List (List ℕ)) (i k : ℕ) : (l.drop i).getD k [] = l.getD (i + k) [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
end MJ
end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomJSChk
section Src_Distinct67_WPF_MomJSKerN
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.Raw.MJ
set_option maxRecDepth 100000 in
theorem chkN_ok : chkN nTab = true := by decide +kernel
end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerN
section Src_Distinct67_WPF_MomJSKerO
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.Raw.MJ
noncomputable def chkOSlice : ℕ → List (List ℕ) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | k + 1, a :: Ws', row :: rows' => chkRow a (a :: Ws') row && chkOSlice k Ws' rows'
theorem chkO_of_slice : ∀ (k : ℕ) (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))),
    chkOSlice k Ws rows = true → chkO (Ws.drop k) (rows.drop k) = true → chkO Ws rows = true
  | 0, Ws, rows, _, h2 => by simpa using h2
  | k + 1, [], _, h1, _ => by simp [chkOSlice] at h1
  | k + 1, _ :: _, [], h1, _ => by simp [chkOSlice] at h1
  | k + 1, a :: Ws', row :: rows', h1, h2 => by
    simp only [chkOSlice, Bool.and_eq_true] at h1
    simp only [chkO, Bool.and_eq_true]
    exact ⟨h1.1, chkO_of_slice k Ws' rows' h1.2 h2⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
private theorem chkO_s0 : chkOSlice 8 (rawW.drop 0) (oTab.drop 0) = true := by decide +kernel
private theorem chkO_s1 : chkOSlice 8 (rawW.drop 8) (oTab.drop 8) = true := by decide +kernel
private theorem chkO_s2 : chkOSlice 8 (rawW.drop 16) (oTab.drop 16) = true := by decide +kernel
private theorem chkO_s3 : chkOSlice 8 (rawW.drop 24) (oTab.drop 24) = true := by decide +kernel
private theorem chkO_s4 : chkOSlice 8 (rawW.drop 32) (oTab.drop 32) = true := by decide +kernel
private theorem chkO_s5 : chkOSlice 8 (rawW.drop 40) (oTab.drop 40) = true := by decide +kernel
private theorem chkO_s6 : chkOSlice 8 (rawW.drop 48) (oTab.drop 48) = true := by decide +kernel
private theorem chkO_s7 : chkOSlice 8 (rawW.drop 56) (oTab.drop 56) = true := by decide +kernel
private theorem chkO_s8 : chkOSlice 8 (rawW.drop 64) (oTab.drop 64) = true := by decide +kernel
private theorem chkO_s9 : chkOSlice 8 (rawW.drop 72) (oTab.drop 72) = true := by decide +kernel
private theorem chkO_s10 : chkOSlice 8 (rawW.drop 80) (oTab.drop 80) = true := by decide +kernel
private theorem chkO_s11 : chkOSlice 8 (rawW.drop 88) (oTab.drop 88) = true := by decide +kernel
private theorem chkO_s12 : chkOSlice 8 (rawW.drop 96) (oTab.drop 96) = true := by decide +kernel
private theorem chkO_s13 : chkOSlice 8 (rawW.drop 104) (oTab.drop 104) = true := by decide +kernel
private theorem chkO_s14 : chkOSlice 8 (rawW.drop 112) (oTab.drop 112) = true := by decide +kernel
private theorem chkO_s15 : chkOSlice 8 (rawW.drop 120) (oTab.drop 120) = true := by decide +kernel
private theorem chkO_s16 : chkOSlice 8 (rawW.drop 128) (oTab.drop 128) = true := by decide +kernel
private theorem chkO_s17 : chkOSlice 8 (rawW.drop 136) (oTab.drop 136) = true := by decide +kernel
private theorem chkO_s18 : chkOSlice 8 (rawW.drop 144) (oTab.drop 144) = true := by decide +kernel
private theorem chkO_s19 : chkOSlice 8 (rawW.drop 152) (oTab.drop 152) = true := by decide +kernel
private theorem chkO_s20 : chkOSlice 8 (rawW.drop 160) (oTab.drop 160) = true := by decide +kernel
private theorem chkO_s21 : chkOSlice 8 (rawW.drop 168) (oTab.drop 168) = true := by decide +kernel
private theorem chkO_s22 : chkOSlice 8 (rawW.drop 176) (oTab.drop 176) = true := by decide +kernel
private theorem chkO_s23 : chkOSlice 8 (rawW.drop 184) (oTab.drop 184) = true := by decide +kernel
private theorem chkO_s24 : chkOSlice 8 (rawW.drop 192) (oTab.drop 192) = true := by decide +kernel
private theorem chkO_s25 : chkOSlice 8 (rawW.drop 200) (oTab.drop 200) = true := by decide +kernel
private theorem chkO_s26 : chkOSlice 8 (rawW.drop 208) (oTab.drop 208) = true := by decide +kernel
private theorem chkO_s27 : chkOSlice 8 (rawW.drop 216) (oTab.drop 216) = true := by decide +kernel
private theorem chkO_s28 : chkO (rawW.drop 224) (oTab.drop 224) = true := by decide +kernel
theorem chkO_ok : chkO rawW oTab = true := by
  have h27 : chkO (rawW.drop 216) (oTab.drop 216) = true :=
    chkO_of_slice 8 _ _ chkO_s27 (by simpa [List.drop_drop] using chkO_s28)
  have h26 : chkO (rawW.drop 208) (oTab.drop 208) = true :=
    chkO_of_slice 8 _ _ chkO_s26 (by simpa [List.drop_drop] using h27)
  have h25 : chkO (rawW.drop 200) (oTab.drop 200) = true :=
    chkO_of_slice 8 _ _ chkO_s25 (by simpa [List.drop_drop] using h26)
  have h24 : chkO (rawW.drop 192) (oTab.drop 192) = true :=
    chkO_of_slice 8 _ _ chkO_s24 (by simpa [List.drop_drop] using h25)
  have h23 : chkO (rawW.drop 184) (oTab.drop 184) = true :=
    chkO_of_slice 8 _ _ chkO_s23 (by simpa [List.drop_drop] using h24)
  have h22 : chkO (rawW.drop 176) (oTab.drop 176) = true :=
    chkO_of_slice 8 _ _ chkO_s22 (by simpa [List.drop_drop] using h23)
  have h21 : chkO (rawW.drop 168) (oTab.drop 168) = true :=
    chkO_of_slice 8 _ _ chkO_s21 (by simpa [List.drop_drop] using h22)
  have h20 : chkO (rawW.drop 160) (oTab.drop 160) = true :=
    chkO_of_slice 8 _ _ chkO_s20 (by simpa [List.drop_drop] using h21)
  have h19 : chkO (rawW.drop 152) (oTab.drop 152) = true :=
    chkO_of_slice 8 _ _ chkO_s19 (by simpa [List.drop_drop] using h20)
  have h18 : chkO (rawW.drop 144) (oTab.drop 144) = true :=
    chkO_of_slice 8 _ _ chkO_s18 (by simpa [List.drop_drop] using h19)
  have h17 : chkO (rawW.drop 136) (oTab.drop 136) = true :=
    chkO_of_slice 8 _ _ chkO_s17 (by simpa [List.drop_drop] using h18)
  have h16 : chkO (rawW.drop 128) (oTab.drop 128) = true :=
    chkO_of_slice 8 _ _ chkO_s16 (by simpa [List.drop_drop] using h17)
  have h15 : chkO (rawW.drop 120) (oTab.drop 120) = true :=
    chkO_of_slice 8 _ _ chkO_s15 (by simpa [List.drop_drop] using h16)
  have h14 : chkO (rawW.drop 112) (oTab.drop 112) = true :=
    chkO_of_slice 8 _ _ chkO_s14 (by simpa [List.drop_drop] using h15)
  have h13 : chkO (rawW.drop 104) (oTab.drop 104) = true :=
    chkO_of_slice 8 _ _ chkO_s13 (by simpa [List.drop_drop] using h14)
  have h12 : chkO (rawW.drop 96) (oTab.drop 96) = true :=
    chkO_of_slice 8 _ _ chkO_s12 (by simpa [List.drop_drop] using h13)
  have h11 : chkO (rawW.drop 88) (oTab.drop 88) = true :=
    chkO_of_slice 8 _ _ chkO_s11 (by simpa [List.drop_drop] using h12)
  have h10 : chkO (rawW.drop 80) (oTab.drop 80) = true :=
    chkO_of_slice 8 _ _ chkO_s10 (by simpa [List.drop_drop] using h11)
  have h9 : chkO (rawW.drop 72) (oTab.drop 72) = true :=
    chkO_of_slice 8 _ _ chkO_s9 (by simpa [List.drop_drop] using h10)
  have h8 : chkO (rawW.drop 64) (oTab.drop 64) = true :=
    chkO_of_slice 8 _ _ chkO_s8 (by simpa [List.drop_drop] using h9)
  have h7 : chkO (rawW.drop 56) (oTab.drop 56) = true :=
    chkO_of_slice 8 _ _ chkO_s7 (by simpa [List.drop_drop] using h8)
  have h6 : chkO (rawW.drop 48) (oTab.drop 48) = true :=
    chkO_of_slice 8 _ _ chkO_s6 (by simpa [List.drop_drop] using h7)
  have h5 : chkO (rawW.drop 40) (oTab.drop 40) = true :=
    chkO_of_slice 8 _ _ chkO_s5 (by simpa [List.drop_drop] using h6)
  have h4 : chkO (rawW.drop 32) (oTab.drop 32) = true :=
    chkO_of_slice 8 _ _ chkO_s4 (by simpa [List.drop_drop] using h5)
  have h3 : chkO (rawW.drop 24) (oTab.drop 24) = true :=
    chkO_of_slice 8 _ _ chkO_s3 (by simpa [List.drop_drop] using h4)
  have h2 : chkO (rawW.drop 16) (oTab.drop 16) = true :=
    chkO_of_slice 8 _ _ chkO_s2 (by simpa [List.drop_drop] using h3)
  have h1 : chkO (rawW.drop 8) (oTab.drop 8) = true :=
    chkO_of_slice 8 _ _ chkO_s1 (by simpa [List.drop_drop] using h2)
  exact chkO_of_slice 8 _ _ chkO_s0 (by simpa [List.drop_drop] using h1)
end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerO
section Src_Distinct67_WPF_MomJSound
namespace Distinct67.WPF.Raw
theorem MJ.rawW_len : rawW.length = 227 := by decide +kernel
theorem jj_slice : PairSlice fun a b => isJ a = true ∧ isJ b = true := by
  intro i j hij hj hJ
  obtain ⟨hJa, hJb⟩ := hJ
  have hi : i < rawW.length := by rw [MJ.rawW_len]; omega
  have hk : j - i < (rawW.drop i).length := by rw [List.length_drop, MJ.rawW_len]; omega
  have hgd : (rawW.drop i).getD (j - i) [] = rawW.getD j [] := by
    rw [MJ.getD_drop]
    congr 1
    omega
  have h := MJ.chkO_sound rawW oTab MJ.chkO_ok i hi (j - i) hk hJa (by rw [hgd]; exact hJb)
  rw [hgd] at h
  exact h
theorem norm_ok : NormOK := MJ.chkN_sound nTab MJ.chkN_ok
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomJSound
