/- Extension of the Mertens argument in the STVA217 proof by
   Kristian Muri Knausgård. The new functional is dimensionless, with a
   positive prime mark, the forward-prime correction and up to three
   additional coordinates. See NOTICE. SPDX-License-Identifier: Apache-2.0 -/
import MixedSpec

noncomputable section
namespace Mixed979.Mertens
open MeasureTheory Filter Topology
open scoped BigOperators Real
open Distinct67 Distinct67.WPD Distinct67.WPD.MMAux Distinct67.WPB.MB
open Distinct67.MarkedMixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


def weight (b : ℕ) (x y : ℝ) : ℝ := if b = 0 then 1 else x+y

def region (r : ℕ) (u v V U : ℝ) : ℝ :=
  row2 u v r + if r = 0 then -u^3 + 2*u*V - U else 0

def psi₂ (r : ℕ) {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) (v : ℝ) : ℝ :=
  region r (∑ i ∈ Sᶜ, u i) v (∑ i ∈ Sᶜ, u i ^ 2) (∑ i ∈ Sᶜ, u i ^ 3)

def Hr (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (weight b (∑ i ∈ S, u i ^ b) (∑ j : Fin r, v j ^ b) *
      Pc P θ (∑ i ∈ S, u i + ∑ j : Fin r, v j) * psi₂ r S u (∑ j : Fin r, v j))

def Gr (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (x : Fin (d + r) → ℝ) : ℝ :=
  K (fun i => x (Fin.castAdd r i)) * (∏ j : Fin r, ind (x (Fin.natAdd d j))) *
    Hr P b θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))
def Jr (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∫ v : Fin r → ℝ, (∏ j, ind (v j)) * Hr P b θ r u v
theorem molCoef₂_supp {P : Polynomial ℝ} {b : ℕ} {θ T R : ℝ} (hT : 1 < T) (hθR : θ ≤ R) {k : ℕ}
    (hk : molCoef₂ P b θ T k ≠ 0) : 1 ≤ k ∧ k ≤ ⌊T ^ R⌋₊ ∧ Squarefree k := by
  have h1 : (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) ≠ 0 := left_ne_zero_of_mul hk
  have hμ : ArithmeticFunction.moebius k ≠ 0 := by
    intro h; apply h1; simp [h]
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hPt : Ptilde P θ (un T k) ≠ 0 := right_ne_zero_of_mul h1
  have hu : un T k ≤ θ := by
    by_contra h
    apply hPt
    simp only [Ptilde]
    exact ite_eq_right_iff.mpr fun h' => absurd h'.2 h
  exact ⟨hk1, le_floor_of_un_le hT hk1 hu hθR, hsq⟩

def cexp₂ (T : ℝ) (H Z : ℕ) : ℝ :=
  let u := un T Z
  let v := un T H
  let V := ∑ p ∈ Z.primeFactors, (un T p)^2
  let U := ∑ p ∈ Z.primeFactors, (un T p)^3
  (ArithmeticFunction.moebius H : ℝ) *
    (∏ p ∈ H.primeFactors, un T p / ((p:ℝ)-1)) *
    (row2 u v H.primeFactors.card + (if H = 1 then -u^3 + 2*u*V - U else 0))

theorem ckn₂_mul (T : ℝ) {g k' m : ℕ} (hg : 0 < g) (hcop : Nat.Coprime k' m) :
    ckn₂ T (g * k') (g * m) = cexp₂ T k' m := by
  change cexp₂ T ((g*k')/Nat.gcd (g*k') (g*m)) ((g*m)/Nat.gcd (g*k') (g*m)) = _
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hg,
    Nat.mul_div_cancel_left _ hg]

theorem cexp₂_support {T : ℝ} {k' m : ℕ} (h : cexp₂ T k' m ≠ 0) :
    k'.primeFactors.card < 4 := by
  by_contra hh
  have hn : k' ≠ 1 := by intro h'; subst k'; simp at hh
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
  rw [Nat.add_comm] at ha
  simp [cexp₂, hn, ha, row2] at h

theorem factors_of_prod {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) (S : Finset (Fin d)) :
    (∏ i ∈ S, p i).primeFactors = S.image p := by
  have hS0 : ∏ i ∈ S, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpr i).ne_zero
  ext ℓ
  simp only [Nat.mem_primeFactors, Finset.mem_image]
  constructor
  · rintro ⟨hℓ, hdvd, _⟩
    obtain ⟨i, hi, hidvd⟩ := (hℓ.prime.dvd_finsetProd_iff _).mp hdvd
    exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hℓ (hpr i)).mp hidvd).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hpr i, Finset.dvd_prod_of_mem p hi, hS0⟩

theorem cexp₂_eval (T : ℝ) {d r : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime)
    (S : Finset (Fin d)) :
    (-1 : ℝ) ^ r * cexp₂ T (∏ j, q j) (∏ i ∈ Sᶜ, p i) =
      (Real.log T)⁻¹ ^ r * (∏ j, c2 (q j)) * psi₂ r S (fun i => un T (p i)) (∑ j, un T (q j)) := by
  have hμ := moebius_prod_tuple hq hqr Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hμ
  have hcard := card_primeFactors_prod_tuple hq hqr
  have hone : (∏ j, q j) = 1 ↔ r = 0 := by
    constructor
    · intro he
      simpa [he] using hcard.symm
    · rintro rfl
      simp
  have hweight : (∏ ℓ ∈ (∏ j, q j).primeFactors, un T ℓ / ((ℓ:ℝ)-1)) =
      (Real.log T)⁻¹ ^ r * (∏ j, c2 (q j)) := by
    rw [primeFactors_prod_tuple hq hqr, Finset.prod_image (fun a _ b _ h => hq h)]
    have he : (Real.log T)⁻¹ ^ r = ∏ _ : Fin r, (Real.log T)⁻¹ := by simp
    rw [he, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold un c2
    ring
  have hsg : (-1:ℝ)^r * (-1:ℝ)^r = 1 := by rw [← mul_pow]; norm_num
  have hZ := un_prod (T := T) Sᶜ (show ∀ i ∈ Sᶜ, p i ≠ 0 from fun i _ => (hpr i).ne_zero)
  have hH := un_prod (T := T) Finset.univ (show ∀ i ∈ Finset.univ, q i ≠ 0 from fun i _ => (hqr i).ne_zero)
  simp only [cexp₂, hμ, hweight, hcard, hone, hZ, hH, factors_of_prod hpr,
    Finset.sum_image (fun a _ b _ h => hp h), psi₂, region]
  rw [← mul_assoc, ← mul_assoc, hsg, one_mul]

theorem sum_coprime_split4 {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) (N : ℕ) (Y : ℝ) (hNY : N ≤ ⌊Y⌋₊)
    (f : ℕ → ℝ)
    (hf : ∀ k, Nat.Coprime k (∏ i, p i) → f k ≠ 0 → k ≤ N ∧ Squarefree k ∧ k.primeFactors.card < 4) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k (∏ i, p i)), f k =
      ∑ r ∈ Finset.range 4, ((r.factorial : ℝ))⁻¹ *
        ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j), f (∏ j, q j) := by
  classical
  set F : ℕ → ℝ := fun k => if Nat.Coprime k (∏ i, p i) then f k else 0 with hF
  have hFf : ∀ k, F k ≠ 0 → Nat.Coprime k (∏ i, p i) ∧ f k ≠ 0 := by
    intro k hk
    by_cases hc : Nat.Coprime k (∏ i, p i)
    · refine ⟨hc, fun h => hk ?_⟩
      simp only [hF, h, ite_self]
    · exact absurd (by simp only [hF, hc, if_false]) hk
  rw [Finset.sum_filter]
  show ∑ k ∈ Finset.Icc 1 N, F k = _
  rw [sum_split_card (Finset.Icc 1 N) F 4 (fun k _ hk => (hf k (hFf k hk).1 (hFf k hk).2).2.2)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors.card = r), F k =
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k.primeFactors.card = r), F k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : F k = 0
    · simp [hk]
    · have hsq := (hf k (hFf k hk).1 (hFf k hk).2).2.1
      simp [hsq]
  have e2 := sum_dpt_prod r N Y hNY F (fun q _ hne => (hf _ (hFf _ hne).1 (hFf _ hne).2).1)
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [e1, eq_inv_mul_iff_mul_eq₀ hfac, ← e2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq).1 j).2
  by_cases h : ∀ i j, p i ≠ q j
  · rw [if_pos h]
    simp only [hF, if_pos ((coprime_tuple_iff hpr hqr).mpr h)]
  · rw [if_neg h]
    simp only [hF]
    rw [if_neg (fun hc => h ((coprime_tuple_iff hpr hqr).mp hc))]
theorem term_eval_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {T : ℝ} (hT : 1 < T) {r : ℕ} (hr : r < 4)
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ((molCoef₂ P b θ T ((∏ i ∈ S, p i) * ∏ j, q j) *
        ckn₂ T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i))) =
    (Real.log T)⁻¹ ^ (d + r) * ((∏ i, lam (p i)) * ∏ j, c2 (q j)) *
      (K (fun i => un T (p i)) * ((-1 : ℝ) ^ S.card *

        (weight b (∑ i ∈ S, un T (p i) ^ b) (∑ j : Fin r, un T (q j) ^ b) *
          Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          psi₂ r S (fun i => un T (p i)) (∑ j, un T (q j))))) := by
  have h1 : Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) := by
    have hL : 0 < Real.log T := Real.log_pos hT
    have hP0 : ∏ i, (p i : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hpr i).ne_zero
    rw [kernCoef_tuple K hKs T hp hpr, prod_un_eq, Nat.cast_prod]
    simp only [lam, Finset.prod_div_distrib]
    field_simp
  have hqp : Nat.Coprime (∏ j, q j) (∏ i, p i) := (coprime_tuple_iff hpr hqr).mpr hpq
  have hcopS : Nat.Coprime (∏ i ∈ S, p i) (∏ j, q j) :=
    (hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S))).symm
  have hS0 : ∀ i ∈ S, p i ≠ 0 := fun i _ => (hpr i).ne_zero
  have hq0 : ∀ j ∈ (Finset.univ : Finset (Fin r)), q j ≠ 0 := fun j _ => (hqr j).ne_zero
  have hun : un T ((∏ i ∈ S, p i) * ∏ j, q j) = ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) := by
    rw [un_mul (Finset.prod_ne_zero_iff.mpr hS0) (Finset.prod_ne_zero_iff.mpr hq0), un_prod S hS0,
      un_prod Finset.univ hq0]
  have hnn : 0 ≤ ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) :=
    add_nonneg (Finset.sum_nonneg fun i _ => un_nonneg hT (hpr i).one_lt.le)
      (Finset.sum_nonneg fun j _ => un_nonneg hT (hqr j).one_lt.le)

  have hmark := sum_kappa_prod_tuple (Polynomial.X ^ b) T hp hpr hq hqr hpq S
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hmark
  have h2 : molCoef₂ P b θ T ((∏ i ∈ S, p i) * ∏ j, q j) =
      ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ r) * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
        weight b (∑ i ∈ S, un T (p i) ^ b) (∑ j : Fin r, un T (q j) ^ b) := by
    rw [molCoef₂, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopS, hun,
      Pc_eq hP hθ hnn, hmark, weight]
    push_cast
    rw [moebius_prod_tuple hp hpr S]
    have := moebius_prod_tuple hq hqr Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
  have hcop' : Nat.Coprime (∏ j, q j) (∏ i ∈ Sᶜ, p i) :=
    hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ))
  have h3 : ckn₂ T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i) = cexp₂ T (∏ j, q j) (∏ i ∈ Sᶜ, p i) := by
    rw [← Finset.prod_mul_prod_compl S p]
    exact ckn₂_mul T (Finset.prod_pos fun i _ => (hpr i).pos) hcop'

  have h4 := cexp₂_eval T hp hpr hq hqr S
  rw [h1, h2, h3, pow_add]
  linear_combination ((Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
    (-1 : ℝ)^S.card * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
      weight b (∑ i ∈ S, un T (p i)^b) (∑ j, un T (q j)^b)) * h4

theorem Gr_append {P : Polynomial ℝ} {b : ℕ} {θ : ℝ} {d : ℕ} (K : (Fin d → ℝ) → ℝ) {r : ℕ} {T : ℝ} (hT : 1 < T)
    (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    Gr P b θ K r (fun i => un T (Fin.append p q i)) =
      K (fun i => un T (p i)) * Hr P b θ r (fun i => un T (p i)) (fun j => un T (q j)) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  rw [Finset.prod_eq_one (fun j _ => ind_of_nonneg (un_nonneg hT (hqr j).one_lt.le)), mul_one]
theorem inner_eq_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R : ℝ} (hθR : θ ≤ R) {T : ℝ} (hT : 1 < T)
    {p : Fin d → ℕ} (hpd : p ∈ distinctPrimeTuples d (T ^ R)) :
    Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ∑ k ∈ Finset.Icc 1 ⌊T ^ R⌋₊, (molCoef₂ P b θ T k * ckn₂ T k (∏ i, p i)) =
    ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ *
      ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P b θ K r (fun i => un T (Fin.append p q i))) := by
  classical
  have hp : Function.Injective p := (mem_dpt.mp hpd).2
  have hpr : ∀ i, (p i).Prime := fun i => ((mem_dpt.mp hpd).1 i).2
  set N := ⌊T ^ R⌋₊
  set f : ℕ → ℝ := fun k => (molCoef₂ P b θ T k * ckn₂ T k (∏ i, p i)) with hfdef
  have hfmol : ∀ k, f k ≠ 0 → molCoef₂ P b θ T k ≠ 0 := fun k hk h => hk (by simp [hfdef, h])
  have hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k := fun k hk => molCoef₂_supp hT hθR (hfmol k hk)
  have hfS : ∀ S : Finset (Fin d), ∀ k', Nat.Coprime k' (∏ i, p i) → f ((∏ i ∈ S, p i) * k') ≠ 0 →
      k' ≤ N ∧ Squarefree k' ∧ k'.primeFactors.card < 4 := by
    intro S k' hk' hne
    obtain ⟨_, h2, h3⟩ := hf _ hne
    have hg : 0 < ∏ i ∈ S, p i := Finset.prod_pos fun i _ => (hpr i).pos
    have hc : ckn₂ T ((∏ i ∈ S, p i) * k') (∏ i, p i) ≠ 0 := fun h => hne (by simp [hfdef, h])
    rw [← Finset.prod_mul_prod_compl S p,
      ckn₂_mul T hg (hk'.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ)))]
      at hc
    exact ⟨(Nat.le_mul_of_pos_left k' hg).trans h2, h3.squarefree_of_dvd (Dvd.intro_left _ rfl),
      cexp₂_support hc⟩
  have key : ∀ r ∈ Finset.range 4, ∀ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
      ∑ S : Finset (Fin d), Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * f ((∏ i ∈ S, p i) * ∏ j, q j) =
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P b θ K r (fun i => un T (Fin.append p q i))) := by
    intro r hr q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqi : Function.Injective q := (mem_dpt.mp hq1).2
    have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq1).1 j).2
    have hr3 : r < 4 := Finset.mem_range.mp hr
    simp only [hfdef]
    rw [Finset.sum_congr rfl fun S _ => term_eval_second hP hθ hKs hT hr3 hp hpr hqi hqr hq2 S,
      ← Finset.mul_sum, Gr_append K hT p hqr, weight_append p hqr]
    simp only [← Finset.mul_sum, Hr]
    ring
  calc Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, f k
      = Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ S : Finset (Fin d),
          ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ *
            ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        rw [sum_gcd_split p hp hpr N f hf]
        congr 1
        exact Finset.sum_congr rfl fun S _ =>
          sum_coprime_split4 hpr N (T ^ R) le_rfl (fun k' => f ((∏ i ∈ S, p i) * k')) (hfS S)
    _ = ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ *
          ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
            ∑ S : Finset (Fin d), Distinct67.WPD.kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1
        exact Finset.sum_congr rfl fun q hq => key r hr q hq
theorem MM_eq_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hθR : θ ≤ R) (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) :
    MM₂ T (molCoef₂ P b θ T) (Distinct67.WPD.kernCoef d K T) =
      (d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 4, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
          (∏ i, (lam (w i) + dl d i (w i))) * Gr P b θ K r (fun i => un T (w i))) := by
  classical
  set N := ⌊T ^ R⌋₊
  set x := molCoef₂ P b θ T
  set a := Distinct67.WPD.kernCoef d K T
  have hxs : ∀ k, x k ≠ 0 → k ∈ Finset.Icc 1 N := fun k hk => by
    obtain ⟨h1, h2, -⟩ := molCoef₂_supp hT hθR hk
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have has : ∀ n, a n ≠ 0 → (1 ≤ n ∧ n ≤ N) ∧ Squarefree n ∧ n.primeFactors.card = d :=
    fun n hn => kernCoef_supp hR₀ hdR hT hn
  have h1 : MM₂ T x a = ∑ n ∈ Finset.Icc 1 N, a n / n *
      ∑ k ∈ Finset.Icc 1 N, (x k * ckn₂ T k n) := by
    have hin : ∀ k, ∑' n : ℕ, x k * a n / n * ckn₂ T k n =
        ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn₂ T k n := by
      intro k
      refine tsum_eq_sum fun n hn => ?_
      have : a n = 0 := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr (has n h).1)
      simp [this]
    have hout : ∑' k : ℕ, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn₂ T k n =
        ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn₂ T k n := by
      refine tsum_eq_sum fun k hk => ?_
      have : x k = 0 := by
        by_contra h
        exact hk (hxs k h)
      simp [this]
    rw [MM₂]
    simp_rw [hin]
    rw [hout]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  set Φ : ℕ → ℝ := fun n => a n / n * ∑ k ∈ Finset.Icc 1 N, (x k * ckn₂ T k n) with hΦ
  have hΦa : ∀ n, Φ n ≠ 0 → a n ≠ 0 := fun n hn h => hn (by simp [hΦ, h])
  have h2 : ∑ n ∈ Finset.Icc 1 N, Φ n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors.card = d), Φ n :=
    (Finset.sum_filter_of_ne fun n _ hn => (has n (hΦa n hn)).2).symm
  have h3 := sum_dpt_prod d N (T ^ R) le_rfl Φ (fun p _ hne => (has _ (hΦa _ hne)).1.2)
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : MM₂ T x a = (d.factorial : ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples d (T ^ R), Φ (∏ i, p i) := by
    rw [h1, h3, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact h2
  rw [h4]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => inner_eq_second hP hθ hKs hθR hT hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_dpt_append d r (T ^ R)]
  simp only [Finset.mul_sum]
theorem Hr_continuous (P : Polynomial ℝ) (b : ℕ) (θ : ℝ) (r : ℕ) {d : ℕ} :
    Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => Hr P b θ r y.1 y.2) := by
  unfold Hr
  have hκc : Continuous (fun t : ℝ => t ^ b) := continuous_id.pow b
  have hPc0 : Continuous (Pc P θ) := Pc_continuous P θ
  refine continuous_finsetSum _ fun S _ => ?_
  have hκ1 : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ i ∈ S, (y.1 i)^b) :=
    continuous_finsetSum _ fun i _ => hκc.comp ((continuous_apply i).comp continuous_fst)
  have hκ2 : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ j : Fin r, (y.2 j)^b) :=
    continuous_finsetSum _ fun j _ => hκc.comp ((continuous_apply j).comp continuous_snd)
  have hsumu : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ i ∈ S, y.1 i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
  have hsumv : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ j : Fin r, y.2 j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd
  have hPc : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) =>
      Pc P θ (∑ i ∈ S, y.1 i + ∑ j : Fin r, y.2 j)) :=
    hPc0.comp (hsumu.add hsumv)
  have hpsi : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => psi₂ r S y.1 (∑ j : Fin r, y.2 j)) := by

    rcases r with _ | _ | _ | _ | r <;> norm_num [psi₂, region, row2] <;> fun_prop
  unfold weight
  split_ifs
  · exact continuous_const.mul ((continuous_const.mul hPc).mul hpsi)
  · exact continuous_const.mul (((hκ1.add hκ2).mul hPc).mul hpsi)
theorem Hr_eq_zero {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (r : ℕ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) {v : Fin r → ℝ} (hs : θ ≤ ∑ j, v j) : Hr P b θ r u v = 0 := by
  unfold Hr
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Pc_eq_zero hP hθ (by linarith), mul_zero, zero_mul, mul_zero]
theorem Gr_supp {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀) (r : ℕ)
    (x : Fin (d + r) → ℝ) (hx : Gr P b θ K r x ≠ 0) : ∀ i, 0 ≤ x i ∧ x i ≤ max R₀ θ := by
  unfold Gr at hx
  have hK : K (fun i => x (Fin.castAdd r i)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hI : ∏ j : Fin r, ind (x (Fin.natAdd d j)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hH : Hr P b θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j)) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hu := hR₀ _ hK
  have hv : ∀ j, 0 ≤ x (Fin.natAdd d j) := by
    intro j
    by_contra h
    exact hI (Finset.prod_eq_zero (Finset.mem_univ j) (ind_of_neg (not_le.mp h)))
  have hs : ∑ j : Fin r, x (Fin.natAdd d j) < θ := by
    by_contra h
    exact hH (Hr_eq_zero hP hθ r (fun i => (hu i).1) (not_lt.mp h))
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨(hu i).1, (hu i).2.trans (le_max_left _ _)⟩
  | right j =>
    refine ⟨hv j, ?_⟩
    have := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j)
    exact (this.trans hs.le).trans (le_max_right _ _)
theorem Gr_regular {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) : FnRegular (Gr P b θ K r) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hproj1 : Continuous (fun x : Fin (d + r) → ℝ => fun i => x (Fin.castAdd r i)) :=
    continuous_pi fun i => continuous_apply _
  have hproj2 : Continuous (fun x : Fin (d + r) → ℝ => fun j => x (Fin.natAdd d j)) :=
    continuous_pi fun j => continuous_apply _
  have hAm : Measurable (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) :=
    (hK.meas.comp hproj1.measurable).mul
      (Finset.measurable_prod _ fun j _ => ind_measurable.comp (measurable_pi_apply _))
  have hA : ∀ x : Fin (d + r) → ℝ,
      |K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))| ≤ CK := by
    intro x
    rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ j : Fin r, |ind (x (Fin.natAdd d j))| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    calc |K (fun i => x (Fin.castAdd r i))| * ∏ j : Fin r, |ind (x (Fin.natAdd d j))|
        ≤ CK * 1 := mul_le_mul (hCK _) h1 (Finset.prod_nonneg fun j _ => abs_nonneg _)
          ((abs_nonneg _).trans (hCK 0))
      _ = CK := mul_one _
  have hAc : ∀ᵐ x ∂(volume : Measure (Fin (d + r) → ℝ)), ContinuousAt (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) x := by
    filter_upwards [ae_castAdd_of_ae (r := r) hK.ae_cont,
      ae_all_iff.mpr (fun j : Fin r => ae_coord_ne_zero (Fin.natAdd d j))] with x hx1 hx2
    refine (hx1.comp hproj1.continuousAt).mul ?_
    exact tendsto_finsetProd (f := fun j (y : Fin (d + r) → ℝ) => ind (y (Fin.natAdd d j)))
      (a := fun j => ind (x (Fin.natAdd d j))) Finset.univ fun j _ =>
      ContinuousAt.comp (f := fun y : Fin (d + r) → ℝ => y (Fin.natAdd d j)) (g := ind)
        (ind_continuousAt (hx2 j)) (continuous_apply _).continuousAt
  have hB : Continuous (fun x : Fin (d + r) → ℝ =>
      Hr P b θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))) :=
    (Hr_continuous P b θ r).comp (hproj1.prodMk hproj2)
  have hGr : Gr P b θ K r = fun x => (K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) *
      Hr P b θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j)) := rfl
  have hs := Gr_supp (b := b) hP hθ hR₀ r
  rw [hGr] at hs ⊢
  exact fnRegular_of_mul hAm hA hAc hB hs
theorem part_tendsto_second {P : Polynomial ℝ} {b : ℕ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀)
    (hθR : θ ≤ R) (hR₀R : R₀ ≤ R) (r : ℕ) :
    Tendsto (fun T => (Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
        (∏ i, (lam (w i) + dl d i (w i))) * Gr P b θ K r (fun i => un T (w i))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P b θ K r x)) := by
  have hG := Gr_regular (b := b) hP hθ hK r
  have hM := mertens_all (d + r) (Gr P b θ K r) hG R
    (fun x hx i => (Gr_supp hP hθ hR₀ r x hx i).2.trans (max_le hR₀R hθR))
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto (d + r) (fun i q => dl d i q) (fun i N => sum_dl_le d i N) (Gr P b θ K r) hC
    (R := R) (by linarith)
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [lam]
  ring

end Mixed979.Mertens
end
