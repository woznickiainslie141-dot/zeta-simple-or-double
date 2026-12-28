/-
SPDX-License-Identifier: Apache-2.0
A finite-difference calculation for the Ramanujan mean.
All local corrections from repeated prime powers occur on the one-prime row.
-/
import MixedPrincipal
import MixedSpec

noncomputable section
open LowBand BHB BHB.Red Distinct67 Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Mixed979.Principal
set_option maxHeartbeats 900000

def logprod (K : ℕ) := ∏ p ∈ K.primeFactors, Real.log p
def size (K : ℕ) := K.primeFactors.card
def ratio (K : ℕ) := (K:ℝ)/((K:ℝ)-1)

theorem log_sum {K : ℕ} (hs : Squarefree K) :
    ∑ p ∈ K.primeFactors, Real.log p = Real.log K := by
  rw [← PerKAux.log_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hs]

theorem empty_of_size_zero {K : ℕ} (hs : Squarefree K) (h0 : size K = 0) : K = 1 := by
  have h := Nat.prod_primeFactors_of_squarefree hs
  rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at h
  exact h.symm

theorem prime_of_size_one {K : ℕ} (hs : Squarefree K) (h1 : size K = 1) : K.Prime := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h1
  have h := Nat.prod_primeFactors_of_squarefree hs
  rw [hp,Finset.prod_singleton] at h
  exact Nat.prime_of_mem_primeFactors (show K ∈ K.primeFactors by simp [hp,h])

theorem sign_sq (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem unsigned_delta (S : Finset ℕ) (P : ℝ → ℝ) (x e : ℝ)
    (h : delta S (fun j => -Real.log j) P x =
      (∏ j ∈ S, -Real.log j) * e) :
    (∑ s ∈ S.powerset, (-1:ℝ)^s.card * P (x - ∑ j ∈ s, Real.log j)) =
      (∏ j ∈ S, Real.log j) * e := by
  unfold delta at h
  simp only [Finset.sum_neg_distrib, ← sub_eq_add_neg, Finset.prod_neg] at h
  rw [mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero S.card (by norm_num : (-1:ℝ) ≠ 0)) h

theorem alternating {K : ℕ} (hs : Squarefree K)
    (P : ℝ → ℝ) (A f : ℕ → ℝ) (x c e : ℝ)
    (hp : delta K.primeFactors (fun j => -Real.log j) P x =
      (∏ j ∈ K.primeFactors, -Real.log j) * e)
    (hf : ∀ p : ℕ, f p = Real.log p * A p) :
    (∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K/d) : ℝ) *
      (P (x - Real.log d) + (∑ q ∈ d.primeFactors, f q) + c)) =
      (ArithmeticFunction.moebius K : ℝ) * logprod K *
        (e - (if size K = 1 then A K else 0) + (if size K = 0 then c else 0)) := by
  have he : (∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K/d) : ℝ) *
      (P (x - Real.log d) + (∑ q ∈ d.primeFactors, f q) + c)) =
      (ArithmeticFunction.moebius K : ℝ) *
      ∑ s ∈ K.primeFactors.powerset, (-1:ℝ)^s.card *
        (P (x - ∑ j ∈ s, Real.log j) + (∑ q ∈ s, f q) + c) := by
    have hdiv : (∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K/d) : ℝ) *
        (P (x - Real.log d) + (∑ q ∈ d.primeFactors, f q) + c)) =
        (ArithmeticFunction.moebius K : ℝ) *
        ∑ d ∈ K.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (P (x - Real.log d) + (∑ q ∈ d.primeFactors, f q) + c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [PerKAux.moebius_div hs (Nat.dvd_of_mem_divisors hd),mul_assoc]
    rw [hdiv,PerKAux.sum_divisors_sqfree hs]
    congr 1
    refine Finset.sum_congr rfl fun s hs' => ?_
    have hsK := Finset.mem_powerset.mp hs'
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsK hp)
    rw [PerKAux.moebius_prod hsK, PerKAux.log_prod_primes hpr,Nat.primeFactors_prod hpr]
  have hconst : (∑ s ∈ K.primeFactors.powerset, (-1:ℝ)^s.card*c) =
      logprod K * (if size K=0 then c else 0) := by
    rw [← Finset.sum_mul,signs]
    by_cases h0 : K.primeFactors = ∅
    · simp [logprod,size,h0]
    · simp [size,Finset.card_eq_zero,h0]
  have hlin : (∑ s ∈ K.primeFactors.powerset, (-1:ℝ)^s.card * ∑ q ∈ s, f q) =
      -(logprod K * (if size K=1 then A K else 0)) := by
    rw [additive_sum]
    by_cases h1 : size K = 1
    · have hp := prime_of_size_one hs h1
      simp [size,logprod,hp.primeFactors,hf K]
    · unfold size at h1
      simp [size,h1]
  rw [he]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [hlin,hconst,unsigned_delta _ _ _ _ hp]
  unfold logprod
  ring


def quad (β : Betas) (K : ℕ) (x d : ℝ) :=
  qdiff β.β₁ β.β₀ x (-Real.log K) (size K) -
    (if size K = 1 then Real.log K * ratio K else 0) +
    (if size K = 0 then (-d/2)*(x+β.βL) else 0)

def cube (a b c : ℝ) (K : ℕ) (x : ℝ) :=
  cdiff a b c x (-Real.log K) (size K) -
    (if size K = 1 then Real.log K ^ 2 * Valuation.offset K else 0)

theorem Gdiv_rows (β : Betas) {K : ℕ} (hs : Squarefree K) (Y d : ℝ) :
    Gdiv β K Y (-d/2) = (ArithmeticFunction.moebius K:ℝ) * logprod K *
      quad β K (Real.log Y) d := by
  have h := delta_quadratic K.primeFactors (fun p => -Real.log p) β.β₁ β.β₀ (Real.log Y)
  rw [Finset.sum_neg_distrib,log_sum hs] at h
  exact alternating hs (Qpoly β.β₀ β.β₁) (fun p => Real.log p * ratio p)
    (fun p => Real.log p ^ 2 * ((p:ℝ)/((p:ℝ)-1))) _ _ _ h (fun p => by unfold ratio; ring)

theorem G3_rows (a b c : ℝ) {K : ℕ} (hs : Squarefree K) (Y : ℝ) :
    G3 a b c K Y = (ArithmeticFunction.moebius K:ℝ) * logprod K *
      cube a b c K (Real.log Y) := by
  have h := delta_cubic K.primeFactors (fun p => -Real.log p) a b c (Real.log Y)
  rw [Finset.sum_neg_distrib,log_sum hs] at h
  have he := alternating hs (Smooth.cubic a b c)
    (fun p => Real.log p ^ 2 * Valuation.offset p)
    (fun p => Real.log p ^ 3 * Valuation.offset p) (Real.log Y) 0 _ h (fun p => by ring)
  have h0 : (if size K=0 then (0:ℝ) else 0) = 0 := by split <;> rfl
  rw [h0,add_zero] at he
  simpa only [G3,A3,cube,add_zero,size] using he

theorem correction_bounds {K : ℕ} (hp : K.Prime) :
    |Real.log K * (ratio K - 1)| ≤ 1 ∧
      |Real.log K ^ 2 * (Valuation.offset K - 1)| ≤ 12 * Real.log K := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hp.two_le
  have hk0 : (0:ℝ) < K := by linarith only [hk]
  have hk1 : 0 < (K:ℝ)-1 := by linarith only [hk]
  have hl := Real.log_le_sub_one_of_pos hk0
  have hn := Real.log_natCast_nonneg K
  constructor
  · have hr : ratio K - 1 = 1/((K:ℝ)-1) := by unfold ratio; field_simp; ring
    rw [hr,mul_one_div,abs_of_nonneg (by positivity)]
    exact (div_le_one hk1).mpr hl
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (Valuation.offset_error hp) (sq_nonneg _)).trans
    field_simp
    <;> nlinarith only [mul_le_mul_of_nonneg_left hl hn,hn]


def Aq (β : Betas) (ℓ : ℝ) := β.β₁-ℓ
def Bq (β : Betas) (ℓ : ℝ) := ℓ^2/2-β.β₁*ℓ+β.β₀
def Cq (β : Betas) (ℓ : ℝ) := β.βL-ℓ
def Ac (a ℓ : ℝ) := a-ℓ
def Bc (a b ℓ : ℝ) := ℓ^2-2*a*ℓ+b
def Cc (a b c ℓ : ℝ) := -ℓ^3/3 + a*ℓ^2-b*ℓ+c

def constant (β : Betas) (a b c ℓ : ℝ) :=
  3*|Ac a ℓ| + |Bc a b ℓ| + |Cc a b c ℓ| + 2*|Aq β ℓ| + 2*|Bq β ℓ| + |Cq β ℓ| + 14

theorem constant_nonneg (β : Betas) (a b c ℓ : ℝ) : 0 ≤ constant β a b c ℓ := by
  unfold constant; positivity

def diff (β : Betas) (a b c ℓ L u : ℝ) (K : ℕ) :=
  let v := Real.log K
  let x := L + v - u - ℓ
  L^(size K) * (cube a b c K x - 2*(v-u) * quad β K x (v-u)) +
    L^3 * row2 (u/L) (v/L) (size K) - (if size K=0 then L*u^2 else 0)

theorem diff_zero (β : Betas) (a b c ℓ : ℝ) {L u : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u)
    (huL : u ≤ L) :
    |diff β a b c ℓ L u 1| ≤ constant β a b c ℓ * L^2 := by
  have hL0 := zero_lt_one.trans_le hL
  have hU := sub_nonneg.mpr huL
  have hU' := sub_le_self L hu
  have he : diff β a b c ℓ L u 1 =
      Ac a ℓ * (L-u)^2 + Bc a b ℓ * (L-u) + Cc a b c ℓ +
      2*Aq β ℓ * (u*(L-u)) + 2*Bq β ℓ*u + Cq β ℓ*u^2 := by
    simp only [diff,cube,quad,Real.log_one,size,Nat.primeFactors_one,Finset.card_empty,
      qdiff,cdiff,row2,Ac,Bc,Cc,Aq,Bq,Cq]
    norm_num
    field_simp
    <;> ring
  have h1 : L ≤ L^2 := by rw [sq]; exact le_mul_of_one_le_right hL0.le hL
  have h2 : |L-u| ≤ L^2 := by rw [abs_of_nonneg hU]; exact hU'.trans h1
  have h3 : |(L-u)^2| ≤ L^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hU hU' _
  have h4 : |u*(L-u)| ≤ L^2 := by
    rw [abs_of_nonneg (mul_nonneg hu hU),sq]
    exact mul_le_mul huL hU' hU hL0.le
  have h5 : |u| ≤ L^2 := by rw [abs_of_nonneg hu]; exact huL.trans h1
  have h6 : |u^2| ≤ L^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hu huL _
  have h7 : |Cc a b c ℓ| ≤ |Cc a b c ℓ| * L^2 :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hL)
  rw [he]
  have ha : ∀ (x y : ℝ), |y| ≤ L^2 → |x*y| ≤ |x| * L^2 := by
    intro x y h
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hsum : ∀ (x y X Y : ℝ), |x| ≤ X → |y| ≤ Y → |x+y| ≤ X+Y :=
    fun x y _ _ hx hy => (abs_add_le x y).trans (add_le_add hx hy)
  apply (hsum _ _ _ _ (hsum _ _ _ _ (hsum _ _ _ _ (hsum _ _ _ _
    (hsum _ _ _ _ (ha _ _ h3) (ha _ _ h2)) h7) (ha _ _ h4))
    (ha _ _ h5)) (ha _ _ h6)).trans
  unfold constant
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_nonneg (abs_nonneg (Ac a ℓ)) (sq_nonneg L),sq_nonneg L]


theorem diff_one (β : Betas) (a b c ℓ : ℝ) {L u : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u)
    (huL : u ≤ L) {K : ℕ} (hp : K.Prime) (hvL : Real.log K ≤ L) :
    |diff β a b c ℓ L u K| ≤ constant β a b c ℓ * L^2 := by
  set v := Real.log K
  have hL0 := zero_lt_one.trans_le hL
  have hv := Real.log_natCast_nonneg K
  have hu' : 0 ≤ L-u := sub_nonneg.mpr huL
  have he : diff β a b c ℓ L u K =
      L * (Ac a ℓ * (2*(L-u)+v) + Bc a b ℓ - v^2*(Valuation.offset K-1) -
        2*(v-u)*(Aq β ℓ - v*(ratio K-1))) := by
    have hs : size K = 1 := by simp [size,hp.primeFactors]
    simp only [diff,cube,quad,hs,qdiff,cdiff,row2,Ac,Bc,Aq]
    norm_num
    field_simp
    <;> ring
  have h1 : |2*(L-u)+v| ≤ 3*L := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hu,hvL]
  have h2 : |2*(v-u)| ≤ 2*L := by
    rw [abs_le]
    constructor <;> linarith only [hv,hu,hvL,huL]
  have h3 := correction_bounds hp
  have h4 := (abs_sub _ _).trans (add_le_add (le_refl |Aq β ℓ|) h3.1)
  have h1' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Ac a ℓ))
  rw [← abs_mul] at h1'
  have h5 := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1' 
      (le_mul_of_one_le_right (abs_nonneg (Bc a b ℓ)) hL)))
    (h3.2.trans (mul_le_mul_of_nonneg_left hvL (by norm_num : (0:ℝ) ≤ 12))))
  have h6 := mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
  rw [he,abs_mul,abs_of_pos hL0]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hL0.le).trans
  rw [abs_mul (2*(v-u))]
  apply (mul_le_mul_of_nonneg_left (add_le_add h5 h6) hL0.le).trans
  unfold constant
  linarith only [mul_nonneg (abs_nonneg (Cc a b c ℓ)) (sq_nonneg L),
    mul_nonneg (abs_nonneg (Bq β ℓ)) (sq_nonneg L),mul_nonneg (abs_nonneg (Cq β ℓ)) (sq_nonneg L)]

theorem diff_two (β : Betas) (a b c ℓ : ℝ) {L u : ℝ} (hL : 1 ≤ L) {K : ℕ} (hs : size K=2) :
    |diff β a b c ℓ L u K| ≤ constant β a b c ℓ * L^2 := by
  have hL0 := zero_lt_one.trans_le hL
  have he : diff β a b c ℓ L u K = 2 * Ac a ℓ * L^2 := by
    simp only [diff,cube,quad,hs,qdiff,cdiff,row2,Ac]
    norm_num
    field_simp
    <;> ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg L),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold constant
  linarith only [abs_nonneg (Ac a ℓ),abs_nonneg (Bc a b ℓ),abs_nonneg (Cc a b c ℓ),
    abs_nonneg (Aq β ℓ),abs_nonneg (Bq β ℓ),abs_nonneg (Cq β ℓ)]

theorem diff_large (β : Betas) (a b c ℓ L u : ℝ) {K : ℕ} (hs : 3 ≤ size K) :
    diff β a b c ℓ L u K = 0 := by
  unfold diff
  simp only [cube,quad]
  generalize h : size K = j
  rcases j with _|_|_|_|j
  · omega
  · omega
  · omega
  · norm_num [cdiff,qdiff,row2] <;> ring
  · simp [cdiff,qdiff,row2]

theorem diff_bound (β : Betas) (a b c ℓ : ℝ) {L u : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u)
    (huL : u ≤ L) {K : ℕ} (hs : Squarefree K) (hvL : Real.log K ≤ L) :
    |diff β a b c ℓ L u K| ≤ constant β a b c ℓ * L^2 := by
  by_cases h0 : size K=0
  · rw [empty_of_size_zero hs h0]
    exact diff_zero β a b c ℓ hL hu huL
  by_cases h1 : size K=1
  · exact diff_one β a b c ℓ hL hu huL (prime_of_size_one hs h1) hvL
  by_cases h2 : size K=2
  · exact diff_two β a b c ℓ hL h2
  rw [diff_large β a b c ℓ L u (by omega : 3 ≤ size K),abs_zero]
  exact mul_nonneg (constant_nonneg ..) (sq_nonneg _)

end Mixed979.Principal
end
