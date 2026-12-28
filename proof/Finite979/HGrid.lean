import Finite979.HResidue
import Finite979.HSeries

/- Taylor evaluation of the three exponential factors. The residue of every
   monomial of total degree at least seven is zero for these orders. -/
namespace Gram979.Residue
noncomputable section
open NormedSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def reOp (i j d : ℕ) : Alg →L[ℝ] ℝ :=
  Complex.reCLM.comp ((op i j d).restrictScalars ℝ)

structure Orders (i j d : ℕ) : Prop where
  hi : i ≤ 2
  hj : j ≤ 2
  hd : d ≤ 1

variable {i j d : ℕ}

theorem residue_zero (ho : Orders i j d) (E A B T K : ℕ)
    (h : 7 ≤ E + A + B + T + K) :
    hResidue i j d E A B T K = 0 := by
  obtain ⟨hi,hj,hd⟩ := ho
  unfold hResidue
  dsimp only
  rw [ite_eq_right (by omega)]

theorem reOp_poly (ho : Orders i j d) (E A B T K : ℕ) :
    reOp i j d (poly E A B T K) = hResidue i j d E A B T K := by
  change (op i j d (poly E A B T K)).re = _
  rw [op_poly _ _ _ _ _ _ _ _ ho.hj, Complex.ofReal_re]

def vec (x y z w : ℕ) : Alg := σ^x * α^y * β^z * τ^w

theorem mono_mul (k a t E h pa pb x y z w : ℕ) :
    poly E a 0 t k * σ^h * σ^pa * vec x y z w ^ pb =
      poly E (a+y*pb) (z*pb) (t+w*pb) (k+pa+x*pb+h) := by
  simp only [poly, vec, mul_pow, pow_zero, pow_add, pow_mul]
  ring

theorem branch_rule (ho : Orders i j d) (k a t E h x y z w : ℕ)
    (hv : x+y+z+w = 1) (u v : ℝ) :
    reOp i j d (poly E a 0 t k * σ^h * exp (u • σ) * exp (v • vec x y z w)) =
      ∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7, coeff u pa * coeff v pb *
        hResidue i j d E (a+y*pb) (z*pb) (t+w*pb) (k+pa+x*pb+h) := by
  rw [exp_two]
  · simp only [mono_mul, reOp_poly ho]
    simp only [Finset.mul_sum, mul_assoc]
  · intro pa pb hp
    rw [mono_mul, reOp_poly ho]
    apply residue_zero ho
    have hx : x*pb+y*pb+z*pb+w*pb = pb := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, hv, Nat.one_mul]
    omega

def phase (x y : ℝ) : Alg :=
  exp ((-x/2) • σ) *
    (-exp ((y/2) • σ) + exp ((y/2) • β) - 1 + exp ((-y/2) • τ) + exp ((-y/2) • α))

theorem coeff_neg (x : ℝ) (p : ℕ) : coeff (-x) p = (-1)^p * coeff x p := by
  rw [coeff, coeff, show -x = (-1:ℝ)*x by ring, mul_pow, mul_div_assoc]

theorem grid_coeff (x y : ℝ) (p q : ℕ) :
    coeff (-x/2) p * coeff (y/2) q =
      2 * ((-1:ℝ)^p / (2^(1+p+q) * (p.factorial:ℝ) * (q.factorial:ℝ))) * (x^p * y^q) := by
  rw [neg_div, coeff_neg]
  unfold coeff
  simp only [pow_add, pow_one, div_pow]
  field_simp

theorem coeff_zero (y : ℝ) (n : ℕ) : coeff 0 n = (0:ℝ)^n * coeff y n := by
  cases n <;> simp [coeff]

theorem phase_rule (ho : Orders i j d) (k a t E h : ℕ) (x y : ℝ) :
    reOp i j d (poly E a 0 t k * σ^h * phase x y) =
      ∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7,
        hWeight i j d k a t E h pa pb * (coeff (-x/2) pa * coeff (y/2) pb) := by
  have hs := branch_rule ho k a t E h 1 0 0 0 rfl (-x/2) (y/2)
  have hb := branch_rule ho k a t E h 0 0 1 0 rfl (-x/2) (y/2)
  have hc := branch_rule ho k a t E h 1 0 0 0 rfl (-x/2) 0
  have ht := branch_rule ho k a t E h 0 0 0 1 rfl (-x/2) (-y/2)
  have ha := branch_rule ho k a t E h 0 1 0 0 rfl (-x/2) (-y/2)
  simp only [vec, pow_zero, pow_one, one_mul, mul_one, zero_smul, NormedSpace.exp_zero]
    at hs hb hc ht ha
  rw [phase, ← mul_assoc]
  simp only [mul_add, mul_sub, mul_neg, mul_one, map_add, map_neg, map_sub]
  rw [hs, hb, hc, ht, ha]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun pb _ => ?_
  rw [show -y/2 = -(y/2) by ring, coeff_neg (y/2), coeff_zero (y/2)]
  simp only [hWeight, hBranches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  cases pb <;> simp only [pow_zero, zero_pow (Nat.succ_ne_zero _), Nat.add_zero] <;> ring

theorem weight_zero (ho : Orders i j d) (k a t E h pa pb : ℕ) (hh : 7 ≤ h) :
    hWeight i j d k a t E h pa pb = 0 := by
  have hz : ∀ A B T K, hResidue i j d E A B T (K+h) = 0 :=
    fun _ _ _ _ => residue_zero ho _ _ _ _ _ (by omega)
  simp only [hWeight,hBranches,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    hz, mul_zero, add_zero]

theorem conv_phase_rule (ho : Orders i j d) (k a t : ℕ) (x y u : ℝ) :
    reOp i j d (poly 1 a 0 t k * exp (u • σ) * phase x y) =
      ∑ h ∈ Finset.range 7, coeff u h *
        ∑ pa ∈ Finset.range 7, ∑ pb ∈ Finset.range 7,
          hWeight i j d k a t 1 h pa pb * (coeff (-x/2) pa * coeff (y/2) pb) := by
  rw [mul_right_comm, exp_single]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, phase_rule ho]
  · intro h hh
    rw [mul_right_comm, phase_rule ho]
    simp only [weight_zero ho k a t 1 h _ _ hh, zero_mul, Finset.sum_const_zero]

end
end Gram979.Residue
