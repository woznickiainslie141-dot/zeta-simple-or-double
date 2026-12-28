import Low90.Core

/- Under the four ordered shifts the two right factors in Dker are constants.
   Associativity of interval convolution then leaves just one exponential. -/
namespace Gram979.Residue
noncomputable section
open MeasureTheory Complex BHB.MTP Distinct67.MarkedGram Polynomial
set_option maxHeartbeats 1200000

def pw (n : ℕ) (x : ℝ) : ℂ := ((2*x)^n : ℝ)
def prim (n : ℕ) (x : ℝ) : ℂ := 2*(n:ℂ) * pw (n-1) x

def qflat (n : ℕ) (a t : ℂ) (Y : ℝ) : ℂ :=
  2*(n:ℂ) * (Y:ℂ)^(n-1) + (a+t) * (Y:ℂ)^n +
    a*t / (2*((n:ℂ)+1)) * (Y:ℂ)^(n+1)

def qfull (n : ℕ) (e a b t : ℂ) (Y : ℝ) : ℂ :=
  qflat n a t Y + e * ∫ u in (0:ℝ)..(Y/2),
    exp ((e+b) * u) * qflat n a t (Y-2*u)

def extra (a t : ℂ) (s : ℝ) : ℂ := (t+a) + cv (fun _ => t) (fun _ => a) s

theorem prim_cont (n : ℕ) : Continuous (prim n) := by unfold prim pw; fun_prop

theorem extra_cont (a t : ℂ) : Continuous (extra a t) :=
  continuous_const.add (continuous_cv continuous_const continuous_const)

theorem dker_split (e a b t : ℂ) :
    Dker e (a+b) b t b = fun v =>
      x1 e b v + extra a t v + cv (x1 e b) (extra a t) v := by
  have ht : x2 b t b = fun _ => t := by funext u; simp [x2]
  have ha : x3 (a+b) b = fun _ => a := by funext u; simp [x3]
  have hx : Continuous (x1 e b) := by unfold x1; fun_prop
  funext v
  unfold Dker
  rw [ht, ha]
  have he : cv (x1 e b) (extra a t) v =
      cv (x1 e b) (fun _ => t) v + cv (x1 e b) (fun _ => a) v +
      cv (x1 e b) (cv (fun _ => t) (fun _ => a)) v := by
    unfold extra
    rw [CV.cv_add_right hx continuous_const (continuous_cv continuous_const continuous_const),
      CV.cv_add_right hx continuous_const continuous_const]
  rw [he, extra]
  ring

theorem cv_pw (n : ℕ) (c : ℂ) (v : ℝ) :
    cv (fun _ => c) (pw n) v = c / (2 * ((n:ℂ)+1)) * pw (n+1) v := by
  rw [cv_comm, cv]
  unfold pw
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  rw [pow_succ (2:ℂ)]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem cv_prim (n : ℕ) (hn : 1 ≤ n) (c : ℂ) :
    cv (fun _ => c) (prim n) = fun v => c * pw n v := by
  funext v
  unfold prim
  rw [CV.cv_const_mul_right, cv_pw, Nat.sub_add_cancel hn,
    Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

theorem qflat_eq (n : ℕ) (hn : 1 ≤ n) (a t : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    prim n v + cv (extra a t) (prim n) v = qflat n a t (2*v) := by
  unfold extra
  rw [cv_add_left continuous_const (continuous_cv continuous_const continuous_const) (prim_cont n),
    cv_assoc continuous_const continuous_const (prim_cont n) hv,
    cv_prim _ hn a, cv_prim _ hn (t+a), CV.cv_const_mul_right, cv_pw]
  simp only [prim, pw, qflat, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

theorem qfull_eq (n : ℕ) (hn : 1 ≤ n) (e a b t : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    prim n v + cv (Dker e (a+b) b t b) (prim n) v = qfull n e a b t (2*v) := by
  have hx : Continuous (x1 e b) := by unfold x1; fun_prop
  have hg := extra_cont a t
  have hp := prim_cont n
  have he : cv (x1 e b) (fun y => prim n y + cv (extra a t) (prim n) y) v =
      e * ∫ u in (0:ℝ)..v, exp ((e+b) * u) * qflat n a t (2*v-2*u) := by
    unfold cv x1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hv] at hu
    rw [mul_assoc, ← show 2*(v-u) = 2*v-2*u by ring, ← qflat_eq n hn a t
      (sub_nonneg.mpr hu.2)]
    rfl
  rw [CV.cv_add_right hx hp (continuous_cv hg hp)] at he
  have hxa : Continuous (fun u => x1 e b u + extra a t u) := hx.add hg
  rw [dker_split,
    cv_add_left hxa (continuous_cv hx hg) hp, cv_add_left hx hg hp,
    cv_assoc hx hg hp hv, qfull, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← he, ← qflat_eq _ hn _ _ hv]
  ring

theorem deriv_eval (c : ℝ) (n : ℕ) (v : ℝ) :
    (((c • (X : Polynomial ℝ)^n).derivative.eval (v/(1/2)) : ℝ) : ℂ) =
      (c:ℂ)/2 * prim n v := by
  rw [show v/(1/2) = 2*v by ring, derivative_smul, derivative_X_pow]
  simp only [eval_smul, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, prim, pw]
  push_cast
  ring

theorem left_formula (c : ℝ) (m : ℕ) (S : ℂ) (v : ℝ) :
    AAmPoly (c • (X : Polynomial ℝ)^m) (1/2) S v =
      (c:ℂ) * (2*(m:ℂ)*((2*v:ℝ):ℂ)^(m-1) + S*((2*v:ℝ):ℂ)^m) := by
  rw [AAmPoly, Complex.ofReal_div, deriv_eval, show v/(1/2) = 2*v by ring]
  simp only [eval_smul, eval_pow, eval_X, smul_eq_mul, prim, pw]
  push_cast
  ring

theorem right_formula (c : ℝ) (n : ℕ) (hn : 1 ≤ n) (e a b t : ℂ)
    {v : ℝ} (hv : 0 ≤ v) :
    QQmPoly (c • (X : Polynomial ℝ)^n) (1/2) e (a+b) b t b v =
      (c:ℂ) * qfull n e a b t (2*v) := by
  rw [QQmPoly, ← qfull_eq n hn e a b t hv, deriv_eval]
  have h : (∫ s in (0:ℝ)..v,
      (((c • (X : Polynomial ℝ)^n).derivative.eval ((v-s)/(1/2)) : ℝ) : ℂ) *
        Dker e (a+b) b t b s) =
      (c:ℂ)/2 * cv (Dker e (a+b) b t b) (prim n) v := by
    rw [cv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [deriv_eval]
    ring
  rw [h]
  push_cast
  ring

theorem int_coeff (q h : ℕ) (Y : ℝ) :
    (∫ u in (0:ℝ)..(Y/2), (u^h / (h.factorial:ℝ)) * (Y-2*u)^q) =
      (q.factorial:ℝ) / (2^(h+1) * ((q+(h+1)).factorial:ℝ)) * Y^(q+(h+1)) := by
  have he : ∀ u : ℝ, u^h / (h.factorial:ℝ) * (Y-2*u)^q =
      2^q / (h.factorial:ℝ) * (u^h * (Y/2-u)^q) := by
    intro u
    rw [show Y-2*u = 2*(Y/2-u) by ring, mul_pow]
    ring
  simp only [he, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow]
  have eq : h+q+1=q+(h+1) := by omega
  have hf : ∀ k, fact k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [fact, ih, Nat.factorial_succ]
  simp only [beta01_q, qdivNat, hf, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, eq]
  rw [div_pow, pow_add (2:ℝ) q (h+1)]
  field_simp
  push_cast
  ring

end
end Gram979.Residue
