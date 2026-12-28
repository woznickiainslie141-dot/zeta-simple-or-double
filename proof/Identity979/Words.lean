/- Parts of this file adapt the proof of Distinct67.DualData.gram_term_le
   and associated lemmas by Kristian Muri Knausgård (STVA217).
   See NOTICE for the source and license. SPDX-License-Identifier: Apache-2.0 -/
import Identity979.Window

namespace Finite979.Cert
noncomputable section
open Distinct67 MeasureTheory Filter Topology
open scoped Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def gram (i j : Fin 10) : ℂ := ∫ t, (windows i).g t * star ((windows j).g t)
def Cgram := Real.sqrt (∑ i, ∑ j, ‖gram i j‖ ^ 2)
def xsq (x : Var → ℂ) := ∑ i, ‖x i‖ ^ 2
def loss (ψ : ℝ) := (ψ⁻¹ - 1) * Cgram * localMat.trace

theorem loss_nonneg {ψ : ℝ} (hψ : 0 < ψ) (h1 : ψ < 1) : 0 ≤ loss ψ :=
  mul_nonneg (mul_nonneg (by rw [sub_nonneg, one_le_inv₀ hψ]; exact h1.le)
    (Real.sqrt_nonneg _)) localMat_psd.trace_nonneg

theorem loss_lim : Tendsto loss (𝓝[<] 1) (𝓝 0) := by
  have h : ContinuousAt loss 1 :=
    (((continuousAt_id.inv₀ one_ne_zero).sub continuousAt_const).mul continuousAt_const).mul
      continuousAt_const
  simpa [loss] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

theorem gram_le (x : Var → ℂ) :
    ∑ p, ∑ q, localMat p q * (gram p.1 q.1 * x p.2 * star (x q.2)).re ≤
      Cgram * (localMat.trace * xsq x) := by
  have h₁ := psd_inner_le_frob_trace localMat_psd
    (fun p q => (gram p.1 q.1 * x p.2 * star (x q.2)).re)
  have h₂ := frob_kron_le gram x
  have hx : 0 ≤ xsq x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h₃ : Real.sqrt (∑ p : Slot, ∑ q : Slot, ((gram p.1 q.1 * x p.2 * star (x q.2)).re) ^ 2)
      ≤ Cgram * xsq x := by
    calc
      _ ≤ Real.sqrt ((∑ j, ∑ k, ‖gram j k‖ ^ 2) * (xsq x) ^ 2) := Real.sqrt_le_sqrt h₂
      _ = _ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _),
          Real.sqrt_sq hx]
        rfl
  calc
    _ ≤ _ := h₁
    _ ≤ Cgram * xsq x * localMat.trace := mul_le_mul_of_nonneg_right h₃ localMat_psd.trace_nonneg
    _ = _ := by ring

def qlocal (ψ T : ℝ) (s : ℂ) (x : Var → ℂ) :=
  locForm windows ψ T 3 localMat x s - loss ψ * xsq x

theorem qlocal_le {ψ T : ℝ} (hψ : 0 < ψ) (h₁ : ψ < 1) (hT : 1 < T) (s : ℂ) (z : ℕ → ℂ)
    (h : ∀ k < 10, z (7+k) = (hatLetter 10 k).eval ψ T s / 10) :
    qlocal ψ T s (xx z) ≤ Q z := by
  rw [qlocal, locForm_eq_locFormQ, q_form hψ hT s z h, add_sub_assoc]
  have hb := mul_le_mul_of_nonneg_left (gram_le (xx z))
    (show 0 ≤ ψ⁻¹ - 1 by rw [sub_nonneg, one_le_inv₀ hψ]; exact h₁.le)
  rw [add_le_iff_nonpos_right, sub_nonpos]
  refine hb.trans (le_of_eq ?_)
  unfold loss
  ring

def chi (m : ℕ) : ℝ := if m ≤ 2 then 0 else 1
theorem chi_ok (m : ℕ) : 0 ≤ chi m ∧ chi m ≤ 1 := by unfold chi; split <;> norm_num
theorem chi_support (m : ℕ) (hm : m < 3) : chi m = 0 := by
  exact ite_eq_left (show m ≤ 2 by omega)

theorem smb_restrict {w : TMA.HeightWeight} {T : ℝ} {f : ℝ → ℂ → ℝ}
    (hf : Smb w f T) :
    Smb w (fun t z => chi (Zeta23.zeroMult z) * f t z) T := by
  apply Summable.of_norm_bounded (g := fun z : Zc => ‖TMA.cw w.h T z * f T z‖) hf.norm
  intro z
  by_cases h : Zeta23.zeroMult z ≤ 2 <;> simp [chi,h] <;> positivity

theorem avg_restrict {w : TMA.HeightWeight} {g r : ℝ → ℂ → ℝ} {b : ℝ}
    (hg : MomentNonneg w (fun T z => chi (Zeta23.zeroMult z) * g T z))
    (hr : MomentLimit w r b) (hr0 : ∀ t z, 0 ≤ r t z)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, Smb w (fun T z => if Zeta23.zeroMult z ≤ 2 then 0 else g T z - r T z) T ∧
      -w.kap1 * b - η ≤ avg w (fun T z => if Zeta23.zeroMult z ≤ 2 then 0 else g T z - r T z) T := by
  let G := fun T z => chi (Zeta23.zeroMult z) * g T z
  let R := fun T z => chi (Zeta23.zeroMult z) * r T z
  have he : (fun T z => if Zeta23.zeroMult z ≤ 2 then 0 else g T z - r T z) =
      fun T z => G T z - R T z := by
    funext T z
    unfold G R chi
    split <;> simp
  rw [he]
  have ht := hr.tendsto.eventually (gt_mem_nhds (show w.kap1 * b < w.kap1 * b + η/2 by linarith))
  filter_upwards [hg.eventually_summable, hr.eventually_summable,
      hg.eventually_ge (half_pos hη), ht, eventually_gt_atTop (1 : ℝ)] with T hG hrT hG' hR' hT
  have hGs : Smb w G T := hG
  have hrs : Smb w r T := hrT
  have hRs : Smb w R T := smb_restrict hrs
  refine ⟨hGs.sub hRs, ?_⟩
  rw [avg_sub hGs hRs]
  have hc : avg w R T ≤ avg w r T :=
    avg_mono hT hRs hrs (fun z => mul_le_of_le_one_left (hr0 T z) (chi_ok _).2)
  change avg w r T < w.kap1 * b + η/2 at hR'
  change -(η/2) ≤ avg w G T at hG'
  linarith

section Generic
variable {n : ℕ} (L : Fin n → Letter) (X : Var → LocM n)

def localX (ψ T : ℝ) (s : ℂ) (i : Var) := (X i).eval L ψ T s
def q (ψ T : ℝ) (s : ℂ) : ℝ := qlocal ψ T s (localX L X ψ T s)
def e (ψ : ℝ) : ℝ := loss ψ * ∑ i, locMeanSq L (X i) ψ

theorem e_lim (hL : ∀ i, (L i).Regular) : Tendsto (e L X) (𝓝[<] 1) (𝓝 0) := by
  have hm : ContinuousAt (fun ψ => ∑ i, locMeanSq L (X i) ψ) 1 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hi := lpKern_regular L hL (X i).prod
    exact pairing_dilate_continuousAt hi hi one_pos
  rw [show (0:ℝ) = 0 * ∑ i, locMeanSq L (X i) 1 from (zero_mul _).symm]
  exact loss_lim.mul (hm.tendsto.mono_left nhdsWithin_le_nhds)

theorem q_avg (I : InputsM) (hL : ∀ i, (L i).Regular)
    (hx : ∀ i, lpLenLE L (X i).prod 1)
    (ψ : ℝ) (hψ : 0 < ψ) (h1 : ψ < 1) (w : TMA.HeightWeight) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, Smb w (fun T z => if Zeta23.zeroMult z ≤ 2 then 0 else q L X ψ T z) T ∧
      -w.kap1 * e L X ψ - η ≤ avg w (fun T z => if Zeta23.zeroMult z ≤ 2 then 0 else q L X ψ T z) T := by
  have hg := I.loc_mixed w windows hψ h1 L hL Var X hx localMat localMat_psd 3 chi chi_ok chi_support
  have hxq : MomentLimit w (fun T s => xsq (localX L X ψ T s)) (∑ i, locMeanSq L (X i) ψ) := by
    refine MomentLimit.congr (fun T s => ?_) (MomentLimit.sum _ fun i _ =>
      poly_mean L I.toInputs w hψ h1 hL (X i).prod (X i).prod (hx i) (hx i))
    simp only [xsq, localX, LocM.norm_eval_sq]
  have hr := MomentLimit.const_mul (loss ψ) hxq
  exact avg_restrict hg hr (fun t z => mul_nonneg (loss_nonneg hψ h1)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)) hη

end Generic
end
end Finite979.Cert


/- Parts of this file adapt the proof of Distinct67.WPF.B16.monoLen_single
   and associated lemmas by Kristian Muri Knausgård (STVA217).
   See NOTICE for the source and license. SPDX-License-Identifier: Apache-2.0 -/


namespace Finite979.Cert
noncomputable section
open Distinct67 Filter Topology MvPolynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def L (i : Fin 17) : Letter :=
  if i.val < 7 then
    if i.val = 3 then letterS else if i.val = 4 then letterV else if i.val = 5 then letterT else letterX
  else hatLetter 10 (i.val - 7)

theorem regular (i : Fin 17) : (L i).Regular := by
  obtain ⟨_, hX, _, _, hS, hV, hT, _, hh⟩ := config_letters_regular 10 (by decide)
  unfold L
  split_ifs
  · exact hS
  · exact hV
  · exact hT
  · exact hX
  · exact hh _ (by omega)

def tick (i : ℕ) : ℕ := if i = 0 then 0 else if i < 7 then 5 else i-6
def index (i : ℕ) : Fin 17 := ⟨i % 17, by omega⟩

theorem tick_len (i : ℕ) (hi : i < 17) (h0 : i ≠ 0) :
    (L (index i)).len = (tick i : ℝ) / 10 := by
  simp only [index, L, tick, Nat.mod_eq_of_lt hi, h0, ↓reduceIte]
  split_ifs <;> simp only [letterS, letterV, letterT, letterX, hatLetter, Letter.len] <;>
    norm_num
  rw [Nat.cast_sub (by omega : 7 ≤ i), Nat.cast_sub (by omega : 6 ≤ i)]
  norm_num
  ring

abbrev Poly17 := MvPolynomial (Fin 17) ℝ

def single (i : ℕ) : Poly17 :=
  if i = 0 then 1 else
    C (if i < 7 then (1 : ℝ) else 1 / 10) * X (index i)

def chosen (i : Fin 70) : Row := atD (0,0) words i.val

def poly (i : Fin 70) : Poly17 := single (chosen i).1 * single (chosen i).2

def zval (ψ T : ℝ) (s : ℂ) (i : ℕ) : ℂ := lpEval L ψ T s (single i)

def V (ψ T : ℝ) (s : ℂ) : Fin 70 → ℂ := v (zval ψ T s)

theorem zval_zero (ψ T : ℝ) (s : ℂ) : zval ψ T s 0 = 1 := by
  simp [zval, single, lpEval]

theorem zval_hat (ψ T : ℝ) (s : ℂ) (k : ℕ) (hk : k < 10) :
    zval ψ T s (7+k) = (hatLetter 10 k).eval ψ T s / 10 := by
  simp [zval, single, lpEval, index, L, Nat.mod_eq_of_lt (by omega : 7+k < 17),
    show 7+k ≠ 0 by omega, show ¬ 7+k < 7 by omega]
  <;> ring

theorem v_eq (ψ T : ℝ) (s : ℂ) (a : Fin 70) :
    V ψ T s a = lpEval L ψ T s (poly a) := by
  rw [poly, lpEval_mul]
  rfl

theorem short_word (i : Fin 70) :
    (chosen i).1 < 17 ∧ (chosen i).2 < 17 ∧ tick (chosen i).1 + tick (chosen i).2 ≤ 10 :=
  (by decide +kernel : ∀ i : Fin 70, (chosen i).1 < 17 ∧ (chosen i).2 < 17 ∧
    tick (chosen i).1 + tick (chosen i).2 ≤ 10) i

theorem mono_single (i : Fin 17) :
    monoLen L (Finsupp.single i 1) = (L i).len := by
  unfold monoLen
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem single_short (i : ℕ) (hi : i < 17) :
    lpLenLE L (single i) ((tick i : ℝ)/10) := by
  by_cases h : i = 0
  · rw [single, ite_eq_left h]
    exact lpLenLE_one L (by positivity)
  rw [single, ite_eq_right h, C_mul_X_eq_monomial]
  intro m hm
  rw [Finset.mem_singleton.mp (support_monomial_subset hm), mono_single, tick_len i hi h]

theorem poly_short (i : Fin 70) : lpLenLE L (poly i) 1 := by
  obtain ⟨h₁,h₂,h⟩ := short_word i
  apply lpLenLE.mono L (lpLenLE.mul L (single_short _ h₁) (single_short _ h₂))
  have he : (tick (chosen i).1 : ℝ) + tick (chosen i).2 ≤ 10 := by exact_mod_cast h
  linarith

def Xloc (a : Var) : LocM 17 :=
  if a.1 then ⟨1, single a.2.val⟩ else ⟨single a.2.val, 1⟩

theorem xloc_short (a : Var) : lpLenLE L (Xloc a).prod 1 := by
  have he : (Xloc a).prod = single a.2.val := by
    simp only [Xloc, LocM.prod]
    split <;> simp
  rw [he]
  apply lpLenLE.mono L (single_short a.2.val a.2.isLt)
  have ht : tick a.2.val ≤ 10 := by unfold tick; split_ifs <;> omega
  have ht' : (tick a.2.val : ℝ) ≤ 10 := by exact_mod_cast ht
  linarith

theorem xloc_eq (ψ T : ℝ) (s : ℂ) : localX L Xloc ψ T s = xx (zval ψ T s) := by
  funext a
  simp only [localX, Xloc, LocM.eval, xx, zval, lpEval]
  split <;> simp

def ordinary (ψ : ℝ) : Matrix (Fin 70) (Fin 70) ℝ :=
  Matrix.of fun i j =>
    pairing ((lpKern L (poly i)).dilate ψ) ((lpKern L (poly j)).dilate ψ)

theorem ordinary_lim (i j : Fin 70) :
    Tendsto (fun ψ => ordinary ψ i j) (𝓝[<] 1) (𝓝 (ordinary 1 i j)) :=
  ((pairing_dilate_continuousAt (lpKern_regular L regular (poly i))
    (lpKern_regular L regular (poly j)) one_pos).tendsto).mono_left nhdsWithin_le_nhds

theorem ordinary_mean (I : Inputs) (ψ : ℝ) (hψ : 0 < ψ) (h1 : ψ < 1) (w : TMA.HeightWeight)
    (i j : Fin 70) :
    MomentLimit w (fun T z => (V ψ T z i * star (V ψ T z j)).re) (ordinary ψ i j) := by
  simp only [v_eq]
  exact poly_mean L I w hψ h1 regular (poly i) (poly j) (poly_short i) (poly_short j)

theorem good_point (ψ T : ℝ) (s : ℂ) :
    form Z (V ψ T s) - form Omega (V ψ T s) ≤ 1 :=
  good_ineq _ (zval_zero ψ T s)

theorem bad_point {ψ T : ℝ} (hψ : 0 < ψ) (h1 : ψ < 1) (hT : 1 < T) (s : ℂ) :
    0 ≤ form Omega (V ψ T s) - q L Xloc ψ T s := by
  rw [q, xloc_eq]
  exact (bad_ineq _ (zval_zero ψ T s)).trans
    (sub_le_sub_left (qlocal_le hψ h1 hT s _ (zval_hat ψ T s)) _)

end
end Finite979.Cert
