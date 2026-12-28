import Raw979.HIntegral

namespace Gram979.Residue
noncomputable section
open MeasureTheory Distinct67.MarkedGram
open private boxInt_add_real boxInt_smul_real from Low90.Core
set_option maxHeartbeats 1400000

/-- Left and right mark positions, followed by the two total shifts. -/
abbrev Vars := ℝ × ℝ × ℝ × ℝ

def slot (r : ℕ) : List (Polynomial ℝ) :=
  if r = 0 then [] else [Polynomial.X ^ (r-1)]

def common (L : List ℕ) : List (Polynomial ℝ) := L.map (fun e => Polynomial.X ^ e)

section Space
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def box (Ln : List ℕ) (r s : ℕ) (f : C(Vars,E)) : E :=
  boxInt (common Ln) (slot r) (slot s) (fun x y _ u v => f (x,y,u,v))

def atMap (L : E →L[ℝ] F) : C(Vars,E) →L[ℝ] C(Vars,F) :=
  ContinuousLinearMap.compLeftContinuous ℝ Vars L

theorem simplex_cont (l : List (Polynomial ℝ)) (f : ℝ → ℝ → E)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => simplexIntVec l f p.1 p.2) := by
  have h := continuous_simplexIntVec (X := Unit) l (fun _ => f) (hf.comp continuous_snd)
  exact h.comp (show Continuous fun p : ℝ × ℝ => ((),p) by fun_prop)

theorem simplex_map (L : E →L[ℝ] F) (l : List (Polynomial ℝ)) (f : ℝ → ℝ → E)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (s u : ℝ) :
    L (simplexIntVec l f s u) = simplexIntVec l (fun x y => L (f x y)) s u := by
  induction l generalizing s u with
  | nil => rfl
  | cons p l ih =>
    have hi : Continuous (fun x : ℝ => p.eval x • simplexIntVec l f (s+x) (u+x)) :=
      p.continuous.smul ((simplex_cont l f hf).comp
        (show Continuous fun x : ℝ => (s+x,u+x) by fun_prop))
    rw [simplexIntVec, simplexIntVec, ← L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [map_smul, ih]

def edgeB (s : ℕ) (f : C(Vars,E)) (c v x : ℝ) : E :=
  if s = 0 then f (x,0,v,c) else
    ∫ y in (0:ℝ)..(1-c), y^(s-1) • f (x,y,v,c+y)

omit [CompleteSpace E] in
theorem edgeB_cont (s : ℕ) (f : C(Vars,E)) :
    Continuous (fun p : ℝ × ℝ × ℝ => edgeB s f p.1 p.2.1 p.2.2) := by
  by_cases hs : s = 0
  · simp only [edgeB, hs, ↓reduceIte]
    exact f.continuous.comp (by fun_prop)
  · simp only [edgeB, hs, ↓reduceIte]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ × ℝ => fun y : ℝ => y^(s-1) • f (p.2.2,y,p.2.1,p.1+y))
      ?_ (by fun_prop)
    exact (continuous_snd.pow _).smul (f.continuous.comp (by fun_prop))

theorem edgeB_map (L : E →L[ℝ] F) (s : ℕ) (f : C(Vars,E)) (c v x : ℝ) :
    L (edgeB s f c v x) = edgeB s (atMap L f) c v x := by
  by_cases hs : s = 0
  · simp only [edgeB, hs, ↓reduceIte]
    rfl
  · have h : Continuous (fun y : ℝ => y^(s-1) • f (x,y,v,c+y)) :=
      (continuous_id.pow _).smul (f.continuous.comp (by fun_prop))
    simp only [edgeB, hs, ↓reduceIte]
    rw [← L.intervalIntegral_comp_comm (h.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    exact map_smul L (y^(s-1)) (f (x,y,v,c+y))

omit [CompleteSpace E] in
theorem box_eq (Ln : List ℕ) (r s : ℕ) (f : C(Vars,E)) :
    box Ln r s f = simplexIntVec (common Ln)
      (fun c _ => simplexIntVec (slot r) (edgeB s f c) c 0) 0 0 := by
  have h : edgeB s f = fun c v x =>
      (if s = 0 then f (x,0,v,c) else
        ∫ y in (0:ℝ)..(1-c), y^(s-1) • f (x,y,v,c+y)) := rfl
  rw [box, boxInt, h]
  by_cases hs : s = 0
  · simp only [slot, hs, ↓reduceIte]
  · simp only [slot, hs, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X]

theorem box_map (L : E →L[ℝ] F) (Ln : List ℕ) (r s : ℕ) (f : C(Vars,E)) :
    L (box Ln r s f) = box Ln r s (atMap L f) := by
  have he := edgeB_cont s f
  have h₁ := continuous_simplexIntVec (slot r) (edgeB s f) he
  have hc : Continuous (fun p : ℝ × ℝ => simplexIntVec (slot r) (edgeB s f p.1) p.1 0) :=
    h₁.comp (show Continuous fun p : ℝ × ℝ => (p.1,p.1,(0:ℝ)) by fun_prop)
  rw [box_eq, box_eq, simplex_map L _ _ hc]
  apply congrArg (fun G => simplexIntVec (common Ln) G 0 0)
  funext c _
  have hec : Continuous (fun p : ℝ × ℝ => edgeB s f c p.1 p.2) :=
    he.comp (show Continuous fun p : ℝ × ℝ => (c,p) by fun_prop)
  rw [simplex_map L _ _ hec]
  simp only [edgeB_map]

def configs (r s : ℕ) (f : C(Vars,E)) : E :=
  ((hConfigs r s).map fun (sg,Ln,u,v) => sg • box Ln u v f).sum

theorem configs_map (L : E →L[ℝ] F) (r s : ℕ) (f : C(Vars,E)) :
    L (configs r s f) = configs r s (atMap L f) := by
  simp only [configs, map_list_sum, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rcases h with ⟨sg,Ln,u,v⟩
  rw [map_smul, box_map]

end Space

open Distinct67.MarkedMixed

def boxLM (Ln : List ℕ) (r s : ℕ) : C(Vars,ℝ) →ₗ[ℝ] ℝ where
  toFun := box Ln r s
  map_add' f g := by
    exact boxInt_add_real (common Ln) (slot r) (slot s)
      (fun x y _ u v => f (x,y,u,v)) (fun x y _ u v => g (x,y,u,v))
      (f.continuous.comp (by fun_prop)) (g.continuous.comp (by fun_prop))
  map_smul' c f :=
    boxInt_smul_real c (common Ln) (slot r) (slot s) (fun x y _ u v => f (x,y,u,v))

def mom (r s : ℕ) : C(Vars,ℝ) →ₗ[ℝ] ℝ :=
  ((hConfigs r s).map fun (sg,Ln,u,v) => sg • boxLM Ln u v).sum

theorem mom_apply (r s : ℕ) (f : C(Vars,ℝ)) :
    mom r s f = configs r s f := by
  unfold mom configs
  induction hConfigs r s with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨sg,Ln,u,v⟩
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply, ih]
    rfl

def basis (pa pb p q : ℕ) : C(Vars,ℝ) :=
  ⟨fun z => z.1^pa * z.2.1^pb * I_mono p q z.2.2.1 z.2.2.2, by
    have hc : Continuous (fun r : ℝ × ℝ => I_mono p q r.1 r.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (r : ℝ × ℝ) u => (1-r.1-u)^p * (1-r.2-u)^q)
        (by fun_prop) (continuous_const.sub (continuous_fst.max continuous_snd))
    exact ((continuous_fst.pow _).mul ((continuous_snd.fst).pow _)).mul
      (hc.comp continuous_snd.snd)⟩

theorem mom_basis (r s pa pb p q : ℕ) :
    mom r s (basis pa pb p q) = hMoment r s pa pb p q := by
  rw [mom_apply]
  unfold configs hMoment
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rcases t with ⟨sg,Ln,u,v⟩
  exact congrArg (sg * ·) (hIntegral_eq Ln u v pa pb p q)

end
end Gram979.Residue
