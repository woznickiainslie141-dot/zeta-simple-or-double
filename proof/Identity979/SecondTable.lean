/- Second derivative mixed coefficients. Modified from the exact
   evaluation scheme in Knausgård's STVA217. See NOTICE.
   SPDX-License-Identifier: Apache-2.0 -/
import Identity979.SecondFast
import Finite979.ScoreData
import Finite979.ScoreProof
import Identity979.SecondMean

noncomputable section
namespace Mixed979.Calc
open MeasureTheory Set Distinct67 Distinct67.WPF Distinct67.WPF.Raw
open Distinct67.WPF.MD Distinct67.WPF.MarkedMixed Distinct67.MarkedMixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option linter.unusedVariables false


open Finite979.Cert Gram979.Endpoint
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

def sameEntry (t : Fin 7) (a : Fin 70) : Bool :=
  fzEqFrac (endpointZ (chosen a).1 (chosen a).2 (power (second t)) (mark (second t)))
    (Finite979.B.numer (second t).val a.val, Finite979.B.den)

theorem sameEntry_sound (t : Fin 7) (a : Fin 70) (h : sameEntry t a = true) :
    Delta₂ (Polynomial.X ^ power (second t)) (mark (second t)) (1/2) 1 (lpKern L (poly a)) =
      Finite979.B.real 22 70 (second t) a := by
  have hs := short_word a
  rw [endpoint_poly a _ _ (power_pos _), endpoint_eq_Z _ _ _ _ hs.1 hs.2.1, fzEqFrac_sound h]
  unfold fzToQ Finite979.Rect.real
  simp only [Matrix.of_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

theorem row_0 : ∀ a : Fin 70, sameEntry 0 a = true := by decide +kernel
theorem row_1 : ∀ a : Fin 70, sameEntry 1 a = true := by decide +kernel
theorem row_2 : ∀ a : Fin 70, sameEntry 2 a = true := by decide +kernel
theorem row_3 : ∀ a : Fin 70, sameEntry 3 a = true := by decide +kernel
theorem row_4 : ∀ a : Fin 70, sameEntry 4 a = true := by decide +kernel
theorem row_5 : ∀ a : Fin 70, sameEntry 5 a = true := by decide +kernel
theorem row_6 : ∀ a : Fin 70, sameEntry 6 a = true := by decide +kernel


theorem all_mixed (t : Fin 7) (a : Fin 70) : sameEntry t a = true := by
  fin_cases t
  · exact row_0 a
  · exact row_1 a
  · exact row_2 a
  · exact row_3 a
  · exact row_4 a
  · exact row_5 a
  · exact row_6 a

theorem table_eq (t : Fin 7) (a : Fin 70) :
    secondB 1 t a = Finite979.B.real 22 70 (second t) a :=
  sameEntry_sound t a (all_mixed t a)

end Mixed979.Calc
end
#print axioms Mixed979.Calc.table_eq
