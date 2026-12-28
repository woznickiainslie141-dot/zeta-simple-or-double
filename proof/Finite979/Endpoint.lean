import Finite979.KernelEndpoint
import Identity979.Lift
import Raw979.Det15

namespace Finite979.Cert
open Distinct67 Distinct67.WPF

/-- The first-order detector endpoint with all normalizations restored. -/
theorem mixed_first_eq (t : Fin 15) (a : Fin 70) :
    (Transport.invScale t.val : ℝ) *
      MarkedMixed.DeltaSpec (MarkedGram.basis30Spec (Fin.castLE (by decide) t))
        (1/2) 1 (lpKern L (poly a)) = B.real 22 70 (Fin.castLE (by decide) t) a :=
  mixed_eq_of_raw lift_single Raw.det_first15 t a

end Finite979.Cert
#print axioms Finite979.Cert.mixed_first_eq
