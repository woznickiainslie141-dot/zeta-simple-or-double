import Finite979.KernelEndpoint
import Identity979.Lift
import Raw979.Pair

namespace Finite979.Cert
open Distinct67 Distinct67.WPF

/-- The ordinary moment endpoint is the matrix used by the finite certificate. -/
theorem ordinary_eq (a b : Fin 70) : ordinary 1 a b = O.real 70 a b :=
  ordinary_eq_of_raw lift_single Raw.pair_all a b

theorem ordinary_matrix : ordinary 1 = O.real 70 := Matrix.ext ordinary_eq

end Finite979.Cert
#print axioms Finite979.Cert.ordinary_matrix
