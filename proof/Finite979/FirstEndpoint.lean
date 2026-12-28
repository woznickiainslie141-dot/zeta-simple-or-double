import Finite979.Endpoint
import Finite979.FirstMixed

namespace Gram979.Endpoint

theorem firstB_eq (t : Fin 15) (a : Fin 70) :
    firstB 1 t a = Finite979.B.real 22 70 (first t) a := by
  rw [firstB, adjust_half]
  exact Finite979.Cert.mixed_first_eq t a

end Gram979.Endpoint

#print axioms Gram979.Endpoint.firstB_mean
#print axioms Gram979.Endpoint.firstB_eq
#print axioms Gram979.Endpoint.firstB_lim
#print axioms Gram979.Endpoint.second_f_eq
#print axioms Gram979.Endpoint.f_vanish
