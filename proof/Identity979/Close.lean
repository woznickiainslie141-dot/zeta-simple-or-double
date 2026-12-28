/- Combining both derivative orders and every finite endpoint.
   SPDX-License-Identifier: Apache-2.0 -/
import Identity979.Conclusion
import Identity979.SecondTable
import Identity979.MertensLimit
import Finite979.HEndpoint
import Finite979.EndpointPair
import Finite979.FirstEndpoint
import GramFinal

namespace Joint979
open Gram979.Endpoint

theorem of_mixed (hRH : RiemannHypothesis)
    (hm : Mixed979.MertensTarget → Mixed979.XuTarget) {c : ℝ} (hc : c ≤ κ) :
    Claim c :=
  conclude hRH (hm Mixed979.Mertens.target) (gram_mean hRH) gram_lim
    Finite979.Cert.ordinary_eq gram_eq firstB_eq Mixed979.Calc.table_eq hc

end Joint979
#print axioms Joint979.of_mixed
