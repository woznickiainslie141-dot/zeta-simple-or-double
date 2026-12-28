import Identity979.GoodHint

namespace Finite979.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem goodCovers : witness good goodGrp = true := by decide +kernel
end Finite979.Cert
