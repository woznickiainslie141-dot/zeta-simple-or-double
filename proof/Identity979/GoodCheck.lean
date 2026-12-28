import Identity979.GoodHint

namespace Finite979.Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem good00_ok : check good good00 = true := by decide +kernel
theorem good01_ok : check good good01 = true := by decide +kernel
theorem good02_ok : check good good02 = true := by decide +kernel
theorem good03_ok : check good good03 = true := by decide +kernel
theorem good04_ok : check good good04 = true := by decide +kernel
theorem good05_ok : check good good05 = true := by decide +kernel
theorem good06_ok : check good good06 = true := by decide +kernel
theorem good07_ok : check good good07 = true := by decide +kernel
theorem good08_ok : check good good08 = true := by decide +kernel
theorem good09_ok : check good good09 = true := by decide +kernel
theorem good10_ok : check good good10 = true := by decide +kernel
theorem good11_ok : check good good11 = true := by decide +kernel
theorem good12_ok : check good good12 = true := by decide +kernel
theorem good13_ok : check good good13 = true := by decide +kernel
theorem good14_ok : check good good14 = true := by decide +kernel
theorem good15_ok : check good good15 = true := by decide +kernel
theorem good16_ok : check good good16 = true := by decide +kernel
theorem good17_ok : check good good17 = true := by decide +kernel
theorem good18_ok : check good good18 = true := by decide +kernel
theorem good19_ok : check good good19 = true := by decide +kernel
theorem goodOK : check good goodGrp = true :=
  check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (check_join (good00_ok) good01_ok) good02_ok) good03_ok) good04_ok) good05_ok) good06_ok) good07_ok) good08_ok) good09_ok) good10_ok) good11_ok) good12_ok) good13_ok) good14_ok) good15_ok) good16_ok) good17_ok) good18_ok) good19_ok
end Finite979.Cert
