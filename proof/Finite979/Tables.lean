/- Generated from the 70-word, 22-detector finite programme by Generate.py. -/
import Finite979.Checks
import Finite979.Positive

namespace Finite979
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem H_posDef : (H.real 22).PosDef :=
  posDef_of_check H_checked

theorem Z_posDef : (Z.real 70).PosDef :=
  posDef_of_check Z_checked

theorem Zbad_posDef : (Zbad.real 70).PosDef :=
  posDef_of_check Zbad_checked

theorem L_posDef : (L.real 75).PosDef :=
  posDef_of_check L_checked

theorem Lp_posDef : (Lp.real 50).PosDef :=
  posDef_of_check Lp_checked

theorem Lm_posDef : (Lm.real 50).PosDef :=
  posDef_of_check Lm_checked

theorem R0_posDef : (R0.real 55).PosDef :=
  posDef_of_check R0_checked

theorem R2_posDef : (R2.real 55).PosDef :=
  posDef_of_check R2_checked

theorem I0_posDef : (I0.real 45).PosDef :=
  posDef_of_check I0_checked

theorem I2_posDef : (I2.real 45).PosDef :=
  posDef_of_check I2_checked

theorem Lfull_posDef : (Lfull.real 75).PosDef :=
  posDef_of_check Lfull_checked

end Finite979
