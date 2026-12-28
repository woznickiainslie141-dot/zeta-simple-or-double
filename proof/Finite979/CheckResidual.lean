/- Generated from the 70-word, 22-detector finite programme by Generate.py. -/
import Finite979.ScoreData

namespace Finite979
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem residual_0 : allPart (checkColumn 22 H B fit residualColumns) 0 5 = true := by decide +kernel

theorem residual_5 : allPart (checkColumn 22 H B fit residualColumns) 5 5 = true := by decide +kernel

theorem residual_10 : allPart (checkColumn 22 H B fit residualColumns) 10 5 = true := by decide +kernel

theorem residual_15 : allPart (checkColumn 22 H B fit residualColumns) 15 5 = true := by decide +kernel

theorem residual_20 : allPart (checkColumn 22 H B fit residualColumns) 20 5 = true := by decide +kernel

theorem residual_25 : allPart (checkColumn 22 H B fit residualColumns) 25 5 = true := by decide +kernel

theorem residual_30 : allPart (checkColumn 22 H B fit residualColumns) 30 5 = true := by decide +kernel

theorem residual_35 : allPart (checkColumn 22 H B fit residualColumns) 35 5 = true := by decide +kernel

theorem residual_40 : allPart (checkColumn 22 H B fit residualColumns) 40 5 = true := by decide +kernel

theorem residual_45 : allPart (checkColumn 22 H B fit residualColumns) 45 5 = true := by decide +kernel

theorem residual_50 : allPart (checkColumn 22 H B fit residualColumns) 50 5 = true := by decide +kernel

theorem residual_55 : allPart (checkColumn 22 H B fit residualColumns) 55 5 = true := by decide +kernel

theorem residual_60 : allPart (checkColumn 22 H B fit residualColumns) 60 5 = true := by decide +kernel

theorem residual_65 : allPart (checkColumn 22 H B fit residualColumns) 65 5 = true := by decide +kernel

theorem residual_checked : allPart (checkColumn 22 H B fit residualColumns) 0 70 = true :=
  (all_join (all_join (all_join residual_0 (all_join residual_5 residual_10)) (all_join (all_join residual_15 residual_20) (all_join residual_25 residual_30))) (all_join (all_join residual_35 (all_join residual_40 residual_45)) (all_join (all_join residual_50 residual_55) (all_join residual_60 residual_65))))

end Finite979
