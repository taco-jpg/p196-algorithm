import P196.Automata.RootLanguages.AdjacentTransferCounts.CharacteristicDefs

/-! Bounded four-by-four characteristic minors, checked by kernel reduction. -/
namespace P196.PaperAdjacentTransferCounts
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem minor_4_0_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,16,17,18]=[] := by
  decide +kernel

theorem minor_4_0_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,17,18]=[0,0,-16,4] := by
  decide +kernel

theorem minor_4_0_4_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,16,18]=[0,64,-16] := by
  decide +kernel

theorem minor_4_0_4_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,16,17]=[0,64] := by
  decide +kernel

theorem minor_4_0_2_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,17,18]=[] := by
  decide +kernel

theorem minor_4_0_2_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,16,18]=[] := by
  decide +kernel

theorem minor_4_0_2_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,16,17]=[] := by
  decide +kernel

theorem minor_4_0_2_4_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,15,18]=[] := by
  decide +kernel

theorem minor_4_0_2_4_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,15,17]=[] := by
  decide +kernel

theorem minor_4_0_1_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,17,18]=[] := by
  decide +kernel

theorem minor_4_0_1_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,16,18]=[] := by
  decide +kernel

theorem minor_4_0_1_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,16,17]=[] := by
  decide +kernel

theorem minor_4_0_1_4_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,15,18]=[] := by
  decide +kernel

theorem minor_4_0_1_4_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,15,17]=[] := by
  decide +kernel

end P196.PaperAdjacentTransferCounts

