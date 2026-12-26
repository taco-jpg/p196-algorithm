import P196.Automata.RootLanguages.AdjacentTransferCounts.CharacteristicDefs

/-! Bounded four-by-four characteristic minors, checked by kernel reduction. -/
namespace P196.PaperAdjacentTransferCounts
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem minor_4_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [15,16,17,18]=[0,0,0,-4,1] := by
  decide +kernel

theorem minor_4_3_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,16,17,18]=[0,0,16,-4] := by
  decide +kernel

theorem minor_4_3_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,17,18]=[] := by
  decide +kernel

theorem minor_4_3_4_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,16,18]=[0,64,0,-4] := by
  decide +kernel

theorem minor_4_3_4_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,16,17]=[0,64,16,4] := by
  decide +kernel

theorem minor_4_2_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,16,17,18]=[] := by
  decide +kernel

theorem minor_4_2_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,17,18]=[0,0,-16,4] := by
  decide +kernel

theorem minor_4_2_4_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,16,18]=[0,64,-16] := by
  decide +kernel

theorem minor_4_2_4_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,16,17]=[0,64] := by
  decide +kernel

theorem minor_4_2_3_6_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,17,18]=[0,64,-16] := by
  decide +kernel

theorem minor_4_2_3_5_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,16,18]=[-256,64] := by
  decide +kernel

theorem minor_4_2_3_5_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,16,17]=[-256] := by
  decide +kernel

theorem minor_4_2_3_4_7 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,15,18]=[-256,0,16] := by
  decide +kernel

theorem minor_4_2_3_4_6 :
    polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,15,17]=[-256,-64,-16] := by
  decide +kernel

end P196.PaperAdjacentTransferCounts

