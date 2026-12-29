import HCParityQuietCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcRiskHPart1 : List (Fin HCGraphHCount × Fin 2) := [(63,0),(63,1),(64,0),(64,1),(68,0),(68,1),(72,0),(72,1),(158,0),(158,1),(161,0),(161,1),(162,0),(162,1),(163,0),(163,1)]
def hcRiskHPart2 : List (Fin HCGraphHCount × Fin 2) := [(171,0),(171,1),(236,0),(236,1),(237,0),(237,1),(238,0),(238,1),(239,0),(239,1),(303,0),(303,1),(304,0),(304,1),(305,0),(305,1)]
def hcRiskHPart3 : List (Fin HCGraphHCount × Fin 2) := [(307,0),(307,1),(308,0),(308,1),(357,0),(357,1),(360,0),(360,1),(402,0),(402,1),(403,0),(403,1),(404,0),(404,1),(405,0),(405,1)]
def hcRiskHPart4 : List (Fin HCGraphHCount × Fin 2) := [(406,0),(406,1),(407,0),(407,1),(408,0),(408,1),(409,0),(409,1),(424,0),(424,1),(606,0),(606,1),(607,0),(607,1),(608,0),(608,1)]
def hcRiskHPart5 : List (Fin HCGraphHCount × Fin 2) := [(609,0),(609,1),(611,0),(611,1),(612,0),(612,1),(613,0),(613,1),(614,0),(614,1),(617,0),(617,1),(751,0),(751,1),(799,0),(799,1)]
def hcRiskHPart6 : List (Fin HCGraphHCount × Fin 2) := [(800,0),(800,1),(801,0),(801,1),(802,0),(802,1),(803,0),(803,1),(804,0),(804,1),(805,0),(805,1),(806,0),(806,1),(811,0),(811,1)]
def hcRiskHPart7 : List (Fin HCGraphHCount × Fin 2) := [(815,0),(815,1),(816,0),(816,1),(817,0),(817,1),(831,0),(831,1),(903,0),(903,1),(904,0),(904,1),(957,0),(957,1),(958,0),(958,1)]
def hcRiskHPart8 : List (Fin HCGraphHCount × Fin 2) := [(959,0),(959,1),(960,0),(960,1),(961,0),(961,1),(962,0),(962,1),(963,0),(963,1),(964,0),(964,1),(965,0),(965,1),(966,0),(966,1)]
def hcRiskHPart9 : List (Fin HCGraphHCount × Fin 2) := [(967,0),(967,1),(973,0),(973,1),(976,0),(976,1),(982,0),(982,1),(983,0),(983,1),(986,0),(986,1),(994,0),(994,1),(1131,0),(1131,1)]
def hcRiskHPart10 : List (Fin HCGraphHCount × Fin 2) := [(1132,0),(1132,1),(1133,0),(1133,1),(1134,0),(1134,1),(1135,0),(1135,1),(1136,0),(1136,1),(1137,0),(1137,1),(1138,0),(1138,1),(1139,0),(1139,1)]
def hcRiskHPart11 : List (Fin HCGraphHCount × Fin 2) := [(1140,0),(1140,1),(1144,0),(1144,1),(1145,0),(1145,1),(1148,0),(1148,1),(1156,0),(1156,1),(1158,0),(1158,1),(1163,0),(1163,1),(1308,0),(1308,1)]
def hcRiskHPart12 : List (Fin HCGraphHCount × Fin 2) := [(1309,0),(1309,1),(1310,0),(1310,1),(1311,0),(1311,1),(1312,0),(1312,1),(1313,0),(1313,1),(1314,0),(1314,1),(1315,0),(1315,1),(1318,0),(1318,1)]
def hcRiskHPart13 : List (Fin HCGraphHCount × Fin 2) := [(1319,0),(1319,1),(1322,0),(1322,1),(1323,0),(1323,1),(1326,0),(1326,1),(1332,0),(1332,1),(1418,0),(1418,1),(1419,0),(1419,1),(1424,0),(1424,1)]
def hcRiskHPart14 : List (Fin HCGraphHCount × Fin 2) := [(1464,0),(1464,1),(1465,0),(1465,1),(1468,0),(1468,1),(1471,0),(1471,1),(1472,0),(1472,1),(1477,0),(1477,1),(1572,0),(1572,1),(1619,0),(1619,1)]
def hcRiskHPart15 : List (Fin HCGraphHCount × Fin 2) := [(1621,0),(1621,1),(1624,0),(1624,1),(1625,0),(1625,1),(1626,0),(1626,1),(1629,0),(1629,1),(1635,0),(1635,1),(1636,0),(1636,1),(1638,0),(1638,1)]
def hcRiskHPart16 : List (Fin HCGraphHCount × Fin 2) := [(1640,0),(1640,1),(1757,0),(1757,1),(1758,0),(1758,1),(1785,0),(1785,1),(1807,0),(1807,1)]
def hcRiskHPairs : List (Fin HCGraphHCount × Fin 2) := hcRiskHPart1 ++ hcRiskHPart2 ++ hcRiskHPart3 ++ hcRiskHPart4 ++ hcRiskHPart5 ++ hcRiskHPart6 ++ hcRiskHPart7 ++ hcRiskHPart8 ++ hcRiskHPart9 ++ hcRiskHPart10 ++ hcRiskHPart11 ++ hcRiskHPart12 ++ hcRiskHPart13 ++ hcRiskHPart14 ++ hcRiskHPart15 ++ hcRiskHPart16

def HCParityHSelectGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  (hcParitySupportHData i r).1=0 ∨ (hcGraphHNode i).2.2∈hcQuietHPrefixes ∨ (i,r)∈hcRiskHPairs
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHSelectGate i r) := by
  unfold HCParityHSelectGate; infer_instance
def HCParityHJointGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  HCParitySupportHGate i r ∧ HCParityHSelectGate i r
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHJointGate i r) := by
  unfold HCParityHJointGate; infer_instance
theorem hc_H_select_sound (i : Fin HCGraphHCount) (r : Fin 2)
    (hRisk : ∀ x∈hcRiskHPairs, HCParityHCompatGate x.1 x.2)
    (hg : HCParityHSelectGate i r) : HCParityHCompatGate i r := by
  rcases hg with h0|hq|hr
  · exact Or.inl h0
  · exact Or.inr (Or.inl hq)
  · exact hRisk (i,r) hr
#print axioms hc_H_select_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
