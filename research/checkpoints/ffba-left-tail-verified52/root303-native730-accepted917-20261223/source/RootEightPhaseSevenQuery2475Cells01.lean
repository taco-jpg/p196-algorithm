import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage

/-! New exact one-cell obligations from the saved Q7 query2475 and Q5 queries142/418 graphs.
Matching existing Query2174 equations are imported without reproving them.
No inverse or checker is executed by the text generator. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedDAGCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q7Query2475Cells01

theorem cell_000 :
    prefixPortTransitions 17 [] 1 0 1 0 8=[(14,0,0)] := by
  decide

theorem cell_001 :
    prefixPortTransitions 17 [] 1 0 1 1 9=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_002 :
    prefixPortTransitions 17 [] 1 1 0 0 7=[] := by
  decide

theorem cell_003 :
    prefixPortTransitions 17 [] 1 1 0 1 8=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_004 :
    prefixPortTransitions 17 [] 0 1 0 0 7=[] := by
  decide

theorem cell_005 :
    prefixPortTransitions 17 [] 0 1 0 1 8=[(9,0,0),(9,0,1)] := by
  decide

theorem cell_006 :
    prefixPortTransitions 17 [] 0 1 1 0 7=[] := by
  decide

theorem cell_007 :
    prefixPortTransitions 17 [] 0 1 1 1 8=[] := by
  decide

theorem cell_008 :
    prefixPortTransitions 17 [] 0 0 1 0 8=[(9,1,0),(14,1,0)] := by
  decide

theorem cell_009 :
    prefixPortTransitions 17 [] 0 0 1 1 9=[] := by
  decide

theorem cell_010 :
    prefixPortTransitions 17 [] 0 0 0 0 8=[(4,1,0)] := by
  decide

theorem cell_011 :
    prefixPortTransitions 17 [] 0 0 0 1 9=[(9,0,0),(9,0,1)] := by
  decide

theorem cell_012 :
    prefixPortTransitions 17 [] 1 1 1 0 7=[] := by
  decide

theorem cell_013 :
    prefixPortTransitions 17 [] 1 1 1 1 8=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_014 :
    prefixPortTransitions 17 [] 1 0 0 0 8=[(4,0,0),(9,0,0)] := by
  decide

theorem cell_015 :
    prefixPortTransitions 17 [] 1 0 0 1 9=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_016 :
    prefixPortTransitions 15 [] 1 0 0 0 7=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_017 :
    prefixPortTransitions 15 [] 1 0 0 1 8=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_018 :
    prefixPortTransitions 10 [] 1 0 1 0 3=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_019 :
    prefixPortTransitions 15 [] 1 1 1 0 6=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_020 :
    prefixPortTransitions 15 [] 1 1 1 1 7=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_021 :
    prefixPortTransitions 10 [] 1 0 1 1 4=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_022 :
    prefixPortTransitions 15 [] 0 0 0 0 7=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_023 :
    prefixPortTransitions 15 [] 0 0 0 1 8=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_024 :
    prefixPortTransitions 10 [] 1 1 0 0 2=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_025 :
    prefixPortTransitions 15 [] 0 1 1 0 6=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_026 :
    prefixPortTransitions 15 [] 0 1 1 1 7=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_027 :
    prefixPortTransitions 10 [] 1 1 0 1 3=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_028 :
    prefixPortTransitions 15 [] 1 0 0 0 9=[(2,1,0),(2,1,1)] := by
  decide

theorem cell_029 :
    prefixPortTransitions 10 [] 1 0 0 0 3=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_030 :
    prefixPortTransitions 10 [] 1 0 0 1 4=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_031 :
    prefixPortTransitions 10 [] 1 1 1 0 2=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_032 :
    prefixPortTransitions 10 [] 1 1 1 1 3=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_033 :
    prefixPortTransitions 15 [] 1 1 1 0 8=[(12,1,0),(12,1,1)] := by
  decide

theorem cell_034 :
    prefixPortTransitions 15 [] 0 0 1 0 7=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_035 :
    prefixPortTransitions 15 [] 0 0 1 1 8=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_036 :
    prefixPortTransitions 10 [] 0 0 0 0 3=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_037 :
    prefixPortTransitions 15 [] 0 1 0 0 6=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_038 :
    prefixPortTransitions 15 [] 0 1 0 1 7=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_039 :
    prefixPortTransitions 10 [] 0 0 0 1 4=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_040 :
    prefixPortTransitions 15 [] 1 0 1 0 7=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_041 :
    prefixPortTransitions 15 [] 1 0 1 1 8=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_042 :
    prefixPortTransitions 10 [] 0 1 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_043 :
    prefixPortTransitions 15 [] 1 1 0 0 6=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_044 :
    prefixPortTransitions 15 [] 1 1 0 1 7=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_045 :
    prefixPortTransitions 10 [] 0 1 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_046 :
    prefixPortTransitions 15 [] 1 1 1 1 9=[(17,0,0),(17,0,1)] := by
  decide

theorem cell_047 :
    prefixPortTransitions 12 [] 1 0 1 0 4=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_048 :
    prefixPortTransitions 15 [] 0 1 1 0 8=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_049 :
    prefixPortTransitions 15 [] 0 1 1 1 9=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_050 :
    prefixPortTransitions 12 [] 1 0 1 1 5=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_051 :
    prefixPortTransitions 15 [] 0 0 1 0 9=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_052 :
    prefixPortTransitions 15 [] 1 0 1 0 9=[(12,1,0),(12,1,1)] := by
  decide

theorem cell_053 :
    prefixPortTransitions 12 [] 1 1 0 0 3=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_054 :
    prefixPortTransitions 10 [] 0 0 1 0 3=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_055 :
    prefixPortTransitions 10 [] 0 0 1 1 4=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_056 :
    prefixPortTransitions 10 [] 0 1 0 0 2=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_057 :
    prefixPortTransitions 10 [] 0 1 0 1 3=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_058 :
    prefixPortTransitions 15 [] 0 1 0 0 8=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_059 :
    prefixPortTransitions 15 [] 0 1 0 1 9=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_060 :
    prefixPortTransitions 12 [] 1 1 0 1 4=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_061 :
    prefixPortTransitions 15 [] 0 0 0 0 9=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_062 :
    prefixPortTransitions 12 [] 0 0 1 0 4=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_063 :
    prefixPortTransitions 12 [] 0 0 1 1 5=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_064 :
    prefixPortTransitions 12 [] 0 1 0 0 3=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_065 :
    prefixPortTransitions 12 [] 0 1 0 1 4=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_066 :
    prefixPortTransitions 12 [] 1 0 0 0 4=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_067 :
    prefixPortTransitions 12 [] 1 0 0 1 5=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_068 :
    prefixPortTransitions 12 [] 1 1 1 0 3=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_069 :
    prefixPortTransitions 12 [] 1 1 1 1 4=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_070 :
    prefixPortTransitions 12 [] 0 0 0 0 4=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_071 :
    prefixPortTransitions 12 [] 0 0 0 1 5=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_072 :
    prefixPortTransitions 12 [] 0 1 1 0 3=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_073 :
    prefixPortTransitions 12 [] 0 1 1 1 4=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_074 :
    prefixPortTransitions 4 [] 0 1 0 0 4=[(4,1,0)] := by
  decide

theorem cell_075 :
    prefixPortTransitions 4 [] 0 1 0 1 5=[] := by
  decide

#print axioms cell_000
#print axioms cell_001
#print axioms cell_002
#print axioms cell_003
#print axioms cell_004
#print axioms cell_005
#print axioms cell_006
#print axioms cell_007
#print axioms cell_008
#print axioms cell_009
#print axioms cell_010
#print axioms cell_011
#print axioms cell_012
#print axioms cell_013
#print axioms cell_014
#print axioms cell_015
#print axioms cell_016
#print axioms cell_017
#print axioms cell_018
#print axioms cell_019
#print axioms cell_020
#print axioms cell_021
#print axioms cell_022
#print axioms cell_023
#print axioms cell_024
#print axioms cell_025
#print axioms cell_026
#print axioms cell_027
#print axioms cell_028
#print axioms cell_029
#print axioms cell_030
#print axioms cell_031
#print axioms cell_032
#print axioms cell_033
#print axioms cell_034
#print axioms cell_035
#print axioms cell_036
#print axioms cell_037
#print axioms cell_038
#print axioms cell_039
#print axioms cell_040
#print axioms cell_041
#print axioms cell_042
#print axioms cell_043
#print axioms cell_044
#print axioms cell_045
#print axioms cell_046
#print axioms cell_047
#print axioms cell_048
#print axioms cell_049
#print axioms cell_050
#print axioms cell_051
#print axioms cell_052
#print axioms cell_053
#print axioms cell_054
#print axioms cell_055
#print axioms cell_056
#print axioms cell_057
#print axioms cell_058
#print axioms cell_059
#print axioms cell_060
#print axioms cell_061
#print axioms cell_062
#print axioms cell_063
#print axioms cell_064
#print axioms cell_065
#print axioms cell_066
#print axioms cell_067
#print axioms cell_068
#print axioms cell_069
#print axioms cell_070
#print axioms cell_071
#print axioms cell_072
#print axioms cell_073
#print axioms cell_074
#print axioms cell_075

end Q7Query2475Cells01
end UniformCapLeftTailDynamics
