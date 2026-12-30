import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Exact new one-cell equations from the original B663 Q13 graph and original Q11 empty graphs. Matching accepted or declared Q1768 cells are imported by consumers. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenB663Cells

theorem cell_000 :
    prefixPortTransitions 16 [] 0 0 1 0 7=[(9,1,0),(14,1,0)] := by
  decide

theorem cell_001 :
    prefixPortTransitions 16 [] 0 0 1 1 8=[] := by
  decide

theorem cell_002 :
    prefixPortTransitions 16 [] 1 0 1 0 7=[(14,0,0)] := by
  decide

theorem cell_003 :
    prefixPortTransitions 16 [] 1 0 1 1 8=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_004 :
    prefixPortTransitions 16 [] 0 0 0 0 7=[(4,1,0)] := by
  decide

theorem cell_005 :
    prefixPortTransitions 16 [] 0 0 0 1 8=[(9,0,0),(9,0,1)] := by
  decide

theorem cell_006 :
    prefixPortTransitions 16 [] 1 0 0 0 7=[(4,0,0),(9,0,0)] := by
  decide

theorem cell_007 :
    prefixPortTransitions 16 [] 1 0 0 1 8=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_008 :
    prefixPortTransitions 0 [] 1 0 1 0 1=[] := by
  decide

theorem cell_009 :
    prefixPortTransitions 0 [] 1 0 1 1 2=[] := by
  decide

theorem cell_010 :
    prefixPortTransitions 4 [] 0 0 1 0 3=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_011 :
    prefixPortTransitions 0 [] 1 1 0 0 0=[(4,0,0),(9,0,0)] := by
  decide

theorem cell_012 :
    prefixPortTransitions 0 [] 1 1 0 1 1=[] := by
  decide

theorem cell_013 :
    prefixPortTransitions 4 [] 0 0 1 1 4=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_014 :
    prefixPortTransitions 4 [] 0 1 0 0 2=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_015 :
    prefixPortTransitions 4 [] 0 1 0 1 3=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_016 :
    prefixPortTransitions 9 [] 1 0 0 0 2=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_017 :
    prefixPortTransitions 4 [] 1 0 1 0 3=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_018 :
    prefixPortTransitions 4 [] 1 0 1 1 4=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_019 :
    prefixPortTransitions 10 [] 0 1 1 0 6=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_020 :
    prefixPortTransitions 4 [] 1 1 0 0 2=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_021 :
    prefixPortTransitions 4 [] 1 1 0 1 3=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_022 :
    prefixPortTransitions 10 [] 0 1 1 1 7=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_023 :
    prefixPortTransitions 9 [] 1 0 0 1 3=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_024 :
    prefixPortTransitions 4 [] 0 0 0 0 3=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_025 :
    prefixPortTransitions 4 [] 0 0 0 1 4=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_026 :
    prefixPortTransitions 4 [] 0 1 1 0 2=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_027 :
    prefixPortTransitions 4 [] 0 1 1 1 3=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_028 :
    prefixPortTransitions 9 [] 1 1 1 0 1=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_029 :
    prefixPortTransitions 4 [] 1 0 0 0 3=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_030 :
    prefixPortTransitions 4 [] 1 0 0 1 4=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_031 :
    prefixPortTransitions 4 [] 1 1 1 0 2=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_032 :
    prefixPortTransitions 4 [] 1 1 1 1 3=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_033 :
    prefixPortTransitions 9 [] 1 1 1 1 2=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_034 :
    prefixPortTransitions 7 [] 0 0 0 0 6=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_035 :
    prefixPortTransitions 9 [] 0 0 0 0 2=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_036 :
    prefixPortTransitions 9 [] 0 0 0 1 3=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_037 :
    prefixPortTransitions 9 [] 0 1 1 0 1=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_038 :
    prefixPortTransitions 9 [] 0 1 1 1 2=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_039 :
    prefixPortTransitions 7 [] 0 0 0 1 7=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_040 :
    prefixPortTransitions 9 [] 1 0 1 0 2=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_041 :
    prefixPortTransitions 9 [] 1 0 1 1 3=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_042 :
    prefixPortTransitions 9 [] 1 1 0 0 1=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_043 :
    prefixPortTransitions 9 [] 1 1 0 1 2=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_044 :
    prefixPortTransitions 7 [] 0 1 1 0 5=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_045 :
    prefixPortTransitions 9 [] 0 0 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_046 :
    prefixPortTransitions 9 [] 0 0 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_047 :
    prefixPortTransitions 9 [] 0 1 0 0 1=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_048 :
    prefixPortTransitions 9 [] 0 1 0 1 2=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_049 :
    prefixPortTransitions 7 [] 0 1 1 1 6=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_050 :
    prefixPortTransitions 11 [2] 0 0 0 0 7=[(2,0,0),(2,0,1)] := by
  decide

theorem cell_051 :
    prefixPortTransitions 11 [2] 0 0 0 1 8=[] := by
  decide

theorem cell_052 :
    prefixPortTransitions 11 [6] 0 0 0 0 7=[] := by
  decide

theorem cell_053 :
    prefixPortTransitions 7 [] 1 0 0 0 6=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_054 :
    prefixPortTransitions 7 [] 1 0 0 1 7=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_055 :
    prefixPortTransitions 7 [] 1 1 1 0 5=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_056 :
    prefixPortTransitions 3 [] 1 1 1 0 0=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_057 :
    prefixPortTransitions 3 [] 1 1 1 1 1=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_058 :
    prefixPortTransitions 7 [] 1 1 1 1 6=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_059 :
    prefixPortTransitions 11 [6] 0 0 0 1 8=[(6,1,0),(6,1,1)] := by
  decide

theorem cell_060 :
    prefixPortTransitions 4 [] 0 1 0 0 9=[] := by
  decide

theorem cell_061 :
    prefixPortTransitions 4 [] 1 1 0 0 9=[] := by
  decide

theorem cell_062 :
    prefixPortTransitions 4 [] 0 1 1 0 9=[] := by
  decide

theorem cell_063 :
    prefixPortTransitions 4 [] 1 1 1 0 9=[] := by
  decide


#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_000
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_001
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_002
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_003
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_004
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_005
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_006
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_007
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_008
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_009
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_010
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_011
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_012
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_013
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_014
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_015
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_016
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_017
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_018
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_019
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_020
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_021
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_022
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_023
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_024
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_025
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_026
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_027
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_028
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_029
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_030
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_031
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_032
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_033
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_034
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_035
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_036
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_037
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_038
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_039
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_040
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_041
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_042
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_043
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_044
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_045
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_046
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_047
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_048
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_049
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_050
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_051
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_052
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_053
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_054
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_055
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_056
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_057
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_058
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_059
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_060
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_061
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_062
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_063
end PhaseThirteenB663Cells
end UniformCapLeftTailDynamics
