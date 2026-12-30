import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Exact new one-cell equations copied from original Q11 query1768 and Q9 query1009 saved nodes. Existing matching equations are reused in the two cover modules. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q11Query1768Cells

theorem cell_000 :
    prefixPortTransitions 3 [] 1 1 1 0 3=[(14,0,0)] := by
  decide

theorem cell_001 :
    prefixPortTransitions 3 [] 1 1 1 1 4=[] := by
  decide

theorem cell_002 :
    prefixPortTransitions 3 [] 1 1 0 1 4=[] := by
  decide

theorem cell_003 :
    prefixPortTransitions 5 [] 1 0 0 0 6=[] := by
  decide

theorem cell_004 :
    prefixPortTransitions 5 [] 1 0 0 1 7=[] := by
  decide

theorem cell_005 :
    prefixPortTransitions 13 [] 0 0 1 0 7=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_006 :
    prefixPortTransitions 9 [] 0 0 0 0 5=[(2,0,0),(2,0,1)] := by
  decide

theorem cell_007 :
    prefixPortTransitions 9 [] 0 0 0 1 6=[(6,1,0),(6,1,1)] := by
  decide

theorem cell_008 :
    prefixPortTransitions 5 [] 1 1 1 0 5=[(14,0,0)] := by
  decide

theorem cell_009 :
    prefixPortTransitions 5 [] 1 1 1 1 6=[] := by
  decide

theorem cell_010 :
    prefixPortTransitions 13 [] 0 0 1 1 8=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_011 :
    prefixPortTransitions 5 [] 0 0 0 0 6=[] := by
  decide

theorem cell_012 :
    prefixPortTransitions 5 [] 0 0 0 1 7=[] := by
  decide

theorem cell_013 :
    prefixPortTransitions 13 [] 0 1 0 0 6=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_014 :
    prefixPortTransitions 9 [] 1 0 1 0 5=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_015 :
    prefixPortTransitions 9 [] 1 0 1 1 6=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_016 :
    prefixPortTransitions 9 [] 1 0 0 0 5=[(1,1,0),(1,1,1)] := by
  decide

theorem cell_017 :
    prefixPortTransitions 9 [] 1 0 0 1 6=[(6,0,0),(6,0,1)] := by
  decide

theorem cell_018 :
    prefixPortTransitions 5 [] 0 1 1 0 5=[(9,1,0),(14,1,0)] := by
  decide

theorem cell_019 :
    prefixPortTransitions 5 [] 0 1 1 1 6=[] := by
  decide

theorem cell_020 :
    prefixPortTransitions 13 [] 0 1 0 1 7=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_021 :
    prefixPortTransitions 5 [] 1 0 1 0 6=[] := by
  decide

theorem cell_022 :
    prefixPortTransitions 5 [] 1 0 1 1 7=[] := by
  decide

theorem cell_023 :
    prefixPortTransitions 9 [] 0 0 1 0 5=[(12,0,0),(12,0,1)] := by
  decide

theorem cell_024 :
    prefixPortTransitions 9 [] 0 0 1 1 6=[(16,1,0),(16,1,1)] := by
  decide

theorem cell_025 :
    prefixPortTransitions 5 [] 1 1 0 0 5=[(4,0,0),(9,0,0)] := by
  decide

theorem cell_026 :
    prefixPortTransitions 5 [] 1 1 0 1 6=[] := by
  decide

theorem cell_027 :
    prefixPortTransitions 5 [] 0 0 1 0 6=[] := by
  decide

theorem cell_028 :
    prefixPortTransitions 5 [] 0 0 1 1 7=[] := by
  decide

theorem cell_029 :
    prefixPortTransitions 5 [] 0 1 0 0 5=[(4,1,0)] := by
  decide

theorem cell_030 :
    prefixPortTransitions 5 [] 0 1 0 1 6=[] := by
  decide

theorem cell_031 :
    prefixPortTransitions 13 [] 1 0 0 0 7=[(2,1,0),(2,1,1)] := by
  decide

theorem cell_032 :
    prefixPortTransitions 13 [] 1 0 0 1 8=[(7,0,0),(7,0,1)] := by
  decide

theorem cell_033 :
    prefixPortTransitions 13 [] 1 1 1 0 6=[(12,1,0),(12,1,1)] := by
  decide

theorem cell_034 :
    prefixPortTransitions 13 [] 1 1 1 1 7=[(17,0,0),(17,0,1)] := by
  decide

theorem cell_035 :
    prefixPortTransitions 2 [] 1 0 1 0 2=[(9,1,0),(9,1,1)] := by
  decide

theorem cell_036 :
    prefixPortTransitions 2 [] 1 0 1 1 3=[] := by
  decide

theorem cell_037 :
    prefixPortTransitions 14 [] 0 0 1 0 3=[] := by
  decide

theorem cell_038 :
    prefixPortTransitions 14 [] 0 0 1 1 4=[] := by
  decide

theorem cell_039 :
    prefixPortTransitions 14 [] 0 1 0 0 2=[] := by
  decide

theorem cell_040 :
    prefixPortTransitions 14 [] 0 1 0 1 3=[] := by
  decide

theorem cell_041 :
    prefixPortTransitions 14 [] 1 0 1 0 3=[] := by
  decide

theorem cell_042 :
    prefixPortTransitions 14 [] 1 0 1 1 4=[] := by
  decide

theorem cell_043 :
    prefixPortTransitions 14 [] 1 1 0 0 2=[] := by
  decide

theorem cell_044 :
    prefixPortTransitions 14 [] 1 1 0 1 3=[] := by
  decide

theorem cell_045 :
    prefixPortTransitions 5 [] 0 0 0 1 0=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_046 :
    prefixPortTransitions 14 [] 0 0 0 0 3=[] := by
  decide

theorem cell_047 :
    prefixPortTransitions 14 [] 0 0 0 1 4=[] := by
  decide

theorem cell_048 :
    prefixPortTransitions 14 [] 0 1 1 0 2=[] := by
  decide

theorem cell_049 :
    prefixPortTransitions 14 [] 0 1 1 1 3=[] := by
  decide

theorem cell_050 :
    prefixPortTransitions 14 [] 1 0 0 0 3=[] := by
  decide

theorem cell_051 :
    prefixPortTransitions 14 [] 1 0 0 1 4=[] := by
  decide

theorem cell_052 :
    prefixPortTransitions 14 [] 1 1 1 0 2=[] := by
  decide

theorem cell_053 :
    prefixPortTransitions 14 [] 1 1 1 1 3=[] := by
  decide

theorem cell_054 :
    prefixPortTransitions 5 [] 1 0 0 1 0=[(7,0,0),(7,0,1)] := by
  decide


#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_000
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_001
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_002
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_003
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_004
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_006
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_007
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_008
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_009
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_011
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_012
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_014
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_015
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_016
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_017
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_018
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_019
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_021
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_022
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_023
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_024
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_025
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_026
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_027
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_028
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_029
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_030
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_037
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_038
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_039
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_040
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_041
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_042
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_043
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_044
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_045
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_046
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_047
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_048
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_049
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_050
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_051
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_052
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_053
#print axioms UniformCapLeftTailDynamics.Q11Query1768Cells.cell_054
end Q11Query1768Cells
end UniformCapLeftTailDynamics
