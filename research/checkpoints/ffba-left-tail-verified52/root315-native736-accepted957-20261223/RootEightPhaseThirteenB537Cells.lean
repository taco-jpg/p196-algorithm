import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Exact new one-cell equations copied from the original B537 Q13/Q11 saved graphs. Matching established current954 equations and shared pending node facts are imported. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenB537Cells

theorem cell_000 :
    prefixPortTransitions 12 [] 1 1 0 0 1=[] := by
  decide

theorem cell_001 :
    prefixPortTransitions 12 [] 1 1 0 1 2=[] := by
  decide

theorem cell_002 :
    prefixPortTransitions 12 [] 0 1 1 0 1=[] := by
  decide

theorem cell_003 :
    prefixPortTransitions 12 [] 0 1 1 1 2=[] := by
  decide

theorem cell_004 :
    prefixPortTransitions 12 [] 0 1 0 0 1=[] := by
  decide

theorem cell_005 :
    prefixPortTransitions 12 [] 0 1 0 1 2=[] := by
  decide

theorem cell_006 :
    prefixPortTransitions 12 [] 1 1 1 0 1=[] := by
  decide

theorem cell_007 :
    prefixPortTransitions 12 [] 1 1 1 1 2=[] := by
  decide

theorem cell_008 :
    prefixPortTransitions 9 [] 0 0 0 0 7=[(1,0,0),(1,0,1)] := by
  decide

theorem cell_009 :
    prefixPortTransitions 9 [] 0 0 0 1 8=[(5,1,0),(5,1,1)] := by
  decide

theorem cell_010 :
    prefixPortTransitions 15 [] 1 0 0 0 8=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_011 :
    prefixPortTransitions 9 [] 0 1 1 0 6=[(11,0,0),(11,0,1)] := by
  decide

theorem cell_012 :
    prefixPortTransitions 9 [] 0 1 1 1 7=[(15,1,0),(15,1,1)] := by
  decide

theorem cell_013 :
    prefixPortTransitions 15 [] 1 0 0 1 9=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_014 :
    prefixPortTransitions 16 [] 0 0 1 0 8=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_015 :
    prefixPortTransitions 9 [] 1 0 0 0 7=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_016 :
    prefixPortTransitions 9 [] 1 0 0 1 8=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_017 :
    prefixPortTransitions 15 [] 1 1 1 0 7=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_018 :
    prefixPortTransitions 9 [] 1 1 1 0 6=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_019 :
    prefixPortTransitions 9 [] 1 1 1 1 7=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_020 :
    prefixPortTransitions 15 [] 1 1 1 1 8=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_021 :
    prefixPortTransitions 16 [] 0 0 1 1 9=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_022 :
    prefixPortTransitions 9 [] 0 0 1 0 7=[(11,0,0),(11,0,1)] := by
  decide

theorem cell_023 :
    prefixPortTransitions 9 [] 0 0 1 1 8=[(15,1,0),(15,1,1)] := by
  decide

theorem cell_024 :
    prefixPortTransitions 15 [] 0 0 0 0 8=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_025 :
    prefixPortTransitions 9 [] 0 1 0 0 6=[(1,0,0),(1,0,1)] := by
  decide

theorem cell_026 :
    prefixPortTransitions 9 [] 0 1 0 1 7=[(5,1,0),(5,1,1)] := by
  decide

theorem cell_027 :
    prefixPortTransitions 15 [] 0 0 0 1 9=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_028 :
    prefixPortTransitions 16 [] 0 1 0 0 7=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_029 :
    prefixPortTransitions 9 [] 1 0 1 0 7=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_030 :
    prefixPortTransitions 9 [] 1 0 1 1 8=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_031 :
    prefixPortTransitions 9 [] 1 1 0 0 6=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_032 :
    prefixPortTransitions 9 [] 1 1 0 1 7=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_033 :
    prefixPortTransitions 16 [] 0 1 0 1 8=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_034 :
    prefixPortTransitions 5 [] 0 0 1 0 1=[(12,0,0),(12,0,1)] := by
  decide

theorem cell_035 :
    prefixPortTransitions 15 [] 1 0 1 0 8=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_036 :
    prefixPortTransitions 15 [] 1 0 1 1 9=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_037 :
    prefixPortTransitions 16 [] 1 0 1 0 8=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_038 :
    prefixPortTransitions 15 [] 1 1 0 0 7=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_039 :
    prefixPortTransitions 15 [] 1 1 0 1 8=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_040 :
    prefixPortTransitions 16 [] 1 0 1 1 9=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_041 :
    prefixPortTransitions 15 [] 0 0 1 0 8=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_042 :
    prefixPortTransitions 15 [] 0 0 1 1 9=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_043 :
    prefixPortTransitions 16 [] 1 1 0 0 7=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_044 :
    prefixPortTransitions 15 [] 0 1 0 0 7=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_045 :
    prefixPortTransitions 15 [] 0 1 0 1 8=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_046 :
    prefixPortTransitions 16 [] 1 1 0 1 8=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_047 :
    prefixPortTransitions 5 [] 0 0 1 1 2=[(16,1,0),(16,1,1)] := by
  decide

theorem cell_048 :
    prefixPortTransitions 3 [] 0 0 0 0 2=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_049 :
    prefixPortTransitions 16 [] 0 0 0 0 8=[(4,0,0),(4,0,1)] := by
  decide

theorem cell_050 :
    prefixPortTransitions 16 [] 0 0 0 1 9=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_051 :
    prefixPortTransitions 16 [] 0 1 1 0 7=[(14,0,0),(14,0,1)] := by
  decide

theorem cell_052 :
    prefixPortTransitions 16 [] 0 1 1 1 8=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_053 :
    prefixPortTransitions 5 [] 0 1 0 0 0=[(2,0,0),(2,0,1)] := by
  decide

theorem cell_054 :
    prefixPortTransitions 16 [] 1 0 0 0 8=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_055 :
    prefixPortTransitions 16 [] 1 0 0 1 9=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_056 :
    prefixPortTransitions 16 [] 1 1 1 0 7=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_057 :
    prefixPortTransitions 16 [] 1 1 1 1 8=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_058 :
    prefixPortTransitions 5 [] 0 1 0 1 1=[(6,1,0),(6,1,1)] := by
  decide

theorem cell_059 :
    prefixPortTransitions 3 [] 0 0 0 1 3=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_060 :
    prefixPortTransitions 10 [] 0 0 0 0 8=[(1,0,0),(1,0,1)] := by
  decide

theorem cell_061 :
    prefixPortTransitions 5 [] 1 0 1 0 1=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_062 :
    prefixPortTransitions 5 [] 1 0 1 1 2=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_063 :
    prefixPortTransitions 3 [] 0 1 1 0 1=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_064 :
    prefixPortTransitions 5 [] 1 1 0 0 0=[(1,1,0),(1,1,1)] := by
  decide

theorem cell_065 :
    prefixPortTransitions 5 [] 1 1 0 1 1=[(6,0,0),(6,0,1)] := by
  decide

theorem cell_066 :
    prefixPortTransitions 3 [] 0 1 1 1 2=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_067 :
    prefixPortTransitions 10 [] 0 0 0 1 9=[(5,1,0),(5,1,1)] := by
  decide

theorem cell_068 :
    prefixPortTransitions 5 [] 0 0 0 0 1=[(2,0,0),(2,0,1)] := by
  decide

theorem cell_069 :
    prefixPortTransitions 5 [] 0 0 0 1 2=[(6,1,0),(6,1,1)] := by
  decide

theorem cell_070 :
    prefixPortTransitions 3 [] 1 0 0 0 2=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_071 :
    prefixPortTransitions 5 [] 0 1 1 0 0=[(12,0,0),(12,0,1)] := by
  decide

theorem cell_072 :
    prefixPortTransitions 5 [] 0 1 1 1 1=[(16,1,0),(16,1,1)] := by
  decide

theorem cell_073 :
    prefixPortTransitions 3 [] 1 0 0 1 3=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_074 :
    prefixPortTransitions 10 [] 0 1 1 0 7=[(11,0,0),(11,0,1)] := by
  decide

theorem cell_075 :
    prefixPortTransitions 5 [] 1 0 0 0 1=[(1,1,0),(1,1,1)] := by
  decide

theorem cell_076 :
    prefixPortTransitions 5 [] 1 0 0 1 2=[(6,0,0),(6,0,1)] := by
  decide

theorem cell_077 :
    prefixPortTransitions 3 [] 1 1 1 0 1=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_078 :
    prefixPortTransitions 5 [] 1 1 1 0 0=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_079 :
    prefixPortTransitions 5 [] 1 1 1 1 1=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_080 :
    prefixPortTransitions 3 [] 1 1 1 1 2=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_081 :
    prefixPortTransitions 10 [] 0 1 1 1 8=[(15,1,0),(15,1,1)] := by
  decide

theorem cell_082 :
    prefixPortTransitions 3 [] 0 0 1 0 2=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_083 :
    prefixPortTransitions 3 [] 0 0 1 1 3=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_084 :
    prefixPortTransitions 10 [] 1 0 0 0 8=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_085 :
    prefixPortTransitions 3 [] 0 1 0 0 1=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_086 :
    prefixPortTransitions 3 [] 0 1 0 1 2=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_087 :
    prefixPortTransitions 10 [] 1 0 0 1 9=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_088 :
    prefixPortTransitions 3 [] 1 0 1 0 2=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_089 :
    prefixPortTransitions 3 [] 1 0 1 1 3=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_090 :
    prefixPortTransitions 10 [] 1 1 1 0 7=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_091 :
    prefixPortTransitions 3 [] 1 1 0 0 1=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_092 :
    prefixPortTransitions 3 [] 1 1 0 1 2=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_093 :
    prefixPortTransitions 10 [] 1 1 1 1 8=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_094 :
    prefixPortTransitions 14 [] 0 1 1 0 3=[] := by
  decide

theorem cell_095 :
    prefixPortTransitions 14 [] 0 1 1 1 4=[] := by
  decide

theorem cell_096 :
    prefixPortTransitions 14 [] 0 1 0 0 3=[] := by
  decide

theorem cell_097 :
    prefixPortTransitions 14 [] 0 1 0 1 4=[] := by
  decide

theorem cell_098 :
    prefixPortTransitions 14 [] 1 1 1 0 3=[] := by
  decide

theorem cell_099 :
    prefixPortTransitions 14 [] 1 1 1 1 4=[] := by
  decide

theorem cell_100 :
    prefixPortTransitions 14 [] 1 1 0 0 3=[] := by
  decide

theorem cell_101 :
    prefixPortTransitions 14 [] 1 1 0 1 4=[] := by
  decide

theorem cell_102 :
    prefixPortTransitions 10 [] 0 0 1 0 6=[(12,0,0),(12,0,1)] := by
  decide

theorem cell_103 :
    prefixPortTransitions 10 [] 0 0 1 1 7=[(16,1,0),(16,1,1)] := by
  decide

theorem cell_104 :
    prefixPortTransitions 10 [] 0 1 0 0 5=[(2,0,0),(2,0,1)] := by
  decide

theorem cell_105 :
    prefixPortTransitions 10 [] 0 1 0 1 6=[(6,1,0),(6,1,1)] := by
  decide

theorem cell_106 :
    prefixPortTransitions 10 [] 1 0 1 0 6=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_107 :
    prefixPortTransitions 10 [] 1 0 1 1 7=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_108 :
    prefixPortTransitions 10 [] 1 1 0 0 5=[(1,1,0),(1,1,1)] := by
  decide

theorem cell_109 :
    prefixPortTransitions 10 [] 1 1 0 1 6=[(6,0,0),(6,0,1)] := by
  decide

theorem cell_110 :
    prefixPortTransitions 8 [] 1 0 1 0 1=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_111 :
    prefixPortTransitions 8 [] 1 0 1 1 2=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_112 :
    prefixPortTransitions 8 [] 1 1 0 0 0=[(3,0,0),(3,0,1)] := by
  decide

theorem cell_113 :
    prefixPortTransitions 8 [] 1 1 0 1 1=[(7,1,0),(7,1,1)] := by
  decide

theorem cell_114 :
    prefixPortTransitions 8 [] 0 0 1 0 1=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_115 :
    prefixPortTransitions 8 [] 0 0 1 1 2=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_116 :
    prefixPortTransitions 8 [] 0 1 0 0 0=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_117 :
    prefixPortTransitions 8 [] 0 1 0 1 1=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_118 :
    prefixPortTransitions 8 [] 1 1 1 0 0=[(13,0,0),(13,0,1)] := by
  decide

theorem cell_119 :
    prefixPortTransitions 8 [] 1 1 1 1 1=[(17,1,0),(17,1,1)] := by
  decide

theorem cell_120 :
    prefixPortTransitions 8 [] 0 0 0 0 1=[(3,1,0),(3,1,1)] := by
  decide

theorem cell_121 :
    prefixPortTransitions 8 [] 0 0 0 1 2=[(8,0,0),(8,0,1)] := by
  decide

theorem cell_122 :
    prefixPortTransitions 8 [] 0 1 1 0 0=[(13,1,0),(13,1,1)] := by
  decide

theorem cell_123 :
    prefixPortTransitions 8 [] 0 1 1 1 1=[(18,0,0),(18,0,1)] := by
  decide

theorem cell_124 :
    prefixPortTransitions 10 [] 0 1 1 0 0=[] := by
  decide

theorem cell_125 :
    prefixPortTransitions 10 [] 0 1 1 1 1=[] := by
  decide

theorem cell_126 :
    prefixPortTransitions 8 [] 0 0 1 0 7=[(10,1,0),(10,1,1)] := by
  decide

theorem cell_127 :
    prefixPortTransitions 8 [] 0 0 1 1 8=[(15,0,0),(15,0,1)] := by
  decide

theorem cell_128 :
    prefixPortTransitions 8 [] 0 0 0 0 7=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_129 :
    prefixPortTransitions 8 [] 0 0 0 1 8=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_130 :
    prefixPortTransitions 10 [] 1 0 0 0 1=[(4,0,0),(9,0,0)] := by
  decide

theorem cell_131 :
    prefixPortTransitions 8 [] 1 0 1 0 7=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_132 :
    prefixPortTransitions 8 [] 1 0 1 1 8=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_133 :
    prefixPortTransitions 8 [] 1 1 0 0 6=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_134 :
    prefixPortTransitions 8 [] 1 1 0 1 7=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_135 :
    prefixPortTransitions 10 [] 1 0 0 1 2=[(8,1,0),(8,1,1)] := by
  decide

theorem cell_136 :
    prefixPortTransitions 5 [] 1 0 1 0 4=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_137 :
    prefixPortTransitions 10 [] 1 1 1 0 0=[] := by
  decide

theorem cell_138 :
    prefixPortTransitions 8 [] 1 0 0 0 7=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_139 :
    prefixPortTransitions 8 [] 1 0 0 1 8=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_140 :
    prefixPortTransitions 8 [] 1 1 1 0 6=[(10,0,0),(10,0,1)] := by
  decide

theorem cell_141 :
    prefixPortTransitions 8 [] 1 1 1 1 7=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_142 :
    prefixPortTransitions 10 [] 1 1 1 1 1=[(18,1,0),(18,1,1)] := by
  decide

theorem cell_143 :
    prefixPortTransitions 5 [] 1 0 1 1 5=[(14,1,0),(14,1,1)] := by
  decide

theorem cell_144 :
    prefixPortTransitions 4 [] 1 0 1 0 0=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_145 :
    prefixPortTransitions 10 [] 0 0 0 0 1=[(4,1,0)] := by
  decide

theorem cell_146 :
    prefixPortTransitions 8 [] 0 1 0 0 6=[(0,1,0),(0,1,1)] := by
  decide

theorem cell_147 :
    prefixPortTransitions 8 [] 0 1 0 1 7=[(5,0,0),(5,0,1)] := by
  decide

theorem cell_148 :
    prefixPortTransitions 10 [] 0 0 0 1 2=[(9,0,0),(9,0,1)] := by
  decide

theorem cell_149 :
    prefixPortTransitions 5 [] 1 1 0 0 3=[(0,0,0),(0,0,1)] := by
  decide

theorem cell_150 :
    prefixPortTransitions 5 [] 1 1 0 1 4=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_151 :
    prefixPortTransitions 4 [] 1 0 1 1 1=[(16,0,0),(16,0,1)] := by
  decide

theorem cell_152 :
    prefixPortTransitions 0 [] 1 0 0 1 0=[(4,1,0),(4,1,1)] := by
  decide

theorem cell_153 :
    prefixPortTransitions 6 [] 1 0 1 0 2=[(11,1,0),(11,1,1)] := by
  decide

theorem cell_154 :
    prefixPortTransitions 6 [] 1 0 1 1 3=[(16,0,0),(16,0,1)] := by
  decide


#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_000
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_001
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_002
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_003
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_004
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_005
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_006
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_007
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_008
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_009
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_010
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_011
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_012
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_013
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_014
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_015
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_016
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_017
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_018
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_019
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_020
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_021
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_022
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_023
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_024
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_025
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_026
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_027
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_028
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_029
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_030
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_031
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_032
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_033
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_034
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_035
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_036
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_037
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_038
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_039
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_040
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_041
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_042
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_043
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_044
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_045
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_046
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_047
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_048
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_049
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_050
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_051
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_052
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_053
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_054
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_055
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_056
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_057
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_058
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_059
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_060
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_061
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_062
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_063
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_064
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_065
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_066
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_067
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_068
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_069
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_070
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_071
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_072
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_073
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_074
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_075
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_076
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_077
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_078
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_079
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_080
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_081
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_082
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_083
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_084
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_085
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_086
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_087
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_088
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_089
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_090
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_091
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_092
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_093
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_094
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_095
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_096
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_097
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_098
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_099
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_100
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_101
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_102
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_103
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_104
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_105
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_106
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_107
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_108
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_109
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_110
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_111
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_112
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_113
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_114
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_115
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_116
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_117
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_118
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_119
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_120
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_121
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_122
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_123
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_124
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_125
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_126
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_127
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_128
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_129
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_130
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_131
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_132
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_133
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_134
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_135
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_136
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_137
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_138
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_139
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_140
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_141
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_142
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_143
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_144
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_145
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_146
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_147
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_148
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_149
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_150
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_151
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_152
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_153
#print axioms UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_154
end PhaseThirteenB537Cells
end UniformCapLeftTailDynamics
