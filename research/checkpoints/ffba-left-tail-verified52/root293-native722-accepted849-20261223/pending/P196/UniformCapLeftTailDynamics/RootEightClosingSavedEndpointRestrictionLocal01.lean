import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionShared

/-! Shared one-cell equations copied from the fixed saved DAGs.
No recursive inverse or terminal filter is evaluated by a local equation.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage ClosingSavedEndpointRestrictionShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionLocal01

theorem localEdges_0000 :
    prefixPortTransitions 0 [] 0 0 0 0 0=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0001 :
    prefixPortTransitions 0 [] 0 0 0 1 0=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0002 :
    prefixPortTransitions 0 [] 0 0 0 1 1=[] := by
  decide

theorem localEdges_0003 :
    prefixPortTransitions 0 [] 0 0 1 1 0=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0004 :
    prefixPortTransitions 0 [] 0 1 0 1 0=[(4,1,1)] := by
  decide

theorem localEdges_0005 :
    prefixPortTransitions 0 [] 0 1 1 1 0=[(9,1,1),(14,1,1)] := by
  decide

theorem localEdges_0006 :
    prefixPortTransitions 0 [] 1 0 0 0 0=[] := by
  decide

theorem localEdges_0007 :
    prefixPortTransitions 0 [] 1 0 0 1 0=[(4,1,0),(4,1,1)] := by
  decide

theorem localEdges_0008 :
    prefixPortTransitions 0 [] 1 0 0 1 1=[] := by
  decide

theorem localEdges_0009 :
    prefixPortTransitions 0 [] 1 0 1 0 0=[(9,1,0),(9,1,1)] := by
  decide

theorem localEdges_0010 :
    prefixPortTransitions 0 [] 1 0 1 0 1=[] := by
  decide

theorem localEdges_0011 :
    prefixPortTransitions 0 [] 1 0 1 1 0=[(14,1,0),(14,1,1)] := by
  decide

theorem localEdges_0012 :
    prefixPortTransitions 0 [] 1 0 1 1 1=[] := by
  decide

theorem localEdges_0013 :
    prefixPortTransitions 0 [] 1 0 1 1 2=[] := by
  decide

theorem localEdges_0014 :
    prefixPortTransitions 0 [] 1 1 0 0 0=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0015 :
    prefixPortTransitions 0 [] 1 1 0 1 0=[(4,0,1),(9,0,1)] := by
  decide

theorem localEdges_0016 :
    prefixPortTransitions 0 [] 1 1 0 1 1=[] := by
  decide

theorem localEdges_0017 :
    prefixPortTransitions 0 [] 1 1 1 1 0=[(14,0,1)] := by
  decide

theorem localEdges_0018 :
    prefixPortTransitions 1 [] 0 0 0 0 2=[] := by
  decide

theorem localEdges_0019 :
    prefixPortTransitions 1 [] 0 0 0 1 3=[] := by
  decide

theorem localEdges_0020 :
    prefixPortTransitions 1 [] 0 0 1 0 2=[] := by
  decide

theorem localEdges_0021 :
    prefixPortTransitions 1 [] 0 0 1 1 3=[] := by
  decide

theorem localEdges_0022 :
    prefixPortTransitions 1 [] 0 1 0 0 1=[(4,1,0)] := by
  decide

theorem localEdges_0023 :
    prefixPortTransitions 1 [] 0 1 0 1 2=[] := by
  decide

theorem localEdges_0024 :
    prefixPortTransitions 1 [] 0 1 1 0 1=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0025 :
    prefixPortTransitions 1 [] 0 1 1 1 2=[] := by
  decide

theorem localEdges_0026 :
    prefixPortTransitions 1 [] 1 0 0 0 2=[] := by
  decide

theorem localEdges_0027 :
    prefixPortTransitions 1 [] 1 0 0 1 3=[] := by
  decide

theorem localEdges_0028 :
    prefixPortTransitions 1 [] 1 0 1 0 2=[] := by
  decide

theorem localEdges_0029 :
    prefixPortTransitions 1 [] 1 0 1 1 3=[] := by
  decide

theorem localEdges_0030 :
    prefixPortTransitions 1 [] 1 1 0 0 1=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0031 :
    prefixPortTransitions 1 [] 1 1 0 1 2=[] := by
  decide

theorem localEdges_0032 :
    prefixPortTransitions 1 [] 1 1 1 0 1=[(14,0,0)] := by
  decide

theorem localEdges_0033 :
    prefixPortTransitions 1 [] 1 1 1 1 2=[] := by
  decide

theorem localEdges_0034 :
    prefixPortTransitions 10 [] 0 0 0 0 0=[] := by
  decide

theorem localEdges_0035 :
    prefixPortTransitions 10 [] 0 0 0 0 1=[(4,1,0)] := by
  decide

theorem localEdges_0036 :
    prefixPortTransitions 10 [] 0 0 0 0 3=[(3,1,0),(3,1,1)] := by
  decide

theorem localEdges_0037 :
    prefixPortTransitions 10 [] 0 0 0 0 8=[(1,0,0),(1,0,1)] := by
  decide

theorem localEdges_0038 :
    prefixPortTransitions 10 [] 0 0 0 1 1=[(4,1,1)] := by
  decide

theorem localEdges_0039 :
    prefixPortTransitions 10 [] 0 0 0 1 2=[(9,0,0),(9,0,1)] := by
  decide

theorem localEdges_0040 :
    prefixPortTransitions 10 [] 0 0 0 1 4=[(8,0,0),(8,0,1)] := by
  decide

theorem localEdges_0041 :
    prefixPortTransitions 10 [] 0 0 0 1 9=[(5,1,0),(5,1,1)] := by
  decide

theorem localEdges_0042 :
    prefixPortTransitions 10 [] 0 0 1 0 1=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0043 :
    prefixPortTransitions 10 [] 0 0 1 0 3=[(13,1,0),(13,1,1)] := by
  decide

theorem localEdges_0044 :
    prefixPortTransitions 10 [] 0 0 1 0 8=[(11,0,0),(11,0,1)] := by
  decide

theorem localEdges_0045 :
    prefixPortTransitions 10 [] 0 0 1 1 2=[] := by
  decide

theorem localEdges_0046 :
    prefixPortTransitions 10 [] 0 0 1 1 4=[(18,0,0),(18,0,1)] := by
  decide

theorem localEdges_0047 :
    prefixPortTransitions 10 [] 0 0 1 1 9=[(15,1,0),(15,1,1)] := by
  decide

theorem localEdges_0048 :
    prefixPortTransitions 10 [] 0 1 0 0 0=[] := by
  decide

theorem localEdges_0049 :
    prefixPortTransitions 10 [] 0 1 0 0 2=[(3,1,0),(3,1,1)] := by
  decide

theorem localEdges_0050 :
    prefixPortTransitions 10 [] 0 1 0 0 7=[(1,0,0),(1,0,1)] := by
  decide

theorem localEdges_0051 :
    prefixPortTransitions 10 [] 0 1 0 1 1=[(9,0,0),(9,0,1)] := by
  decide

theorem localEdges_0052 :
    prefixPortTransitions 10 [] 0 1 0 1 3=[(8,0,0),(8,0,1)] := by
  decide

theorem localEdges_0053 :
    prefixPortTransitions 10 [] 0 1 0 1 8=[(5,1,0),(5,1,1)] := by
  decide

theorem localEdges_0054 :
    prefixPortTransitions 10 [] 0 1 1 0 0=[] := by
  decide

theorem localEdges_0055 :
    prefixPortTransitions 10 [] 0 1 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

theorem localEdges_0056 :
    prefixPortTransitions 10 [] 0 1 1 0 7=[(11,0,0),(11,0,1)] := by
  decide

theorem localEdges_0057 :
    prefixPortTransitions 10 [] 0 1 1 1 1=[] := by
  decide

theorem localEdges_0058 :
    prefixPortTransitions 10 [] 0 1 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

theorem localEdges_0059 :
    prefixPortTransitions 10 [] 0 1 1 1 8=[(15,1,0),(15,1,1)] := by
  decide

theorem localEdges_0060 :
    prefixPortTransitions 10 [] 1 0 0 0 0=[] := by
  decide

theorem localEdges_0061 :
    prefixPortTransitions 10 [] 1 0 0 0 1=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0062 :
    prefixPortTransitions 10 [] 1 0 0 0 3=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0063 :
    prefixPortTransitions 10 [] 1 0 0 0 8=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0064 :
    prefixPortTransitions 10 [] 1 0 0 1 1=[(4,0,1),(9,0,1)] := by
  decide

theorem localEdges_0065 :
    prefixPortTransitions 10 [] 1 0 0 1 2=[(8,1,0),(8,1,1)] := by
  decide

theorem localEdges_0066 :
    prefixPortTransitions 10 [] 1 0 0 1 4=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0067 :
    prefixPortTransitions 10 [] 1 0 0 1 9=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0068 :
    prefixPortTransitions 10 [] 1 0 1 0 0=[] := by
  decide

theorem localEdges_0069 :
    prefixPortTransitions 10 [] 1 0 1 0 1=[(14,0,0)] := by
  decide

theorem localEdges_0070 :
    prefixPortTransitions 10 [] 1 0 1 0 3=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0071 :
    prefixPortTransitions 10 [] 1 0 1 0 8=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0072 :
    prefixPortTransitions 10 [] 1 0 1 1 1=[(14,0,1)] := by
  decide

theorem localEdges_0073 :
    prefixPortTransitions 10 [] 1 0 1 1 2=[(18,1,0),(18,1,1)] := by
  decide

theorem localEdges_0074 :
    prefixPortTransitions 10 [] 1 0 1 1 4=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0075 :
    prefixPortTransitions 10 [] 1 0 1 1 9=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0076 :
    prefixPortTransitions 10 [] 1 1 0 0 0=[] := by
  decide

theorem localEdges_0077 :
    prefixPortTransitions 10 [] 1 1 0 0 2=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0078 :
    prefixPortTransitions 10 [] 1 1 0 0 7=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0079 :
    prefixPortTransitions 10 [] 1 1 0 1 1=[(8,1,0),(8,1,1)] := by
  decide

theorem localEdges_0080 :
    prefixPortTransitions 10 [] 1 1 0 1 3=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0081 :
    prefixPortTransitions 10 [] 1 1 0 1 8=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0082 :
    prefixPortTransitions 10 [] 1 1 1 0 0=[] := by
  decide

theorem localEdges_0083 :
    prefixPortTransitions 10 [] 1 1 1 0 2=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0084 :
    prefixPortTransitions 10 [] 1 1 1 0 7=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0085 :
    prefixPortTransitions 10 [] 1 1 1 1 1=[(18,1,0),(18,1,1)] := by
  decide

theorem localEdges_0086 :
    prefixPortTransitions 10 [] 1 1 1 1 3=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0087 :
    prefixPortTransitions 10 [] 1 1 1 1 8=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0088 :
    prefixPortTransitions 11 [] 0 0 0 0 1=[] := by
  decide

theorem localEdges_0089 :
    prefixPortTransitions 11 [] 0 0 0 0 6=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0090 :
    prefixPortTransitions 11 [] 0 0 0 0 8=[(1,1,0),(1,1,1)] := by
  decide

theorem localEdges_0091 :
    prefixPortTransitions 11 [] 0 0 0 1 2=[(4,1,1)] := by
  decide

theorem localEdges_0092 :
    prefixPortTransitions 11 [] 0 0 0 1 7=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0093 :
    prefixPortTransitions 11 [] 0 0 0 1 9=[(6,0,0),(6,0,1)] := by
  decide

theorem localEdges_0094 :
    prefixPortTransitions 11 [] 0 0 1 0 1=[] := by
  decide

theorem localEdges_0095 :
    prefixPortTransitions 11 [] 0 0 1 0 5=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0096 :
    prefixPortTransitions 11 [] 0 0 1 0 6=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0097 :
    prefixPortTransitions 11 [] 0 0 1 1 2=[(9,1,1),(14,1,1)] := by
  decide

theorem localEdges_0098 :
    prefixPortTransitions 11 [] 0 0 1 1 6=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0099 :
    prefixPortTransitions 11 [] 0 0 1 1 7=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0100 :
    prefixPortTransitions 11 [] 0 1 0 0 4=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0101 :
    prefixPortTransitions 11 [] 0 1 0 0 5=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0102 :
    prefixPortTransitions 11 [] 0 1 0 0 9=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0103 :
    prefixPortTransitions 11 [] 0 1 0 1 5=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0104 :
    prefixPortTransitions 11 [] 0 1 0 1 6=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0105 :
    prefixPortTransitions 11 [] 0 1 1 0 5=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0106 :
    prefixPortTransitions 11 [] 0 1 1 0 7=[(11,1,0),(11,1,1)] := by
  decide

theorem localEdges_0107 :
    prefixPortTransitions 11 [] 0 1 1 0 9=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0108 :
    prefixPortTransitions 11 [] 0 1 1 1 6=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0109 :
    prefixPortTransitions 11 [] 0 1 1 1 8=[(16,0,0),(16,0,1)] := by
  decide

theorem localEdges_0110 :
    prefixPortTransitions 11 [] 1 0 0 0 1=[] := by
  decide

theorem localEdges_0111 :
    prefixPortTransitions 11 [] 1 0 0 0 6=[(2,0,0),(2,0,1)] := by
  decide

theorem localEdges_0112 :
    prefixPortTransitions 11 [] 1 0 0 1 2=[(4,0,1),(9,0,1)] := by
  decide

theorem localEdges_0113 :
    prefixPortTransitions 11 [] 1 0 0 1 7=[(6,1,0),(6,1,1)] := by
  decide

theorem localEdges_0114 :
    prefixPortTransitions 11 [] 1 0 1 0 1=[] := by
  decide

theorem localEdges_0115 :
    prefixPortTransitions 11 [] 1 0 1 0 5=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0116 :
    prefixPortTransitions 11 [] 1 0 1 0 6=[(12,0,0),(12,0,1)] := by
  decide

theorem localEdges_0117 :
    prefixPortTransitions 11 [] 1 0 1 1 2=[(14,0,1)] := by
  decide

theorem localEdges_0118 :
    prefixPortTransitions 11 [] 1 0 1 1 6=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0119 :
    prefixPortTransitions 11 [] 1 0 1 1 7=[(16,1,0),(16,1,1)] := by
  decide

theorem localEdges_0120 :
    prefixPortTransitions 11 [] 1 1 0 0 4=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0121 :
    prefixPortTransitions 11 [] 1 1 0 0 5=[(2,0,0),(2,0,1)] := by
  decide

theorem localEdges_0122 :
    prefixPortTransitions 11 [] 1 1 0 0 9=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0123 :
    prefixPortTransitions 11 [] 1 1 0 1 5=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0124 :
    prefixPortTransitions 11 [] 1 1 0 1 6=[(6,1,0),(6,1,1)] := by
  decide

theorem localEdges_0125 :
    prefixPortTransitions 11 [] 1 1 1 0 5=[(12,0,0),(12,0,1)] := by
  decide

theorem localEdges_0126 :
    prefixPortTransitions 11 [] 1 1 1 0 9=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0127 :
    prefixPortTransitions 11 [] 1 1 1 1 6=[(16,1,0),(16,1,1)] := by
  decide

end ClosingSavedEndpointRestrictionLocal01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0074
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0075
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0076
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0077
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0078
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0079
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0080
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0081
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0082
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0083
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0084
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0085
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0086
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0087
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0088
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0089
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0090
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0091
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0092
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0093
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0094
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0095
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0096
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0097
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0098
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0099
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0100
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0101
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0102
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0103
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0104
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0105
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0106
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0107
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0108
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0109
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0110
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0111
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0112
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0113
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0114
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0115
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0116
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0117
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0118
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0119
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0120
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0121
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0122
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0123
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0124
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0125
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0126
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0127
