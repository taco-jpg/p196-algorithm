import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirtyEightTenThirteenPhaseThirtyTables

/-! Exact necessary-prefix certificates, consumed only through full terminal maps. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenTables
open PhaseFourteenThirtySmallOnePrefixInverse PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseThirtyThirtyEightFifteenEightTables
open PhaseThirtyThirtyEightTenThirteenBadEightTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


def tenThirteenPhase28Config : PrefixConfig :=
  ⟨1,0,0,7,false,[[]],[0,1],[]⟩

def longThirteenPhase27Trie : DigitTrie := .node false [(1, .node false [(1, .node false [(11, .node false [(0, .node false [(11, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])]),(16, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])])]),(5, .node false [(1, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])]),(6, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])])])]),(15, .node false [(10, .node false [(11, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])]),(15, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])])]),(15, .node false [(1, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])]),(5, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])])])])]),(6, .node false [(1, .node false [(1, .node false [(1, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])]),(6, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])])]),(5, .node false [(11, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])]),(16, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])])])]),(5, .node false [(11, .node false [(1, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])]),(5, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])])]),(15, .node false [(11, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])]),(15, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])])])])])]),(5, .node false [(11, .node false [(10, .node false [(10, .node false [(11, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])]),(15, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])])]),(15, .node false [(1, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])]),(5, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])])])]),(15, .node false [(0, .node false [(11, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])]),(16, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])])]),(5, .node false [(1, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])]),(6, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])])])])]),(16, .node false [(0, .node false [(11, .node false [(1, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])]),(5, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])])]),(15, .node false [(11, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])]),(15, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])])])]),(5, .node false [(1, .node false [(1, .node false [(12, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(14, .node false [(1, .node false [(8, .node false [(4, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])]),(17, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])])])]),(6, .node false [(2, .node false [(9, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(14, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])]),(7, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])])])]),(5, .node false [(11, .node false [(12, .node false [(1, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(4, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])])]),(6, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(8, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])]),(16, .node false [(7, .node false [(9, .node true []),(14, .node true [])])])]),(9, .node false [(1, .node false [(8, .node false [(4, .node true [])])])])]),(16, .node false [(11, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(16, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(18, .node false [(9, .node false [(14, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(7, .node false [(9, .node true []),(14, .node true [])])]),(15, .node false [(17, .node false [(14, .node true [])])])])])]),(16, .node false [(2, .node false [(2, .node false [(7, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(4, .node false [(10, .node false [(4, .node false [(5, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(7, .node true [])])]),(11, .node false [(17, .node false [(14, .node true [])])])]),(6, .node false [(17, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(15, .node true []),(18, .node true [])])]),(1, .node false [(18, .node false [(4, .node true []),(9, .node true [])])]),(6, .node false [(8, .node false [(4, .node true [])])])])]),(6, .node false [(12, .node false [(7, .node false [(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])])])]),(16, .node false [(17, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])])])])])])])])])]

def longThirteenPhase27Targets : List (List Nat) := [[1,1,11,0,11,12,1,17],
    [1,1,11,0,11,12,4,0],
    [1,1,11,0,11,12,4,1],
    [1,1,11,0,11,12,6,7],
    [1,1,11,0,11,12,8,10],
    [1,1,11,0,11,12,8,11],
    [1,1,11,0,11,12,8,16],
    [1,1,11,0,11,12,9,1],
    [1,1,11,0,11,16,11,17],
    [1,1,11,0,11,16,16,7],
    [1,1,11,0,11,16,18,9],
    [1,1,11,0,11,16,18,11],
    [1,1,11,0,11,16,18,15],
    [1,1,11,0,16,2,2,7],
    [1,1,11,0,16,2,4,10],
    [1,1,11,0,16,2,4,11],
    [1,1,11,0,16,2,6,17],
    [1,1,11,0,16,2,9,0],
    [1,1,11,0,16,2,9,1],
    [1,1,11,0,16,2,9,6],
    [1,1,11,0,16,6,12,7],
    [1,1,11,0,16,6,16,17],
    [1,1,11,5,1,12,11,17],
    [1,1,11,5,1,12,14,1],
    [1,1,11,5,1,12,16,7],
    [1,1,11,5,1,12,18,9],
    [1,1,11,5,1,12,18,11],
    [1,1,11,5,1,12,18,15],
    [1,1,11,5,1,17,1,17],
    [1,1,11,5,1,17,6,7],
    [1,1,11,5,1,17,8,10],
    [1,1,11,5,1,17,8,11],
    [1,1,11,5,1,17,8,16],
    [1,1,11,5,6,2,9,10],
    [1,1,11,5,6,2,9,11],
    [1,1,11,5,6,2,12,7],
    [1,1,11,5,6,2,14,9],
    [1,1,11,5,6,2,14,11],
    [1,1,11,5,6,2,16,17],
    [1,1,11,5,6,7,2,7],
    [1,1,11,5,6,7,6,17],
    [1,1,11,5,6,7,9,0],
    [1,1,11,5,6,7,9,1],
    [1,1,11,5,6,7,9,6],
    [1,1,15,10,11,2,2,7],
    [1,1,15,10,11,2,4,10],
    [1,1,15,10,11,2,4,11],
    [1,1,15,10,11,2,6,17],
    [1,1,15,10,11,2,9,0],
    [1,1,15,10,11,2,9,1],
    [1,1,15,10,11,2,9,6],
    [1,1,15,10,11,6,12,7],
    [1,1,15,10,11,6,16,17],
    [1,1,15,10,15,12,1,17],
    [1,1,15,10,15,12,4,0],
    [1,1,15,10,15,12,4,1],
    [1,1,15,10,15,12,6,7],
    [1,1,15,10,15,12,8,10],
    [1,1,15,10,15,12,8,11],
    [1,1,15,10,15,12,8,16],
    [1,1,15,10,15,12,9,1],
    [1,1,15,10,15,16,11,17],
    [1,1,15,10,15,16,16,7],
    [1,1,15,10,15,16,18,9],
    [1,1,15,10,15,16,18,11],
    [1,1,15,10,15,16,18,15],
    [1,1,15,15,1,2,9,10],
    [1,1,15,15,1,2,9,11],
    [1,1,15,15,1,2,12,7],
    [1,1,15,15,1,2,14,9],
    [1,1,15,15,1,2,14,11],
    [1,1,15,15,1,2,16,17],
    [1,1,15,15,1,7,2,7],
    [1,1,15,15,1,7,6,17],
    [1,1,15,15,1,7,9,0],
    [1,1,15,15,1,7,9,1],
    [1,1,15,15,1,7,9,6],
    [1,1,15,15,5,12,11,17],
    [1,1,15,15,5,12,14,1],
    [1,1,15,15,5,12,16,7],
    [1,1,15,15,5,12,18,9],
    [1,1,15,15,5,12,18,11],
    [1,1,15,15,5,12,18,15],
    [1,1,15,15,5,17,1,17],
    [1,1,15,15,5,17,6,7],
    [1,1,15,15,5,17,8,10],
    [1,1,15,15,5,17,8,11],
    [1,1,15,15,5,17,8,16],
    [1,6,1,1,1,12,11,17],
    [1,6,1,1,1,12,14,1],
    [1,6,1,1,1,12,16,7],
    [1,6,1,1,1,12,18,9],
    [1,6,1,1,1,12,18,11],
    [1,6,1,1,1,12,18,15],
    [1,6,1,1,1,17,1,17],
    [1,6,1,1,1,17,6,7],
    [1,6,1,1,1,17,8,10],
    [1,6,1,1,1,17,8,11],
    [1,6,1,1,1,17,8,16],
    [1,6,1,1,6,2,9,10],
    [1,6,1,1,6,2,9,11],
    [1,6,1,1,6,2,12,7],
    [1,6,1,1,6,2,14,9],
    [1,6,1,1,6,2,14,11],
    [1,6,1,1,6,2,16,17],
    [1,6,1,1,6,7,2,7],
    [1,6,1,1,6,7,6,17],
    [1,6,1,1,6,7,9,0],
    [1,6,1,1,6,7,9,1],
    [1,6,1,1,6,7,9,6],
    [1,6,1,5,11,12,1,17],
    [1,6,1,5,11,12,4,0],
    [1,6,1,5,11,12,4,1],
    [1,6,1,5,11,12,6,7],
    [1,6,1,5,11,12,8,10],
    [1,6,1,5,11,12,8,11],
    [1,6,1,5,11,12,8,16],
    [1,6,1,5,11,12,9,1],
    [1,6,1,5,11,16,11,17],
    [1,6,1,5,11,16,16,7],
    [1,6,1,5,11,16,18,9],
    [1,6,1,5,11,16,18,11],
    [1,6,1,5,11,16,18,15],
    [1,6,1,5,16,2,2,7],
    [1,6,1,5,16,2,4,10],
    [1,6,1,5,16,2,4,11],
    [1,6,1,5,16,2,6,17],
    [1,6,1,5,16,2,9,0],
    [1,6,1,5,16,2,9,1],
    [1,6,1,5,16,2,9,6],
    [1,6,1,5,16,6,12,7],
    [1,6,1,5,16,6,16,17],
    [1,6,5,11,1,2,9,10],
    [1,6,5,11,1,2,9,11],
    [1,6,5,11,1,2,12,7],
    [1,6,5,11,1,2,14,9],
    [1,6,5,11,1,2,14,11],
    [1,6,5,11,1,2,16,17],
    [1,6,5,11,1,7,2,7],
    [1,6,5,11,1,7,6,17],
    [1,6,5,11,1,7,9,0],
    [1,6,5,11,1,7,9,1],
    [1,6,5,11,1,7,9,6],
    [1,6,5,11,5,12,11,17],
    [1,6,5,11,5,12,14,1],
    [1,6,5,11,5,12,16,7],
    [1,6,5,11,5,12,18,9],
    [1,6,5,11,5,12,18,11],
    [1,6,5,11,5,12,18,15],
    [1,6,5,11,5,17,1,17],
    [1,6,5,11,5,17,6,7],
    [1,6,5,11,5,17,8,10],
    [1,6,5,11,5,17,8,11],
    [1,6,5,11,5,17,8,16],
    [1,6,5,15,11,2,2,7],
    [1,6,5,15,11,2,4,10],
    [1,6,5,15,11,2,4,11],
    [1,6,5,15,11,2,6,17],
    [1,6,5,15,11,2,9,0],
    [1,6,5,15,11,2,9,1],
    [1,6,5,15,11,2,9,6],
    [1,6,5,15,11,6,12,7],
    [1,6,5,15,11,6,16,17],
    [1,6,5,15,15,12,1,17],
    [1,6,5,15,15,12,4,0],
    [1,6,5,15,15,12,4,1],
    [1,6,5,15,15,12,6,7],
    [1,6,5,15,15,12,8,10],
    [1,6,5,15,15,12,8,11],
    [1,6,5,15,15,12,8,16],
    [1,6,5,15,15,12,9,1],
    [1,6,5,15,15,16,11,17],
    [1,6,5,15,15,16,16,7],
    [1,6,5,15,15,16,18,9],
    [1,6,5,15,15,16,18,11],
    [1,6,5,15,15,16,18,15],
    [5,11,10,10,11,2,2,7],
    [5,11,10,10,11,2,4,10],
    [5,11,10,10,11,2,4,11],
    [5,11,10,10,11,2,6,17],
    [5,11,10,10,11,2,9,0],
    [5,11,10,10,11,2,9,1],
    [5,11,10,10,11,2,9,6],
    [5,11,10,10,11,6,12,7],
    [5,11,10,10,11,6,16,17],
    [5,11,10,10,15,12,1,17],
    [5,11,10,10,15,12,4,0],
    [5,11,10,10,15,12,4,1],
    [5,11,10,10,15,12,6,7],
    [5,11,10,10,15,12,8,10],
    [5,11,10,10,15,12,8,11],
    [5,11,10,10,15,12,8,16],
    [5,11,10,10,15,12,9,1],
    [5,11,10,10,15,16,11,17],
    [5,11,10,10,15,16,16,7],
    [5,11,10,10,15,16,18,9],
    [5,11,10,10,15,16,18,11],
    [5,11,10,10,15,16,18,15],
    [5,11,10,15,1,2,9,10],
    [5,11,10,15,1,2,9,11],
    [5,11,10,15,1,2,12,7],
    [5,11,10,15,1,2,14,9],
    [5,11,10,15,1,2,14,11],
    [5,11,10,15,1,2,16,17],
    [5,11,10,15,1,7,2,7],
    [5,11,10,15,1,7,6,17],
    [5,11,10,15,1,7,9,0],
    [5,11,10,15,1,7,9,1],
    [5,11,10,15,1,7,9,6],
    [5,11,10,15,5,12,11,17],
    [5,11,10,15,5,12,14,1],
    [5,11,10,15,5,12,16,7],
    [5,11,10,15,5,12,18,9],
    [5,11,10,15,5,12,18,11],
    [5,11,10,15,5,12,18,15],
    [5,11,10,15,5,17,1,17],
    [5,11,10,15,5,17,6,7],
    [5,11,10,15,5,17,8,10],
    [5,11,10,15,5,17,8,11],
    [5,11,10,15,5,17,8,16],
    [5,11,15,0,11,12,1,17],
    [5,11,15,0,11,12,4,0],
    [5,11,15,0,11,12,4,1],
    [5,11,15,0,11,12,6,7],
    [5,11,15,0,11,12,8,10],
    [5,11,15,0,11,12,8,11],
    [5,11,15,0,11,12,8,16],
    [5,11,15,0,11,12,9,1],
    [5,11,15,0,11,16,11,17],
    [5,11,15,0,11,16,16,7],
    [5,11,15,0,11,16,18,9],
    [5,11,15,0,11,16,18,11],
    [5,11,15,0,11,16,18,15],
    [5,11,15,0,16,2,2,7],
    [5,11,15,0,16,2,4,10],
    [5,11,15,0,16,2,4,11],
    [5,11,15,0,16,2,6,17],
    [5,11,15,0,16,2,9,0],
    [5,11,15,0,16,2,9,1],
    [5,11,15,0,16,2,9,6],
    [5,11,15,0,16,6,12,7],
    [5,11,15,0,16,6,16,17],
    [5,11,15,5,1,12,11,17],
    [5,11,15,5,1,12,14,1],
    [5,11,15,5,1,12,16,7],
    [5,11,15,5,1,12,18,9],
    [5,11,15,5,1,12,18,11],
    [5,11,15,5,1,12,18,15],
    [5,11,15,5,1,17,1,17],
    [5,11,15,5,1,17,6,7],
    [5,11,15,5,1,17,8,10],
    [5,11,15,5,1,17,8,11],
    [5,11,15,5,1,17,8,16],
    [5,11,15,5,6,2,9,10],
    [5,11,15,5,6,2,9,11],
    [5,11,15,5,6,2,12,7],
    [5,11,15,5,6,2,14,9],
    [5,11,15,5,6,2,14,11],
    [5,11,15,5,6,2,16,17],
    [5,11,15,5,6,7,2,7],
    [5,11,15,5,6,7,6,17],
    [5,11,15,5,6,7,9,0],
    [5,11,15,5,6,7,9,1],
    [5,11,15,5,6,7,9,6],
    [5,16,0,11,1,2,9,10],
    [5,16,0,11,1,2,9,11],
    [5,16,0,11,1,2,12,7],
    [5,16,0,11,1,2,14,9],
    [5,16,0,11,1,2,14,11],
    [5,16,0,11,1,2,16,17],
    [5,16,0,11,1,7,2,7],
    [5,16,0,11,1,7,6,17],
    [5,16,0,11,1,7,9,0],
    [5,16,0,11,1,7,9,1],
    [5,16,0,11,1,7,9,6],
    [5,16,0,11,5,12,11,17],
    [5,16,0,11,5,12,14,1],
    [5,16,0,11,5,12,16,7],
    [5,16,0,11,5,12,18,9],
    [5,16,0,11,5,12,18,11],
    [5,16,0,11,5,12,18,15],
    [5,16,0,11,5,17,1,17],
    [5,16,0,11,5,17,6,7],
    [5,16,0,11,5,17,8,10],
    [5,16,0,11,5,17,8,11],
    [5,16,0,11,5,17,8,16],
    [5,16,0,15,11,2,2,7],
    [5,16,0,15,11,2,4,10],
    [5,16,0,15,11,2,4,11],
    [5,16,0,15,11,2,6,17],
    [5,16,0,15,11,2,9,0],
    [5,16,0,15,11,2,9,1],
    [5,16,0,15,11,2,9,6],
    [5,16,0,15,11,6,12,7],
    [5,16,0,15,11,6,16,17],
    [5,16,0,15,15,12,1,17],
    [5,16,0,15,15,12,4,0],
    [5,16,0,15,15,12,4,1],
    [5,16,0,15,15,12,6,7],
    [5,16,0,15,15,12,8,10],
    [5,16,0,15,15,12,8,11],
    [5,16,0,15,15,12,8,16],
    [5,16,0,15,15,12,9,1],
    [5,16,0,15,15,16,11,17],
    [5,16,0,15,15,16,16,7],
    [5,16,0,15,15,16,18,9],
    [5,16,0,15,15,16,18,11],
    [5,16,0,15,15,16,18,15],
    [5,16,5,1,1,12,11,17],
    [5,16,5,1,1,12,14,1],
    [5,16,5,1,1,12,16,7],
    [5,16,5,1,1,12,18,9],
    [5,16,5,1,1,12,18,11],
    [5,16,5,1,1,12,18,15],
    [5,16,5,1,1,17,1,17],
    [5,16,5,1,1,17,6,7],
    [5,16,5,1,1,17,8,10],
    [5,16,5,1,1,17,8,11],
    [5,16,5,1,1,17,8,16],
    [5,16,5,1,6,2,9,10],
    [5,16,5,1,6,2,9,11],
    [5,16,5,1,6,2,12,7],
    [5,16,5,1,6,2,14,9],
    [5,16,5,1,6,2,14,11],
    [5,16,5,1,6,2,16,17],
    [5,16,5,1,6,7,2,7],
    [5,16,5,1,6,7,6,17],
    [5,16,5,1,6,7,9,0],
    [5,16,5,1,6,7,9,1],
    [5,16,5,1,6,7,9,6],
    [5,16,5,5,11,12,1,17],
    [5,16,5,5,11,12,4,0],
    [5,16,5,5,11,12,4,1],
    [5,16,5,5,11,12,6,7],
    [5,16,5,5,11,12,8,10],
    [5,16,5,5,11,12,8,11],
    [5,16,5,5,11,12,8,16],
    [5,16,5,5,11,12,9,1],
    [5,16,5,5,11,16,11,17],
    [5,16,5,5,11,16,16,7],
    [5,16,5,5,11,16,18,9],
    [5,16,5,5,11,16,18,11],
    [5,16,5,5,11,16,18,15],
    [5,16,5,5,16,2,2,7],
    [5,16,5,5,16,2,4,10],
    [5,16,5,5,16,2,4,11],
    [5,16,5,5,16,2,6,17],
    [5,16,5,5,16,2,9,0],
    [5,16,5,5,16,2,9,1],
    [5,16,5,5,16,2,9,6],
    [5,16,5,5,16,6,12,7],
    [5,16,5,5,16,6,16,17]]

private def longThirteen29Targets0 : List (List Nat) := [[9,16,10,3,10,18,4,0,0,10],
    [9,16,10,3,10,18,4,0,0,12],
    [9,16,10,3,10,18,4,0,0,16],
    [9,16,10,3,10,18,4,0,1,10],
    [9,16,10,3,10,18,4,0,1,11],
    [9,16,10,3,10,18,4,0,1,12],
    [9,16,10,3,10,18,4,0,1,15],
    [9,16,10,3,10,18,4,0,1,16],
    [9,16,10,3,10,18,4,0,1,17],
    [9,16,10,3,10,18,4,0,2,9],
    [9,16,10,3,10,18,4,0,2,13],
    [9,16,10,3,10,18,4,0,2,14]]

private theorem longThirteen29Targets0_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets0 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets1 : List (List Nat) := [[9,16,10,3,10,18,4,0,2,17],
    [9,16,10,3,10,18,4,0,3,9],
    [9,16,10,3,10,18,4,0,3,12],
    [9,16,10,3,10,18,4,0,3,13],
    [9,16,10,3,10,18,4,0,3,14],
    [9,16,10,3,10,18,4,0,3,16],
    [9,16,10,3,10,18,4,0,3,17],
    [9,16,10,3,10,18,4,0,3,18],
    [9,16,10,3,10,18,4,0,5,0],
    [9,16,10,3,10,18,4,0,5,2],
    [9,16,10,3,10,18,4,0,5,4],
    [9,16,10,3,10,18,4,0,5,6]]

private theorem longThirteen29Targets1_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets1 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets2 : List (List Nat) := [[9,16,10,3,10,18,4,0,6,0],
    [9,16,10,3,10,18,4,0,6,1],
    [9,16,10,3,10,18,4,0,6,2],
    [9,16,10,3,10,18,4,0,6,4],
    [9,16,10,3,10,18,4,0,6,5],
    [9,16,10,3,10,18,4,0,6,6],
    [9,16,10,3,10,18,4,0,6,7],
    [9,16,10,3,10,18,4,0,7,3],
    [9,16,10,3,10,18,4,0,7,7],
    [9,16,10,3,10,18,4,0,8,2],
    [9,16,10,3,10,18,4,0,8,3],
    [9,16,10,3,10,18,4,0,8,4]]

private theorem longThirteen29Targets2_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets2 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets3 : List (List Nat) := [[9,16,10,3,10,18,4,0,8,6],
    [9,16,10,3,10,18,4,0,8,7],
    [9,16,10,3,10,18,4,0,8,8],
    [9,16,10,3,10,18,4,0,8,9],
    [9,16,10,3,10,18,4,3,0,10],
    [9,16,10,3,10,18,4,3,0,11],
    [9,16,10,3,10,18,4,3,0,12],
    [9,16,10,3,10,18,4,3,0,16],
    [9,16,10,3,10,18,4,3,5,0],
    [9,16,10,3,10,18,4,3,5,1],
    [9,16,10,3,10,18,4,3,5,2],
    [9,16,10,3,10,18,4,3,5,4]]

private theorem longThirteen29Targets3_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets3 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets4 : List (List Nat) := [[9,16,10,3,10,18,4,3,5,6],
    [9,16,10,3,10,18,9,2,10,9],
    [9,16,10,3,10,18,9,2,10,11],
    [9,16,10,3,10,18,9,2,10,15],
    [9,16,10,3,10,18,9,2,10,16],
    [9,16,10,3,10,18,9,2,15,1],
    [9,16,10,3,10,18,9,2,15,4],
    [9,16,10,3,10,18,9,2,15,5],
    [9,16,10,3,10,18,9,2,15,6],
    [9,16,10,3,10,18,9,2,15,9],
    [9,16,10,3,10,18,9,4,4,0],
    [9,16,10,3,10,18,9,9,3,10]]

private theorem longThirteen29Targets4_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets4 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets5 : List (List Nat) := [[9,16,10,3,15,8,4,10,0,0],
    [9,16,10,3,15,8,4,10,0,2],
    [9,16,10,3,15,8,4,10,0,6],
    [9,16,10,3,15,8,4,10,1,0],
    [9,16,10,3,15,8,4,10,1,1],
    [9,16,10,3,15,8,4,10,1,2],
    [9,16,10,3,15,8,4,10,1,5],
    [9,16,10,3,15,8,4,10,1,6],
    [9,16,10,3,15,8,4,10,1,7],
    [9,16,10,3,15,8,4,10,2,3],
    [9,16,10,3,15,8,4,10,2,4],
    [9,16,10,3,15,8,4,10,2,7]]

private theorem longThirteen29Targets5_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets5 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets6 : List (List Nat) := [[9,16,10,3,15,8,4,10,3,2],
    [9,16,10,3,15,8,4,10,3,3],
    [9,16,10,3,15,8,4,10,3,4],
    [9,16,10,3,15,8,4,10,3,6],
    [9,16,10,3,15,8,4,10,3,7],
    [9,16,10,3,15,8,4,10,3,8],
    [9,16,10,3,15,8,4,10,3,9],
    [9,16,10,3,15,8,4,10,4,9],
    [9,16,10,3,15,8,4,10,4,10],
    [9,16,10,3,15,8,4,10,4,12],
    [9,16,10,3,15,8,4,10,4,14],
    [9,16,10,3,15,8,4,10,4,16]]

private theorem longThirteen29Targets6_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets6 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets7 : List (List Nat) := [[9,16,10,3,15,8,4,10,5,9],
    [9,16,10,3,15,8,4,10,5,10],
    [9,16,10,3,15,8,4,10,5,11],
    [9,16,10,3,15,8,4,10,5,12],
    [9,16,10,3,15,8,4,10,5,14],
    [9,16,10,3,15,8,4,10,5,15],
    [9,16,10,3,15,8,4,10,5,16],
    [9,16,10,3,15,8,4,10,5,17],
    [9,16,10,3,15,8,4,10,6,13],
    [9,16,10,3,15,8,4,10,6,17],
    [9,16,10,3,15,8,4,10,7,12],
    [9,16,10,3,15,8,4,10,7,13]]

private theorem longThirteen29Targets7_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets7 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets8 : List (List Nat) := [[9,16,10,3,15,8,4,10,7,14],
    [9,16,10,3,15,8,4,10,7,16],
    [9,16,10,3,15,8,4,10,7,17],
    [9,16,10,3,15,8,4,10,7,18],
    [9,16,10,3,15,8,4,13,0,0],
    [9,16,10,3,15,8,4,13,0,1],
    [9,16,10,3,15,8,4,13,0,2],
    [9,16,10,3,15,8,4,13,0,6],
    [9,16,10,3,15,8,4,13,4,9],
    [9,16,10,3,15,8,4,13,4,10],
    [9,16,10,3,15,8,4,13,4,11],
    [9,16,10,3,15,8,4,13,4,12]]

private theorem longThirteen29Targets8_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets8 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets9 : List (List Nat) := [[9,16,10,3,15,8,4,13,4,14],
    [9,16,10,3,15,8,4,13,4,16],
    [9,16,10,3,15,8,4,14,13,9],
    [9,16,10,8,0,18,14,2,10,9],
    [9,16,10,8,0,18,14,2,10,11],
    [9,16,10,8,0,18,14,2,10,15],
    [9,16,10,8,0,18,14,2,10,16],
    [9,16,10,8,0,18,14,2,15,1],
    [9,16,10,8,0,18,14,2,15,4],
    [9,16,10,8,0,18,14,2,15,5],
    [9,16,10,8,0,18,14,2,15,6],
    [9,16,10,8,0,18,14,2,15,9]]

private theorem longThirteen29Targets9_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets9 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets10 : List (List Nat) := [[9,16,10,8,0,18,14,4,4,0],
    [9,16,10,8,0,18,14,9,3,10],
    [9,16,10,8,5,8,9,10,0,0],
    [9,16,10,8,5,8,9,10,0,2],
    [9,16,10,8,5,8,9,10,0,6],
    [9,16,10,8,5,8,9,10,1,0],
    [9,16,10,8,5,8,9,10,1,1],
    [9,16,10,8,5,8,9,10,1,2],
    [9,16,10,8,5,8,9,10,1,5],
    [9,16,10,8,5,8,9,10,1,6],
    [9,16,10,8,5,8,9,10,1,7],
    [9,16,10,8,5,8,9,10,2,3]]

private theorem longThirteen29Targets10_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets10 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets11 : List (List Nat) := [[9,16,10,8,5,8,9,10,2,4],
    [9,16,10,8,5,8,9,10,2,7],
    [9,16,10,8,5,8,9,10,3,2],
    [9,16,10,8,5,8,9,10,3,3],
    [9,16,10,8,5,8,9,10,3,4],
    [9,16,10,8,5,8,9,10,3,6],
    [9,16,10,8,5,8,9,10,3,7],
    [9,16,10,8,5,8,9,10,3,8],
    [9,16,10,8,5,8,9,10,3,9],
    [9,16,10,8,5,8,9,10,4,9],
    [9,16,10,8,5,8,9,10,4,10],
    [9,16,10,8,5,8,9,10,4,12]]

private theorem longThirteen29Targets11_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets11 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets12 : List (List Nat) := [[9,16,10,8,5,8,9,10,4,14],
    [9,16,10,8,5,8,9,10,4,16],
    [9,16,10,8,5,8,9,10,5,9],
    [9,16,10,8,5,8,9,10,5,10],
    [9,16,10,8,5,8,9,10,5,11],
    [9,16,10,8,5,8,9,10,5,12],
    [9,16,10,8,5,8,9,10,5,14],
    [9,16,10,8,5,8,9,10,5,15],
    [9,16,10,8,5,8,9,10,5,16],
    [9,16,10,8,5,8,9,10,5,17],
    [9,16,10,8,5,8,9,10,6,13],
    [9,16,10,8,5,8,9,10,6,17]]

private theorem longThirteen29Targets12_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets12 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets13 : List (List Nat) := [[9,16,10,8,5,8,9,10,7,12],
    [9,16,10,8,5,8,9,10,7,13],
    [9,16,10,8,5,8,9,10,7,14],
    [9,16,10,8,5,8,9,10,7,16],
    [9,16,10,8,5,8,9,10,7,17],
    [9,16,10,8,5,8,9,10,7,18],
    [9,16,10,8,5,8,9,13,0,0],
    [9,16,10,8,5,8,9,13,0,1],
    [9,16,10,8,5,8,9,13,0,2],
    [9,16,10,8,5,8,9,13,0,6],
    [9,16,10,8,5,8,9,13,4,9],
    [9,16,10,8,5,8,9,13,4,10]]

private theorem longThirteen29Targets13_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets13 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets14 : List (List Nat) := [[9,16,10,8,5,8,9,13,4,11],
    [9,16,10,8,5,8,9,13,4,12],
    [9,16,10,8,5,8,9,13,4,14],
    [9,16,10,8,5,8,9,13,4,16],
    [9,16,10,8,5,8,9,14,13,9],
    [9,16,10,8,5,8,14,9,10,1],
    [9,16,10,8,5,8,14,9,10,6],
    [9,16,10,8,5,8,14,9,11,0],
    [9,16,10,8,5,8,14,9,11,1],
    [9,16,10,8,5,8,14,9,11,2],
    [9,16,10,8,5,8,14,9,11,4],
    [9,16,10,8,5,8,14,9,11,5]]

private theorem longThirteen29Targets14_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets14 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets15 : List (List Nat) := [[9,16,10,8,5,8,14,9,11,6],
    [9,16,10,8,5,8,14,9,12,2],
    [9,16,10,8,5,8,14,9,12,4],
    [9,16,10,8,5,8,14,9,12,7],
    [9,16,10,8,5,8,14,9,12,9],
    [9,16,10,8,5,8,14,9,13,1],
    [9,16,10,8,5,8,14,9,13,2],
    [9,16,10,8,5,8,14,9,13,3],
    [9,16,10,8,5,8,14,9,13,4],
    [9,16,10,8,5,8,14,9,13,6],
    [9,16,10,8,5,8,14,9,13,7],
    [9,16,10,8,5,8,14,9,13,8]]

private theorem longThirteen29Targets15_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets15 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets16 : List (List Nat) := [[9,16,10,8,5,8,14,9,13,9],
    [9,16,10,8,5,8,14,9,14,9],
    [9,16,10,8,5,8,14,9,14,11],
    [9,16,10,8,5,8,14,9,14,14],
    [9,16,10,8,5,8,14,9,14,16],
    [9,16,10,8,5,8,14,9,15,9],
    [9,16,10,8,5,8,14,9,15,10],
    [9,16,10,8,5,8,14,9,15,11],
    [9,16,10,8,5,8,14,9,15,12],
    [9,16,10,8,5,8,14,9,15,14],
    [9,16,10,8,5,8,14,9,15,15],
    [9,16,10,8,5,8,14,9,15,16]]

private theorem longThirteen29Targets16_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets16 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets17 : List (List Nat) := [[9,16,10,8,5,8,14,9,16,12],
    [9,16,10,8,5,8,14,9,16,17],
    [9,16,10,8,5,8,14,9,17,11],
    [9,16,10,8,5,8,14,9,17,12],
    [9,16,10,8,5,8,14,9,17,13],
    [9,16,10,8,5,8,14,9,17,16],
    [9,16,10,8,5,8,14,9,17,17],
    [9,16,10,8,5,8,14,9,17,18],
    [9,16,10,8,5,8,14,12,10,1],
    [9,16,10,8,5,8,14,12,10,5],
    [9,16,10,8,5,8,14,12,10,6],
    [9,16,10,8,5,8,14,12,14,9]]

private theorem longThirteen29Targets17_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets17 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets18 : List (List Nat) := [[9,16,10,8,5,8,14,12,14,11],
    [9,16,10,8,5,8,14,12,14,14],
    [9,16,10,8,5,8,14,12,14,15],
    [9,16,10,8,5,8,14,12,14,16],
    [9,16,10,8,5,8,14,14,3,10],
    [9,16,14,13,10,8,4,10,0,0],
    [9,16,14,13,10,8,4,10,0,2],
    [9,16,14,13,10,8,4,10,0,6],
    [9,16,14,13,10,8,4,10,1,0],
    [9,16,14,13,10,8,4,10,1,1],
    [9,16,14,13,10,8,4,10,1,2],
    [9,16,14,13,10,8,4,10,1,5]]

private theorem longThirteen29Targets18_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets18 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets19 : List (List Nat) := [[9,16,14,13,10,8,4,10,1,6],
    [9,16,14,13,10,8,4,10,1,7],
    [9,16,14,13,10,8,4,10,2,3],
    [9,16,14,13,10,8,4,10,2,4],
    [9,16,14,13,10,8,4,10,2,7],
    [9,16,14,13,10,8,4,10,3,2],
    [9,16,14,13,10,8,4,10,3,3],
    [9,16,14,13,10,8,4,10,3,4],
    [9,16,14,13,10,8,4,10,3,6],
    [9,16,14,13,10,8,4,10,3,7],
    [9,16,14,13,10,8,4,10,3,8],
    [9,16,14,13,10,8,4,10,3,9]]

private theorem longThirteen29Targets19_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets19 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets20 : List (List Nat) := [[9,16,14,13,10,8,4,10,4,9],
    [9,16,14,13,10,8,4,10,4,10],
    [9,16,14,13,10,8,4,10,4,12],
    [9,16,14,13,10,8,4,10,4,14],
    [9,16,14,13,10,8,4,10,4,16],
    [9,16,14,13,10,8,4,10,5,9],
    [9,16,14,13,10,8,4,10,5,10],
    [9,16,14,13,10,8,4,10,5,11],
    [9,16,14,13,10,8,4,10,5,12],
    [9,16,14,13,10,8,4,10,5,14],
    [9,16,14,13,10,8,4,10,5,15],
    [9,16,14,13,10,8,4,10,5,16]]

private theorem longThirteen29Targets20_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets20 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets21 : List (List Nat) := [[9,16,14,13,10,8,4,10,5,17],
    [9,16,14,13,10,8,4,10,6,13],
    [9,16,14,13,10,8,4,10,6,17],
    [9,16,14,13,10,8,4,10,7,12],
    [9,16,14,13,10,8,4,10,7,13],
    [9,16,14,13,10,8,4,10,7,14],
    [9,16,14,13,10,8,4,10,7,16],
    [9,16,14,13,10,8,4,10,7,17],
    [9,16,14,13,10,8,4,10,7,18],
    [9,16,14,13,10,8,4,13,0,0],
    [9,16,14,13,10,8,4,13,0,1],
    [9,16,14,13,10,8,4,13,0,2]]

private theorem longThirteen29Targets21_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets21 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets22 : List (List Nat) := [[9,16,14,13,10,8,4,13,0,6],
    [9,16,14,13,10,8,4,13,4,9],
    [9,16,14,13,10,8,4,13,4,10],
    [9,16,14,13,10,8,4,13,4,11],
    [9,16,14,13,10,8,4,13,4,12],
    [9,16,14,13,10,8,4,13,4,14],
    [9,16,14,13,10,8,4,13,4,16],
    [9,16,14,13,10,8,4,14,13,9],
    [9,16,14,13,14,18,4,0,0,10],
    [9,16,14,13,14,18,4,0,0,12],
    [9,16,14,13,14,18,4,0,0,16],
    [9,16,14,13,14,18,4,0,1,10]]

private theorem longThirteen29Targets22_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets22 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets23 : List (List Nat) := [[9,16,14,13,14,18,4,0,1,11],
    [9,16,14,13,14,18,4,0,1,12],
    [9,16,14,13,14,18,4,0,1,15],
    [9,16,14,13,14,18,4,0,1,16],
    [9,16,14,13,14,18,4,0,1,17],
    [9,16,14,13,14,18,4,0,2,9],
    [9,16,14,13,14,18,4,0,2,13],
    [9,16,14,13,14,18,4,0,2,14],
    [9,16,14,13,14,18,4,0,2,17],
    [9,16,14,13,14,18,4,0,3,9],
    [9,16,14,13,14,18,4,0,3,12],
    [9,16,14,13,14,18,4,0,3,13]]

private theorem longThirteen29Targets23_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets23 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets24 : List (List Nat) := [[9,16,14,13,14,18,4,0,3,14],
    [9,16,14,13,14,18,4,0,3,16],
    [9,16,14,13,14,18,4,0,3,17],
    [9,16,14,13,14,18,4,0,3,18],
    [9,16,14,13,14,18,4,0,5,0],
    [9,16,14,13,14,18,4,0,5,2],
    [9,16,14,13,14,18,4,0,5,4],
    [9,16,14,13,14,18,4,0,5,6],
    [9,16,14,13,14,18,4,0,6,0],
    [9,16,14,13,14,18,4,0,6,1],
    [9,16,14,13,14,18,4,0,6,2],
    [9,16,14,13,14,18,4,0,6,4]]

private theorem longThirteen29Targets24_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets24 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets25 : List (List Nat) := [[9,16,14,13,14,18,4,0,6,5],
    [9,16,14,13,14,18,4,0,6,6],
    [9,16,14,13,14,18,4,0,6,7],
    [9,16,14,13,14,18,4,0,7,3],
    [9,16,14,13,14,18,4,0,7,7],
    [9,16,14,13,14,18,4,0,8,2],
    [9,16,14,13,14,18,4,0,8,3],
    [9,16,14,13,14,18,4,0,8,4],
    [9,16,14,13,14,18,4,0,8,6],
    [9,16,14,13,14,18,4,0,8,7],
    [9,16,14,13,14,18,4,0,8,8],
    [9,16,14,13,14,18,4,0,8,9]]

private theorem longThirteen29Targets25_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets25 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets26 : List (List Nat) := [[9,16,14,13,14,18,4,3,0,10],
    [9,16,14,13,14,18,4,3,0,11],
    [9,16,14,13,14,18,4,3,0,12],
    [9,16,14,13,14,18,4,3,0,16],
    [9,16,14,13,14,18,4,3,5,0],
    [9,16,14,13,14,18,4,3,5,1],
    [9,16,14,13,14,18,4,3,5,2],
    [9,16,14,13,14,18,4,3,5,4],
    [9,16,14,13,14,18,4,3,5,6],
    [9,16,14,13,14,18,9,2,10,9],
    [9,16,14,13,14,18,9,2,10,11],
    [9,16,14,13,14,18,9,2,10,15]]

private theorem longThirteen29Targets26_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets26 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets27 : List (List Nat) := [[9,16,14,13,14,18,9,2,10,16],
    [9,16,14,13,14,18,9,2,15,1],
    [9,16,14,13,14,18,9,2,15,4],
    [9,16,14,13,14,18,9,2,15,5],
    [9,16,14,13,14,18,9,2,15,6],
    [9,16,14,13,14,18,9,2,15,9],
    [9,16,14,13,14,18,9,4,4,0],
    [9,16,14,13,14,18,9,9,3,10],
    [9,16,14,18,0,8,9,10,0,0],
    [9,16,14,18,0,8,9,10,0,2],
    [9,16,14,18,0,8,9,10,0,6],
    [9,16,14,18,0,8,9,10,1,0]]

private theorem longThirteen29Targets27_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets27 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets28 : List (List Nat) := [[9,16,14,18,0,8,9,10,1,1],
    [9,16,14,18,0,8,9,10,1,2],
    [9,16,14,18,0,8,9,10,1,5],
    [9,16,14,18,0,8,9,10,1,6],
    [9,16,14,18,0,8,9,10,1,7],
    [9,16,14,18,0,8,9,10,2,3],
    [9,16,14,18,0,8,9,10,2,4],
    [9,16,14,18,0,8,9,10,2,7],
    [9,16,14,18,0,8,9,10,3,2],
    [9,16,14,18,0,8,9,10,3,3],
    [9,16,14,18,0,8,9,10,3,4],
    [9,16,14,18,0,8,9,10,3,6]]

private theorem longThirteen29Targets28_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets28 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets29 : List (List Nat) := [[9,16,14,18,0,8,9,10,3,7],
    [9,16,14,18,0,8,9,10,3,8],
    [9,16,14,18,0,8,9,10,3,9],
    [9,16,14,18,0,8,9,10,4,9],
    [9,16,14,18,0,8,9,10,4,10],
    [9,16,14,18,0,8,9,10,4,12],
    [9,16,14,18,0,8,9,10,4,14],
    [9,16,14,18,0,8,9,10,4,16],
    [9,16,14,18,0,8,9,10,5,9],
    [9,16,14,18,0,8,9,10,5,10],
    [9,16,14,18,0,8,9,10,5,11],
    [9,16,14,18,0,8,9,10,5,12]]

private theorem longThirteen29Targets29_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets29 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets30 : List (List Nat) := [[9,16,14,18,0,8,9,10,5,14],
    [9,16,14,18,0,8,9,10,5,15],
    [9,16,14,18,0,8,9,10,5,16],
    [9,16,14,18,0,8,9,10,5,17],
    [9,16,14,18,0,8,9,10,6,13],
    [9,16,14,18,0,8,9,10,6,17],
    [9,16,14,18,0,8,9,10,7,12],
    [9,16,14,18,0,8,9,10,7,13],
    [9,16,14,18,0,8,9,10,7,14],
    [9,16,14,18,0,8,9,10,7,16],
    [9,16,14,18,0,8,9,10,7,17],
    [9,16,14,18,0,8,9,10,7,18]]

private theorem longThirteen29Targets30_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets30 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets31 : List (List Nat) := [[9,16,14,18,0,8,9,13,0,0],
    [9,16,14,18,0,8,9,13,0,1],
    [9,16,14,18,0,8,9,13,0,2],
    [9,16,14,18,0,8,9,13,0,6],
    [9,16,14,18,0,8,9,13,4,9],
    [9,16,14,18,0,8,9,13,4,10],
    [9,16,14,18,0,8,9,13,4,11],
    [9,16,14,18,0,8,9,13,4,12],
    [9,16,14,18,0,8,9,13,4,14],
    [9,16,14,18,0,8,9,13,4,16],
    [9,16,14,18,0,8,9,14,13,9],
    [9,16,14,18,0,8,14,9,10,1]]

private theorem longThirteen29Targets31_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets31 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets32 : List (List Nat) := [[9,16,14,18,0,8,14,9,10,6],
    [9,16,14,18,0,8,14,9,11,0],
    [9,16,14,18,0,8,14,9,11,1],
    [9,16,14,18,0,8,14,9,11,2],
    [9,16,14,18,0,8,14,9,11,4],
    [9,16,14,18,0,8,14,9,11,5],
    [9,16,14,18,0,8,14,9,11,6],
    [9,16,14,18,0,8,14,9,12,2],
    [9,16,14,18,0,8,14,9,12,4],
    [9,16,14,18,0,8,14,9,12,7],
    [9,16,14,18,0,8,14,9,12,9],
    [9,16,14,18,0,8,14,9,13,1]]

private theorem longThirteen29Targets32_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets32 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets33 : List (List Nat) := [[9,16,14,18,0,8,14,9,13,2],
    [9,16,14,18,0,8,14,9,13,3],
    [9,16,14,18,0,8,14,9,13,4],
    [9,16,14,18,0,8,14,9,13,6],
    [9,16,14,18,0,8,14,9,13,7],
    [9,16,14,18,0,8,14,9,13,8],
    [9,16,14,18,0,8,14,9,13,9],
    [9,16,14,18,0,8,14,9,14,9],
    [9,16,14,18,0,8,14,9,14,11],
    [9,16,14,18,0,8,14,9,14,14],
    [9,16,14,18,0,8,14,9,14,16],
    [9,16,14,18,0,8,14,9,15,9]]

private theorem longThirteen29Targets33_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets33 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets34 : List (List Nat) := [[9,16,14,18,0,8,14,9,15,10],
    [9,16,14,18,0,8,14,9,15,11],
    [9,16,14,18,0,8,14,9,15,12],
    [9,16,14,18,0,8,14,9,15,14],
    [9,16,14,18,0,8,14,9,15,15],
    [9,16,14,18,0,8,14,9,15,16],
    [9,16,14,18,0,8,14,9,16,12],
    [9,16,14,18,0,8,14,9,16,17],
    [9,16,14,18,0,8,14,9,17,11],
    [9,16,14,18,0,8,14,9,17,12],
    [9,16,14,18,0,8,14,9,17,13],
    [9,16,14,18,0,8,14,9,17,16]]

private theorem longThirteen29Targets34_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets34 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets35 : List (List Nat) := [[9,16,14,18,0,8,14,9,17,17],
    [9,16,14,18,0,8,14,9,17,18],
    [9,16,14,18,0,8,14,12,10,1],
    [9,16,14,18,0,8,14,12,10,5],
    [9,16,14,18,0,8,14,12,10,6],
    [9,16,14,18,0,8,14,12,14,9],
    [9,16,14,18,0,8,14,12,14,11],
    [9,16,14,18,0,8,14,12,14,14],
    [9,16,14,18,0,8,14,12,14,15],
    [9,16,14,18,0,8,14,12,14,16],
    [9,16,14,18,0,8,14,14,3,10],
    [9,16,14,18,4,18,14,2,10,9]]

private theorem longThirteen29Targets35_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets35 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets36 : List (List Nat) := [[9,16,14,18,4,18,14,2,10,11],
    [9,16,14,18,4,18,14,2,10,15],
    [9,16,14,18,4,18,14,2,10,16],
    [9,16,14,18,4,18,14,2,15,1],
    [9,16,14,18,4,18,14,2,15,4],
    [9,16,14,18,4,18,14,2,15,5],
    [9,16,14,18,4,18,14,2,15,6],
    [9,16,14,18,4,18,14,2,15,9],
    [9,16,14,18,4,18,14,4,4,0],
    [9,16,14,18,4,18,14,9,3,10],
    [10,1,10,13,10,8,4,10,0,0],
    [10,1,10,13,10,8,4,10,0,2]]

private theorem longThirteen29Targets36_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets36 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets37 : List (List Nat) := [[10,1,10,13,10,8,4,10,0,6],
    [10,1,10,13,10,8,4,10,1,0],
    [10,1,10,13,10,8,4,10,1,1],
    [10,1,10,13,10,8,4,10,1,2],
    [10,1,10,13,10,8,4,10,1,5],
    [10,1,10,13,10,8,4,10,1,6],
    [10,1,10,13,10,8,4,10,1,7],
    [10,1,10,13,10,8,4,10,2,3],
    [10,1,10,13,10,8,4,10,2,4],
    [10,1,10,13,10,8,4,10,2,7],
    [10,1,10,13,10,8,4,10,3,2],
    [10,1,10,13,10,8,4,10,3,3]]

private theorem longThirteen29Targets37_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets37 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets38 : List (List Nat) := [[10,1,10,13,10,8,4,10,3,4],
    [10,1,10,13,10,8,4,10,3,6],
    [10,1,10,13,10,8,4,10,3,7],
    [10,1,10,13,10,8,4,10,3,8],
    [10,1,10,13,10,8,4,10,3,9],
    [10,1,10,13,10,8,4,10,4,9],
    [10,1,10,13,10,8,4,10,4,10],
    [10,1,10,13,10,8,4,10,4,12],
    [10,1,10,13,10,8,4,10,4,14],
    [10,1,10,13,10,8,4,10,4,16],
    [10,1,10,13,10,8,4,10,5,9],
    [10,1,10,13,10,8,4,10,5,10]]

private theorem longThirteen29Targets38_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets38 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets39 : List (List Nat) := [[10,1,10,13,10,8,4,10,5,11],
    [10,1,10,13,10,8,4,10,5,12],
    [10,1,10,13,10,8,4,10,5,14],
    [10,1,10,13,10,8,4,10,5,15],
    [10,1,10,13,10,8,4,10,5,16],
    [10,1,10,13,10,8,4,10,5,17],
    [10,1,10,13,10,8,4,10,6,13],
    [10,1,10,13,10,8,4,10,6,17],
    [10,1,10,13,10,8,4,10,7,12],
    [10,1,10,13,10,8,4,10,7,13],
    [10,1,10,13,10,8,4,10,7,14],
    [10,1,10,13,10,8,4,10,7,16]]

private theorem longThirteen29Targets39_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets39 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets40 : List (List Nat) := [[10,1,10,13,10,8,4,10,7,17],
    [10,1,10,13,10,8,4,10,7,18],
    [10,1,10,13,10,8,4,13,0,0],
    [10,1,10,13,10,8,4,13,0,1],
    [10,1,10,13,10,8,4,13,0,2],
    [10,1,10,13,10,8,4,13,0,6],
    [10,1,10,13,10,8,4,13,4,9],
    [10,1,10,13,10,8,4,13,4,10],
    [10,1,10,13,10,8,4,13,4,11],
    [10,1,10,13,10,8,4,13,4,12],
    [10,1,10,13,10,8,4,13,4,14],
    [10,1,10,13,10,8,4,13,4,16]]

private theorem longThirteen29Targets40_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets40 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets41 : List (List Nat) := [[10,1,10,13,10,8,4,14,13,9],
    [10,1,10,13,14,18,4,0,0,10],
    [10,1,10,13,14,18,4,0,0,12],
    [10,1,10,13,14,18,4,0,0,16],
    [10,1,10,13,14,18,4,0,1,10],
    [10,1,10,13,14,18,4,0,1,11],
    [10,1,10,13,14,18,4,0,1,12],
    [10,1,10,13,14,18,4,0,1,15],
    [10,1,10,13,14,18,4,0,1,16],
    [10,1,10,13,14,18,4,0,1,17],
    [10,1,10,13,14,18,4,0,2,9],
    [10,1,10,13,14,18,4,0,2,13]]

private theorem longThirteen29Targets41_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets41 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets42 : List (List Nat) := [[10,1,10,13,14,18,4,0,2,14],
    [10,1,10,13,14,18,4,0,2,17],
    [10,1,10,13,14,18,4,0,3,9],
    [10,1,10,13,14,18,4,0,3,12],
    [10,1,10,13,14,18,4,0,3,13],
    [10,1,10,13,14,18,4,0,3,14],
    [10,1,10,13,14,18,4,0,3,16],
    [10,1,10,13,14,18,4,0,3,17],
    [10,1,10,13,14,18,4,0,3,18],
    [10,1,10,13,14,18,4,0,5,0],
    [10,1,10,13,14,18,4,0,5,2],
    [10,1,10,13,14,18,4,0,5,4]]

private theorem longThirteen29Targets42_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets42 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets43 : List (List Nat) := [[10,1,10,13,14,18,4,0,5,6],
    [10,1,10,13,14,18,4,0,6,0],
    [10,1,10,13,14,18,4,0,6,1],
    [10,1,10,13,14,18,4,0,6,2],
    [10,1,10,13,14,18,4,0,6,4],
    [10,1,10,13,14,18,4,0,6,5],
    [10,1,10,13,14,18,4,0,6,6],
    [10,1,10,13,14,18,4,0,6,7],
    [10,1,10,13,14,18,4,0,7,3],
    [10,1,10,13,14,18,4,0,7,7],
    [10,1,10,13,14,18,4,0,8,2],
    [10,1,10,13,14,18,4,0,8,3]]

private theorem longThirteen29Targets43_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets43 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets44 : List (List Nat) := [[10,1,10,13,14,18,4,0,8,4],
    [10,1,10,13,14,18,4,0,8,6],
    [10,1,10,13,14,18,4,0,8,7],
    [10,1,10,13,14,18,4,0,8,8],
    [10,1,10,13,14,18,4,0,8,9],
    [10,1,10,13,14,18,4,3,0,10],
    [10,1,10,13,14,18,4,3,0,11],
    [10,1,10,13,14,18,4,3,0,12],
    [10,1,10,13,14,18,4,3,0,16],
    [10,1,10,13,14,18,4,3,5,0],
    [10,1,10,13,14,18,4,3,5,1],
    [10,1,10,13,14,18,4,3,5,2]]

private theorem longThirteen29Targets44_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets44 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets45 : List (List Nat) := [[10,1,10,13,14,18,4,3,5,4],
    [10,1,10,13,14,18,4,3,5,6],
    [10,1,10,13,14,18,9,2,10,9],
    [10,1,10,13,14,18,9,2,10,11],
    [10,1,10,13,14,18,9,2,10,15],
    [10,1,10,13,14,18,9,2,10,16],
    [10,1,10,13,14,18,9,2,15,1],
    [10,1,10,13,14,18,9,2,15,4],
    [10,1,10,13,14,18,9,2,15,5],
    [10,1,10,13,14,18,9,2,15,6],
    [10,1,10,13,14,18,9,2,15,9],
    [10,1,10,13,14,18,9,4,4,0]]

private theorem longThirteen29Targets45_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets45 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets46 : List (List Nat) := [[10,1,10,13,14,18,9,9,3,10],
    [10,1,10,18,0,8,9,10,0,0],
    [10,1,10,18,0,8,9,10,0,2],
    [10,1,10,18,0,8,9,10,0,6],
    [10,1,10,18,0,8,9,10,1,0],
    [10,1,10,18,0,8,9,10,1,1],
    [10,1,10,18,0,8,9,10,1,2],
    [10,1,10,18,0,8,9,10,1,5],
    [10,1,10,18,0,8,9,10,1,6],
    [10,1,10,18,0,8,9,10,1,7],
    [10,1,10,18,0,8,9,10,2,3],
    [10,1,10,18,0,8,9,10,2,4]]

private theorem longThirteen29Targets46_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets46 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets47 : List (List Nat) := [[10,1,10,18,0,8,9,10,2,7],
    [10,1,10,18,0,8,9,10,3,2],
    [10,1,10,18,0,8,9,10,3,3],
    [10,1,10,18,0,8,9,10,3,4],
    [10,1,10,18,0,8,9,10,3,6],
    [10,1,10,18,0,8,9,10,3,7],
    [10,1,10,18,0,8,9,10,3,8],
    [10,1,10,18,0,8,9,10,3,9],
    [10,1,10,18,0,8,9,10,4,9],
    [10,1,10,18,0,8,9,10,4,10],
    [10,1,10,18,0,8,9,10,4,12],
    [10,1,10,18,0,8,9,10,4,14]]

private theorem longThirteen29Targets47_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets47 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets48 : List (List Nat) := [[10,1,10,18,0,8,9,10,4,16],
    [10,1,10,18,0,8,9,10,5,9],
    [10,1,10,18,0,8,9,10,5,10],
    [10,1,10,18,0,8,9,10,5,11],
    [10,1,10,18,0,8,9,10,5,12],
    [10,1,10,18,0,8,9,10,5,14],
    [10,1,10,18,0,8,9,10,5,15],
    [10,1,10,18,0,8,9,10,5,16],
    [10,1,10,18,0,8,9,10,5,17],
    [10,1,10,18,0,8,9,10,6,13],
    [10,1,10,18,0,8,9,10,6,17],
    [10,1,10,18,0,8,9,10,7,12]]

private theorem longThirteen29Targets48_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets48 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets49 : List (List Nat) := [[10,1,10,18,0,8,9,10,7,13],
    [10,1,10,18,0,8,9,10,7,14],
    [10,1,10,18,0,8,9,10,7,16],
    [10,1,10,18,0,8,9,10,7,17],
    [10,1,10,18,0,8,9,10,7,18],
    [10,1,10,18,0,8,9,13,0,0],
    [10,1,10,18,0,8,9,13,0,1],
    [10,1,10,18,0,8,9,13,0,2],
    [10,1,10,18,0,8,9,13,0,6],
    [10,1,10,18,0,8,9,13,4,9],
    [10,1,10,18,0,8,9,13,4,10],
    [10,1,10,18,0,8,9,13,4,11]]

private theorem longThirteen29Targets49_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets49 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets50 : List (List Nat) := [[10,1,10,18,0,8,9,13,4,12],
    [10,1,10,18,0,8,9,13,4,14],
    [10,1,10,18,0,8,9,13,4,16],
    [10,1,10,18,0,8,9,14,13,9],
    [10,1,10,18,0,8,14,9,10,1],
    [10,1,10,18,0,8,14,9,10,6],
    [10,1,10,18,0,8,14,9,11,0],
    [10,1,10,18,0,8,14,9,11,1],
    [10,1,10,18,0,8,14,9,11,2],
    [10,1,10,18,0,8,14,9,11,4],
    [10,1,10,18,0,8,14,9,11,5],
    [10,1,10,18,0,8,14,9,11,6]]

private theorem longThirteen29Targets50_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets50 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets51 : List (List Nat) := [[10,1,10,18,0,8,14,9,12,2],
    [10,1,10,18,0,8,14,9,12,4],
    [10,1,10,18,0,8,14,9,12,7],
    [10,1,10,18,0,8,14,9,12,9],
    [10,1,10,18,0,8,14,9,13,1],
    [10,1,10,18,0,8,14,9,13,2],
    [10,1,10,18,0,8,14,9,13,3],
    [10,1,10,18,0,8,14,9,13,4],
    [10,1,10,18,0,8,14,9,13,6],
    [10,1,10,18,0,8,14,9,13,7],
    [10,1,10,18,0,8,14,9,13,8],
    [10,1,10,18,0,8,14,9,13,9]]

private theorem longThirteen29Targets51_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets51 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets52 : List (List Nat) := [[10,1,10,18,0,8,14,9,14,9],
    [10,1,10,18,0,8,14,9,14,11],
    [10,1,10,18,0,8,14,9,14,14],
    [10,1,10,18,0,8,14,9,14,16],
    [10,1,10,18,0,8,14,9,15,9],
    [10,1,10,18,0,8,14,9,15,10],
    [10,1,10,18,0,8,14,9,15,11],
    [10,1,10,18,0,8,14,9,15,12],
    [10,1,10,18,0,8,14,9,15,14],
    [10,1,10,18,0,8,14,9,15,15],
    [10,1,10,18,0,8,14,9,15,16],
    [10,1,10,18,0,8,14,9,16,12]]

private theorem longThirteen29Targets52_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets52 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets53 : List (List Nat) := [[10,1,10,18,0,8,14,9,16,17],
    [10,1,10,18,0,8,14,9,17,11],
    [10,1,10,18,0,8,14,9,17,12],
    [10,1,10,18,0,8,14,9,17,13],
    [10,1,10,18,0,8,14,9,17,16],
    [10,1,10,18,0,8,14,9,17,17],
    [10,1,10,18,0,8,14,9,17,18],
    [10,1,10,18,0,8,14,12,10,1],
    [10,1,10,18,0,8,14,12,10,5],
    [10,1,10,18,0,8,14,12,10,6],
    [10,1,10,18,0,8,14,12,14,9],
    [10,1,10,18,0,8,14,12,14,11]]

private theorem longThirteen29Targets53_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets53 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets54 : List (List Nat) := [[10,1,10,18,0,8,14,12,14,14],
    [10,1,10,18,0,8,14,12,14,15],
    [10,1,10,18,0,8,14,12,14,16],
    [10,1,10,18,0,8,14,14,3,10],
    [10,1,10,18,4,18,14,2,10,9],
    [10,1,10,18,4,18,14,2,10,11],
    [10,1,10,18,4,18,14,2,10,15],
    [10,1,10,18,4,18,14,2,10,16],
    [10,1,10,18,4,18,14,2,15,1],
    [10,1,10,18,4,18,14,2,15,4],
    [10,1,10,18,4,18,14,2,15,5],
    [10,1,10,18,4,18,14,2,15,6]]

private theorem longThirteen29Targets54_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets54 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets55 : List (List Nat) := [[10,1,10,18,4,18,14,2,15,9],
    [10,1,10,18,4,18,14,4,4,0],
    [10,1,10,18,4,18,14,9,3,10],
    [10,1,15,3,10,18,4,0,0,10],
    [10,1,15,3,10,18,4,0,0,12],
    [10,1,15,3,10,18,4,0,0,16],
    [10,1,15,3,10,18,4,0,1,10],
    [10,1,15,3,10,18,4,0,1,11],
    [10,1,15,3,10,18,4,0,1,12],
    [10,1,15,3,10,18,4,0,1,15],
    [10,1,15,3,10,18,4,0,1,16],
    [10,1,15,3,10,18,4,0,1,17]]

private theorem longThirteen29Targets55_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets55 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets56 : List (List Nat) := [[10,1,15,3,10,18,4,0,2,9],
    [10,1,15,3,10,18,4,0,2,13],
    [10,1,15,3,10,18,4,0,2,14],
    [10,1,15,3,10,18,4,0,2,17],
    [10,1,15,3,10,18,4,0,3,9],
    [10,1,15,3,10,18,4,0,3,12],
    [10,1,15,3,10,18,4,0,3,13],
    [10,1,15,3,10,18,4,0,3,14],
    [10,1,15,3,10,18,4,0,3,16],
    [10,1,15,3,10,18,4,0,3,17],
    [10,1,15,3,10,18,4,0,3,18],
    [10,1,15,3,10,18,4,0,5,0]]

private theorem longThirteen29Targets56_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets56 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets57 : List (List Nat) := [[10,1,15,3,10,18,4,0,5,2],
    [10,1,15,3,10,18,4,0,5,4],
    [10,1,15,3,10,18,4,0,5,6],
    [10,1,15,3,10,18,4,0,6,0],
    [10,1,15,3,10,18,4,0,6,1],
    [10,1,15,3,10,18,4,0,6,2],
    [10,1,15,3,10,18,4,0,6,4],
    [10,1,15,3,10,18,4,0,6,5],
    [10,1,15,3,10,18,4,0,6,6],
    [10,1,15,3,10,18,4,0,6,7],
    [10,1,15,3,10,18,4,0,7,3],
    [10,1,15,3,10,18,4,0,7,7]]

private theorem longThirteen29Targets57_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets57 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets58 : List (List Nat) := [[10,1,15,3,10,18,4,0,8,2],
    [10,1,15,3,10,18,4,0,8,3],
    [10,1,15,3,10,18,4,0,8,4],
    [10,1,15,3,10,18,4,0,8,6],
    [10,1,15,3,10,18,4,0,8,7],
    [10,1,15,3,10,18,4,0,8,8],
    [10,1,15,3,10,18,4,0,8,9],
    [10,1,15,3,10,18,4,3,0,10],
    [10,1,15,3,10,18,4,3,0,11],
    [10,1,15,3,10,18,4,3,0,12],
    [10,1,15,3,10,18,4,3,0,16],
    [10,1,15,3,10,18,4,3,5,0]]

private theorem longThirteen29Targets58_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets58 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets59 : List (List Nat) := [[10,1,15,3,10,18,4,3,5,1],
    [10,1,15,3,10,18,4,3,5,2],
    [10,1,15,3,10,18,4,3,5,4],
    [10,1,15,3,10,18,4,3,5,6],
    [10,1,15,3,10,18,9,2,10,9],
    [10,1,15,3,10,18,9,2,10,11],
    [10,1,15,3,10,18,9,2,10,15],
    [10,1,15,3,10,18,9,2,10,16],
    [10,1,15,3,10,18,9,2,15,1],
    [10,1,15,3,10,18,9,2,15,4],
    [10,1,15,3,10,18,9,2,15,5],
    [10,1,15,3,10,18,9,2,15,6]]

private theorem longThirteen29Targets59_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets59 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets60 : List (List Nat) := [[10,1,15,3,10,18,9,2,15,9],
    [10,1,15,3,10,18,9,4,4,0],
    [10,1,15,3,10,18,9,9,3,10],
    [10,1,15,3,15,8,4,10,0,0],
    [10,1,15,3,15,8,4,10,0,2],
    [10,1,15,3,15,8,4,10,0,6],
    [10,1,15,3,15,8,4,10,1,0],
    [10,1,15,3,15,8,4,10,1,1],
    [10,1,15,3,15,8,4,10,1,2],
    [10,1,15,3,15,8,4,10,1,5],
    [10,1,15,3,15,8,4,10,1,6],
    [10,1,15,3,15,8,4,10,1,7]]

private theorem longThirteen29Targets60_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets60 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets61 : List (List Nat) := [[10,1,15,3,15,8,4,10,2,3],
    [10,1,15,3,15,8,4,10,2,4],
    [10,1,15,3,15,8,4,10,2,7],
    [10,1,15,3,15,8,4,10,3,2],
    [10,1,15,3,15,8,4,10,3,3],
    [10,1,15,3,15,8,4,10,3,4],
    [10,1,15,3,15,8,4,10,3,6],
    [10,1,15,3,15,8,4,10,3,7],
    [10,1,15,3,15,8,4,10,3,8],
    [10,1,15,3,15,8,4,10,3,9],
    [10,1,15,3,15,8,4,10,4,9],
    [10,1,15,3,15,8,4,10,4,10]]

private theorem longThirteen29Targets61_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets61 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets62 : List (List Nat) := [[10,1,15,3,15,8,4,10,4,12],
    [10,1,15,3,15,8,4,10,4,14],
    [10,1,15,3,15,8,4,10,4,16],
    [10,1,15,3,15,8,4,10,5,9],
    [10,1,15,3,15,8,4,10,5,10],
    [10,1,15,3,15,8,4,10,5,11],
    [10,1,15,3,15,8,4,10,5,12],
    [10,1,15,3,15,8,4,10,5,14],
    [10,1,15,3,15,8,4,10,5,15],
    [10,1,15,3,15,8,4,10,5,16],
    [10,1,15,3,15,8,4,10,5,17],
    [10,1,15,3,15,8,4,10,6,13]]

private theorem longThirteen29Targets62_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets62 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets63 : List (List Nat) := [[10,1,15,3,15,8,4,10,6,17],
    [10,1,15,3,15,8,4,10,7,12],
    [10,1,15,3,15,8,4,10,7,13],
    [10,1,15,3,15,8,4,10,7,14],
    [10,1,15,3,15,8,4,10,7,16],
    [10,1,15,3,15,8,4,10,7,17],
    [10,1,15,3,15,8,4,10,7,18],
    [10,1,15,3,15,8,4,13,0,0],
    [10,1,15,3,15,8,4,13,0,1],
    [10,1,15,3,15,8,4,13,0,2],
    [10,1,15,3,15,8,4,13,0,6],
    [10,1,15,3,15,8,4,13,4,9]]

private theorem longThirteen29Targets63_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets63 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets64 : List (List Nat) := [[10,1,15,3,15,8,4,13,4,10],
    [10,1,15,3,15,8,4,13,4,11],
    [10,1,15,3,15,8,4,13,4,12],
    [10,1,15,3,15,8,4,13,4,14],
    [10,1,15,3,15,8,4,13,4,16],
    [10,1,15,3,15,8,4,14,13,9],
    [10,1,15,8,0,18,14,2,10,9],
    [10,1,15,8,0,18,14,2,10,11],
    [10,1,15,8,0,18,14,2,10,15],
    [10,1,15,8,0,18,14,2,10,16],
    [10,1,15,8,0,18,14,2,15,1],
    [10,1,15,8,0,18,14,2,15,4]]

private theorem longThirteen29Targets64_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets64 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets65 : List (List Nat) := [[10,1,15,8,0,18,14,2,15,5],
    [10,1,15,8,0,18,14,2,15,6],
    [10,1,15,8,0,18,14,2,15,9],
    [10,1,15,8,0,18,14,4,4,0],
    [10,1,15,8,0,18,14,9,3,10],
    [10,1,15,8,5,8,9,10,0,0],
    [10,1,15,8,5,8,9,10,0,2],
    [10,1,15,8,5,8,9,10,0,6],
    [10,1,15,8,5,8,9,10,1,0],
    [10,1,15,8,5,8,9,10,1,1],
    [10,1,15,8,5,8,9,10,1,2],
    [10,1,15,8,5,8,9,10,1,5]]

private theorem longThirteen29Targets65_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets65 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets66 : List (List Nat) := [[10,1,15,8,5,8,9,10,1,6],
    [10,1,15,8,5,8,9,10,1,7],
    [10,1,15,8,5,8,9,10,2,3],
    [10,1,15,8,5,8,9,10,2,4],
    [10,1,15,8,5,8,9,10,2,7],
    [10,1,15,8,5,8,9,10,3,2],
    [10,1,15,8,5,8,9,10,3,3],
    [10,1,15,8,5,8,9,10,3,4],
    [10,1,15,8,5,8,9,10,3,6],
    [10,1,15,8,5,8,9,10,3,7],
    [10,1,15,8,5,8,9,10,3,8],
    [10,1,15,8,5,8,9,10,3,9]]

private theorem longThirteen29Targets66_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets66 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets67 : List (List Nat) := [[10,1,15,8,5,8,9,10,4,9],
    [10,1,15,8,5,8,9,10,4,10],
    [10,1,15,8,5,8,9,10,4,12],
    [10,1,15,8,5,8,9,10,4,14],
    [10,1,15,8,5,8,9,10,4,16],
    [10,1,15,8,5,8,9,10,5,9],
    [10,1,15,8,5,8,9,10,5,10],
    [10,1,15,8,5,8,9,10,5,11],
    [10,1,15,8,5,8,9,10,5,12],
    [10,1,15,8,5,8,9,10,5,14],
    [10,1,15,8,5,8,9,10,5,15],
    [10,1,15,8,5,8,9,10,5,16]]

private theorem longThirteen29Targets67_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets67 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets68 : List (List Nat) := [[10,1,15,8,5,8,9,10,5,17],
    [10,1,15,8,5,8,9,10,6,13],
    [10,1,15,8,5,8,9,10,6,17],
    [10,1,15,8,5,8,9,10,7,12],
    [10,1,15,8,5,8,9,10,7,13],
    [10,1,15,8,5,8,9,10,7,14],
    [10,1,15,8,5,8,9,10,7,16],
    [10,1,15,8,5,8,9,10,7,17],
    [10,1,15,8,5,8,9,10,7,18],
    [10,1,15,8,5,8,9,13,0,0],
    [10,1,15,8,5,8,9,13,0,1],
    [10,1,15,8,5,8,9,13,0,2]]

private theorem longThirteen29Targets68_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets68 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets69 : List (List Nat) := [[10,1,15,8,5,8,9,13,0,6],
    [10,1,15,8,5,8,9,13,4,9],
    [10,1,15,8,5,8,9,13,4,10],
    [10,1,15,8,5,8,9,13,4,11],
    [10,1,15,8,5,8,9,13,4,12],
    [10,1,15,8,5,8,9,13,4,14],
    [10,1,15,8,5,8,9,13,4,16],
    [10,1,15,8,5,8,9,14,13,9],
    [10,1,15,8,5,8,14,9,10,1],
    [10,1,15,8,5,8,14,9,10,6],
    [10,1,15,8,5,8,14,9,11,0],
    [10,1,15,8,5,8,14,9,11,1]]

private theorem longThirteen29Targets69_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets69 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets70 : List (List Nat) := [[10,1,15,8,5,8,14,9,11,2],
    [10,1,15,8,5,8,14,9,11,4],
    [10,1,15,8,5,8,14,9,11,5],
    [10,1,15,8,5,8,14,9,11,6],
    [10,1,15,8,5,8,14,9,12,2],
    [10,1,15,8,5,8,14,9,12,4],
    [10,1,15,8,5,8,14,9,12,7],
    [10,1,15,8,5,8,14,9,12,9],
    [10,1,15,8,5,8,14,9,13,1],
    [10,1,15,8,5,8,14,9,13,2],
    [10,1,15,8,5,8,14,9,13,3],
    [10,1,15,8,5,8,14,9,13,4]]

private theorem longThirteen29Targets70_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets70 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets71 : List (List Nat) := [[10,1,15,8,5,8,14,9,13,6],
    [10,1,15,8,5,8,14,9,13,7],
    [10,1,15,8,5,8,14,9,13,8],
    [10,1,15,8,5,8,14,9,13,9],
    [10,1,15,8,5,8,14,9,14,9],
    [10,1,15,8,5,8,14,9,14,11],
    [10,1,15,8,5,8,14,9,14,14],
    [10,1,15,8,5,8,14,9,14,16],
    [10,1,15,8,5,8,14,9,15,9],
    [10,1,15,8,5,8,14,9,15,10],
    [10,1,15,8,5,8,14,9,15,11],
    [10,1,15,8,5,8,14,9,15,12]]

private theorem longThirteen29Targets71_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets71 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets72 : List (List Nat) := [[10,1,15,8,5,8,14,9,15,14],
    [10,1,15,8,5,8,14,9,15,15],
    [10,1,15,8,5,8,14,9,15,16],
    [10,1,15,8,5,8,14,9,16,12],
    [10,1,15,8,5,8,14,9,16,17],
    [10,1,15,8,5,8,14,9,17,11],
    [10,1,15,8,5,8,14,9,17,12],
    [10,1,15,8,5,8,14,9,17,13],
    [10,1,15,8,5,8,14,9,17,16],
    [10,1,15,8,5,8,14,9,17,17],
    [10,1,15,8,5,8,14,9,17,18],
    [10,1,15,8,5,8,14,12,10,1]]

private theorem longThirteen29Targets72_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets72 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets73 : List (List Nat) := [[10,1,15,8,5,8,14,12,10,5],
    [10,1,15,8,5,8,14,12,10,6],
    [10,1,15,8,5,8,14,12,14,9],
    [10,1,15,8,5,8,14,12,14,11],
    [10,1,15,8,5,8,14,12,14,14],
    [10,1,15,8,5,8,14,12,14,15],
    [10,1,15,8,5,8,14,12,14,16],
    [10,1,15,8,5,8,14,14,3,10],
    [10,6,0,14,0,8,9,10,0,0],
    [10,6,0,14,0,8,9,10,0,2],
    [10,6,0,14,0,8,9,10,0,6],
    [10,6,0,14,0,8,9,10,1,0]]

private theorem longThirteen29Targets73_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets73 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets74 : List (List Nat) := [[10,6,0,14,0,8,9,10,1,1],
    [10,6,0,14,0,8,9,10,1,2],
    [10,6,0,14,0,8,9,10,1,5],
    [10,6,0,14,0,8,9,10,1,6],
    [10,6,0,14,0,8,9,10,1,7],
    [10,6,0,14,0,8,9,10,2,3],
    [10,6,0,14,0,8,9,10,2,4],
    [10,6,0,14,0,8,9,10,2,7],
    [10,6,0,14,0,8,9,10,3,2],
    [10,6,0,14,0,8,9,10,3,3],
    [10,6,0,14,0,8,9,10,3,4],
    [10,6,0,14,0,8,9,10,3,6]]

private theorem longThirteen29Targets74_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets74 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets75 : List (List Nat) := [[10,6,0,14,0,8,9,10,3,7],
    [10,6,0,14,0,8,9,10,3,8],
    [10,6,0,14,0,8,9,10,3,9],
    [10,6,0,14,0,8,9,10,4,9],
    [10,6,0,14,0,8,9,10,4,10],
    [10,6,0,14,0,8,9,10,4,12],
    [10,6,0,14,0,8,9,10,4,14],
    [10,6,0,14,0,8,9,10,4,16],
    [10,6,0,14,0,8,9,10,5,9],
    [10,6,0,14,0,8,9,10,5,10],
    [10,6,0,14,0,8,9,10,5,11],
    [10,6,0,14,0,8,9,10,5,12]]

private theorem longThirteen29Targets75_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets75 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets76 : List (List Nat) := [[10,6,0,14,0,8,9,10,5,14],
    [10,6,0,14,0,8,9,10,5,15],
    [10,6,0,14,0,8,9,10,5,16],
    [10,6,0,14,0,8,9,10,5,17],
    [10,6,0,14,0,8,9,10,6,13],
    [10,6,0,14,0,8,9,10,6,17],
    [10,6,0,14,0,8,9,10,7,12],
    [10,6,0,14,0,8,9,10,7,13],
    [10,6,0,14,0,8,9,10,7,14],
    [10,6,0,14,0,8,9,10,7,16],
    [10,6,0,14,0,8,9,10,7,17],
    [10,6,0,14,0,8,9,10,7,18]]

private theorem longThirteen29Targets76_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets76 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets77 : List (List Nat) := [[10,6,0,14,0,8,9,13,0,0],
    [10,6,0,14,0,8,9,13,0,1],
    [10,6,0,14,0,8,9,13,0,2],
    [10,6,0,14,0,8,9,13,0,6],
    [10,6,0,14,0,8,9,13,4,9],
    [10,6,0,14,0,8,9,13,4,10],
    [10,6,0,14,0,8,9,13,4,11],
    [10,6,0,14,0,8,9,13,4,12],
    [10,6,0,14,0,8,9,13,4,14],
    [10,6,0,14,0,8,9,13,4,16],
    [10,6,0,14,0,8,9,14,13,9],
    [10,6,0,14,0,8,14,9,10,1]]

private theorem longThirteen29Targets77_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets77 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets78 : List (List Nat) := [[10,6,0,14,0,8,14,9,10,6],
    [10,6,0,14,0,8,14,9,11,0],
    [10,6,0,14,0,8,14,9,11,1],
    [10,6,0,14,0,8,14,9,11,2],
    [10,6,0,14,0,8,14,9,11,4],
    [10,6,0,14,0,8,14,9,11,5],
    [10,6,0,14,0,8,14,9,11,6],
    [10,6,0,14,0,8,14,9,12,2],
    [10,6,0,14,0,8,14,9,12,4],
    [10,6,0,14,0,8,14,9,12,7],
    [10,6,0,14,0,8,14,9,12,9],
    [10,6,0,14,0,8,14,9,13,1]]

private theorem longThirteen29Targets78_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets78 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets79 : List (List Nat) := [[10,6,0,14,0,8,14,9,13,2],
    [10,6,0,14,0,8,14,9,13,3],
    [10,6,0,14,0,8,14,9,13,4],
    [10,6,0,14,0,8,14,9,13,6],
    [10,6,0,14,0,8,14,9,13,7],
    [10,6,0,14,0,8,14,9,13,8],
    [10,6,0,14,0,8,14,9,13,9],
    [10,6,0,14,0,8,14,9,14,9],
    [10,6,0,14,0,8,14,9,14,11],
    [10,6,0,14,0,8,14,9,14,14],
    [10,6,0,14,0,8,14,9,14,16],
    [10,6,0,14,0,8,14,9,15,9]]

private theorem longThirteen29Targets79_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets79 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets80 : List (List Nat) := [[10,6,0,14,0,8,14,9,15,10],
    [10,6,0,14,0,8,14,9,15,11],
    [10,6,0,14,0,8,14,9,15,12],
    [10,6,0,14,0,8,14,9,15,14],
    [10,6,0,14,0,8,14,9,15,15],
    [10,6,0,14,0,8,14,9,15,16],
    [10,6,0,14,0,8,14,9,16,12],
    [10,6,0,14,0,8,14,9,16,17],
    [10,6,0,14,0,8,14,9,17,11],
    [10,6,0,14,0,8,14,9,17,12],
    [10,6,0,14,0,8,14,9,17,13],
    [10,6,0,14,0,8,14,9,17,16]]

private theorem longThirteen29Targets80_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets80 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets81 : List (List Nat) := [[10,6,0,14,0,8,14,9,17,17],
    [10,6,0,14,0,8,14,9,17,18],
    [10,6,0,14,0,8,14,12,10,1],
    [10,6,0,14,0,8,14,12,10,5],
    [10,6,0,14,0,8,14,12,10,6],
    [10,6,0,14,0,8,14,12,14,9],
    [10,6,0,14,0,8,14,12,14,11],
    [10,6,0,14,0,8,14,12,14,14],
    [10,6,0,14,0,8,14,12,14,15],
    [10,6,0,14,0,8,14,12,14,16],
    [10,6,0,14,0,8,14,14,3,10],
    [10,6,0,14,4,18,14,2,10,9]]

private theorem longThirteen29Targets81_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets81 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets82 : List (List Nat) := [[10,6,0,14,4,18,14,2,10,11],
    [10,6,0,14,4,18,14,2,10,15],
    [10,6,0,14,4,18,14,2,10,16],
    [10,6,0,14,4,18,14,2,15,1],
    [10,6,0,14,4,18,14,2,15,4],
    [10,6,0,14,4,18,14,2,15,5],
    [10,6,0,14,4,18,14,2,15,6],
    [10,6,0,14,4,18,14,2,15,9],
    [10,6,0,14,4,18,14,4,4,0],
    [10,6,0,14,4,18,14,9,3,10],
    [10,6,0,18,10,8,4,10,0,0],
    [10,6,0,18,10,8,4,10,0,2]]

private theorem longThirteen29Targets82_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets82 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets83 : List (List Nat) := [[10,6,0,18,10,8,4,10,0,6],
    [10,6,0,18,10,8,4,10,1,0],
    [10,6,0,18,10,8,4,10,1,1],
    [10,6,0,18,10,8,4,10,1,2],
    [10,6,0,18,10,8,4,10,1,5],
    [10,6,0,18,10,8,4,10,1,6],
    [10,6,0,18,10,8,4,10,1,7],
    [10,6,0,18,10,8,4,10,2,3],
    [10,6,0,18,10,8,4,10,2,4],
    [10,6,0,18,10,8,4,10,2,7],
    [10,6,0,18,10,8,4,10,3,2],
    [10,6,0,18,10,8,4,10,3,3]]

private theorem longThirteen29Targets83_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets83 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets84 : List (List Nat) := [[10,6,0,18,10,8,4,10,3,4],
    [10,6,0,18,10,8,4,10,3,6],
    [10,6,0,18,10,8,4,10,3,7],
    [10,6,0,18,10,8,4,10,3,8],
    [10,6,0,18,10,8,4,10,3,9],
    [10,6,0,18,10,8,4,10,4,9],
    [10,6,0,18,10,8,4,10,4,10],
    [10,6,0,18,10,8,4,10,4,12],
    [10,6,0,18,10,8,4,10,4,14],
    [10,6,0,18,10,8,4,10,4,16],
    [10,6,0,18,10,8,4,10,5,9],
    [10,6,0,18,10,8,4,10,5,10]]

private theorem longThirteen29Targets84_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets84 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets85 : List (List Nat) := [[10,6,0,18,10,8,4,10,5,11],
    [10,6,0,18,10,8,4,10,5,12],
    [10,6,0,18,10,8,4,10,5,14],
    [10,6,0,18,10,8,4,10,5,15],
    [10,6,0,18,10,8,4,10,5,16],
    [10,6,0,18,10,8,4,10,5,17],
    [10,6,0,18,10,8,4,10,6,13],
    [10,6,0,18,10,8,4,10,6,17],
    [10,6,0,18,10,8,4,10,7,12],
    [10,6,0,18,10,8,4,10,7,13],
    [10,6,0,18,10,8,4,10,7,14],
    [10,6,0,18,10,8,4,10,7,16]]

private theorem longThirteen29Targets85_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets85 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets86 : List (List Nat) := [[10,6,0,18,10,8,4,10,7,17],
    [10,6,0,18,10,8,4,10,7,18],
    [10,6,0,18,10,8,4,13,0,0],
    [10,6,0,18,10,8,4,13,0,1],
    [10,6,0,18,10,8,4,13,0,2],
    [10,6,0,18,10,8,4,13,0,6],
    [10,6,0,18,10,8,4,13,4,9],
    [10,6,0,18,10,8,4,13,4,10],
    [10,6,0,18,10,8,4,13,4,11],
    [10,6,0,18,10,8,4,13,4,12],
    [10,6,0,18,10,8,4,13,4,14],
    [10,6,0,18,10,8,4,13,4,16]]

private theorem longThirteen29Targets86_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets86 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets87 : List (List Nat) := [[10,6,0,18,10,8,4,14,13,9],
    [10,6,0,18,14,18,4,0,0,10],
    [10,6,0,18,14,18,4,0,0,12],
    [10,6,0,18,14,18,4,0,0,16],
    [10,6,0,18,14,18,4,0,1,10],
    [10,6,0,18,14,18,4,0,1,11],
    [10,6,0,18,14,18,4,0,1,12],
    [10,6,0,18,14,18,4,0,1,15],
    [10,6,0,18,14,18,4,0,1,16],
    [10,6,0,18,14,18,4,0,1,17],
    [10,6,0,18,14,18,4,0,2,9],
    [10,6,0,18,14,18,4,0,2,13]]

private theorem longThirteen29Targets87_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets87 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets88 : List (List Nat) := [[10,6,0,18,14,18,4,0,2,14],
    [10,6,0,18,14,18,4,0,2,17],
    [10,6,0,18,14,18,4,0,3,9],
    [10,6,0,18,14,18,4,0,3,12],
    [10,6,0,18,14,18,4,0,3,13],
    [10,6,0,18,14,18,4,0,3,14],
    [10,6,0,18,14,18,4,0,3,16],
    [10,6,0,18,14,18,4,0,3,17],
    [10,6,0,18,14,18,4,0,3,18],
    [10,6,0,18,14,18,4,0,5,0],
    [10,6,0,18,14,18,4,0,5,2],
    [10,6,0,18,14,18,4,0,5,4]]

private theorem longThirteen29Targets88_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets88 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets89 : List (List Nat) := [[10,6,0,18,14,18,4,0,5,6],
    [10,6,0,18,14,18,4,0,6,0],
    [10,6,0,18,14,18,4,0,6,1],
    [10,6,0,18,14,18,4,0,6,2],
    [10,6,0,18,14,18,4,0,6,4],
    [10,6,0,18,14,18,4,0,6,5],
    [10,6,0,18,14,18,4,0,6,6],
    [10,6,0,18,14,18,4,0,6,7],
    [10,6,0,18,14,18,4,0,7,3],
    [10,6,0,18,14,18,4,0,7,7],
    [10,6,0,18,14,18,4,0,8,2],
    [10,6,0,18,14,18,4,0,8,3]]

private theorem longThirteen29Targets89_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets89 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets90 : List (List Nat) := [[10,6,0,18,14,18,4,0,8,4],
    [10,6,0,18,14,18,4,0,8,6],
    [10,6,0,18,14,18,4,0,8,7],
    [10,6,0,18,14,18,4,0,8,8],
    [10,6,0,18,14,18,4,0,8,9],
    [10,6,0,18,14,18,4,3,0,10],
    [10,6,0,18,14,18,4,3,0,11],
    [10,6,0,18,14,18,4,3,0,12],
    [10,6,0,18,14,18,4,3,0,16],
    [10,6,0,18,14,18,4,3,5,0],
    [10,6,0,18,14,18,4,3,5,1],
    [10,6,0,18,14,18,4,3,5,2]]

private theorem longThirteen29Targets90_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets90 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets91 : List (List Nat) := [[10,6,0,18,14,18,4,3,5,4],
    [10,6,0,18,14,18,4,3,5,6],
    [10,6,0,18,14,18,9,2,10,9],
    [10,6,0,18,14,18,9,2,10,11],
    [10,6,0,18,14,18,9,2,10,15],
    [10,6,0,18,14,18,9,2,10,16],
    [10,6,0,18,14,18,9,2,15,1],
    [10,6,0,18,14,18,9,2,15,4],
    [10,6,0,18,14,18,9,2,15,5],
    [10,6,0,18,14,18,9,2,15,6],
    [10,6,0,18,14,18,9,2,15,9],
    [10,6,0,18,14,18,9,4,4,0]]

private theorem longThirteen29Targets91_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets91 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets92 : List (List Nat) := [[10,6,0,18,14,18,9,9,3,10],
    [10,6,5,4,0,18,14,2,10,9],
    [10,6,5,4,0,18,14,2,10,11],
    [10,6,5,4,0,18,14,2,10,15],
    [10,6,5,4,0,18,14,2,10,16],
    [10,6,5,4,0,18,14,2,15,1],
    [10,6,5,4,0,18,14,2,15,4],
    [10,6,5,4,0,18,14,2,15,5],
    [10,6,5,4,0,18,14,2,15,6],
    [10,6,5,4,0,18,14,2,15,9],
    [10,6,5,4,0,18,14,4,4,0],
    [10,6,5,4,0,18,14,9,3,10]]

private theorem longThirteen29Targets92_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets92 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets93 : List (List Nat) := [[10,6,5,4,5,8,9,10,0,0],
    [10,6,5,4,5,8,9,10,0,2],
    [10,6,5,4,5,8,9,10,0,6],
    [10,6,5,4,5,8,9,10,1,0],
    [10,6,5,4,5,8,9,10,1,1],
    [10,6,5,4,5,8,9,10,1,2],
    [10,6,5,4,5,8,9,10,1,5],
    [10,6,5,4,5,8,9,10,1,6],
    [10,6,5,4,5,8,9,10,1,7],
    [10,6,5,4,5,8,9,10,2,3],
    [10,6,5,4,5,8,9,10,2,4],
    [10,6,5,4,5,8,9,10,2,7]]

private theorem longThirteen29Targets93_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets93 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets94 : List (List Nat) := [[10,6,5,4,5,8,9,10,3,2],
    [10,6,5,4,5,8,9,10,3,3],
    [10,6,5,4,5,8,9,10,3,4],
    [10,6,5,4,5,8,9,10,3,6],
    [10,6,5,4,5,8,9,10,3,7],
    [10,6,5,4,5,8,9,10,3,8],
    [10,6,5,4,5,8,9,10,3,9],
    [10,6,5,4,5,8,9,10,4,9],
    [10,6,5,4,5,8,9,10,4,10],
    [10,6,5,4,5,8,9,10,4,12],
    [10,6,5,4,5,8,9,10,4,14],
    [10,6,5,4,5,8,9,10,4,16]]

private theorem longThirteen29Targets94_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets94 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets95 : List (List Nat) := [[10,6,5,4,5,8,9,10,5,9],
    [10,6,5,4,5,8,9,10,5,10],
    [10,6,5,4,5,8,9,10,5,11],
    [10,6,5,4,5,8,9,10,5,12],
    [10,6,5,4,5,8,9,10,5,14],
    [10,6,5,4,5,8,9,10,5,15],
    [10,6,5,4,5,8,9,10,5,16],
    [10,6,5,4,5,8,9,10,5,17],
    [10,6,5,4,5,8,9,10,6,13],
    [10,6,5,4,5,8,9,10,6,17],
    [10,6,5,4,5,8,9,10,7,12],
    [10,6,5,4,5,8,9,10,7,13]]

private theorem longThirteen29Targets95_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets95 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets96 : List (List Nat) := [[10,6,5,4,5,8,9,10,7,14],
    [10,6,5,4,5,8,9,10,7,16],
    [10,6,5,4,5,8,9,10,7,17],
    [10,6,5,4,5,8,9,10,7,18],
    [10,6,5,4,5,8,9,13,0,0],
    [10,6,5,4,5,8,9,13,0,1],
    [10,6,5,4,5,8,9,13,0,2],
    [10,6,5,4,5,8,9,13,0,6],
    [10,6,5,4,5,8,9,13,4,9],
    [10,6,5,4,5,8,9,13,4,10],
    [10,6,5,4,5,8,9,13,4,11],
    [10,6,5,4,5,8,9,13,4,12]]

private theorem longThirteen29Targets96_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets96 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets97 : List (List Nat) := [[10,6,5,4,5,8,9,13,4,14],
    [10,6,5,4,5,8,9,13,4,16],
    [10,6,5,4,5,8,9,14,13,9],
    [10,6,5,4,5,8,14,9,10,1],
    [10,6,5,4,5,8,14,9,10,6],
    [10,6,5,4,5,8,14,9,11,0],
    [10,6,5,4,5,8,14,9,11,1],
    [10,6,5,4,5,8,14,9,11,2],
    [10,6,5,4,5,8,14,9,11,4],
    [10,6,5,4,5,8,14,9,11,5],
    [10,6,5,4,5,8,14,9,11,6],
    [10,6,5,4,5,8,14,9,12,2]]

private theorem longThirteen29Targets97_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets97 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets98 : List (List Nat) := [[10,6,5,4,5,8,14,9,12,4],
    [10,6,5,4,5,8,14,9,12,7],
    [10,6,5,4,5,8,14,9,12,9],
    [10,6,5,4,5,8,14,9,13,1],
    [10,6,5,4,5,8,14,9,13,2],
    [10,6,5,4,5,8,14,9,13,3],
    [10,6,5,4,5,8,14,9,13,4],
    [10,6,5,4,5,8,14,9,13,6],
    [10,6,5,4,5,8,14,9,13,7],
    [10,6,5,4,5,8,14,9,13,8],
    [10,6,5,4,5,8,14,9,13,9],
    [10,6,5,4,5,8,14,9,14,9]]

private theorem longThirteen29Targets98_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets98 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets99 : List (List Nat) := [[10,6,5,4,5,8,14,9,14,11],
    [10,6,5,4,5,8,14,9,14,14],
    [10,6,5,4,5,8,14,9,14,16],
    [10,6,5,4,5,8,14,9,15,9],
    [10,6,5,4,5,8,14,9,15,10],
    [10,6,5,4,5,8,14,9,15,11],
    [10,6,5,4,5,8,14,9,15,12],
    [10,6,5,4,5,8,14,9,15,14],
    [10,6,5,4,5,8,14,9,15,15],
    [10,6,5,4,5,8,14,9,15,16],
    [10,6,5,4,5,8,14,9,16,12],
    [10,6,5,4,5,8,14,9,16,17]]

private theorem longThirteen29Targets99_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets99 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets100 : List (List Nat) := [[10,6,5,4,5,8,14,9,17,11],
    [10,6,5,4,5,8,14,9,17,12],
    [10,6,5,4,5,8,14,9,17,13],
    [10,6,5,4,5,8,14,9,17,16],
    [10,6,5,4,5,8,14,9,17,17],
    [10,6,5,4,5,8,14,9,17,18],
    [10,6,5,4,5,8,14,12,10,1],
    [10,6,5,4,5,8,14,12,10,5],
    [10,6,5,4,5,8,14,12,10,6],
    [10,6,5,4,5,8,14,12,14,9],
    [10,6,5,4,5,8,14,12,14,11],
    [10,6,5,4,5,8,14,12,14,14]]

private theorem longThirteen29Targets100_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets100 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets101 : List (List Nat) := [[10,6,5,4,5,8,14,12,14,15],
    [10,6,5,4,5,8,14,12,14,16],
    [10,6,5,4,5,8,14,14,3,10],
    [10,6,5,8,10,18,4,0,0,10],
    [10,6,5,8,10,18,4,0,0,12],
    [10,6,5,8,10,18,4,0,0,16],
    [10,6,5,8,10,18,4,0,1,10],
    [10,6,5,8,10,18,4,0,1,11],
    [10,6,5,8,10,18,4,0,1,12],
    [10,6,5,8,10,18,4,0,1,15],
    [10,6,5,8,10,18,4,0,1,16],
    [10,6,5,8,10,18,4,0,1,17]]

private theorem longThirteen29Targets101_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets101 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets102 : List (List Nat) := [[10,6,5,8,10,18,4,0,2,9],
    [10,6,5,8,10,18,4,0,2,13],
    [10,6,5,8,10,18,4,0,2,14],
    [10,6,5,8,10,18,4,0,2,17],
    [10,6,5,8,10,18,4,0,3,9],
    [10,6,5,8,10,18,4,0,3,12],
    [10,6,5,8,10,18,4,0,3,13],
    [10,6,5,8,10,18,4,0,3,14],
    [10,6,5,8,10,18,4,0,3,16],
    [10,6,5,8,10,18,4,0,3,17],
    [10,6,5,8,10,18,4,0,3,18],
    [10,6,5,8,10,18,4,0,5,0]]

private theorem longThirteen29Targets102_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets102 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets103 : List (List Nat) := [[10,6,5,8,10,18,4,0,5,2],
    [10,6,5,8,10,18,4,0,5,4],
    [10,6,5,8,10,18,4,0,5,6],
    [10,6,5,8,10,18,4,0,6,0],
    [10,6,5,8,10,18,4,0,6,1],
    [10,6,5,8,10,18,4,0,6,2],
    [10,6,5,8,10,18,4,0,6,4],
    [10,6,5,8,10,18,4,0,6,5],
    [10,6,5,8,10,18,4,0,6,6],
    [10,6,5,8,10,18,4,0,6,7],
    [10,6,5,8,10,18,4,0,7,3],
    [10,6,5,8,10,18,4,0,7,7]]

private theorem longThirteen29Targets103_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets103 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets104 : List (List Nat) := [[10,6,5,8,10,18,4,0,8,2],
    [10,6,5,8,10,18,4,0,8,3],
    [10,6,5,8,10,18,4,0,8,4],
    [10,6,5,8,10,18,4,0,8,6],
    [10,6,5,8,10,18,4,0,8,7],
    [10,6,5,8,10,18,4,0,8,8],
    [10,6,5,8,10,18,4,0,8,9],
    [10,6,5,8,10,18,4,3,0,10],
    [10,6,5,8,10,18,4,3,0,11],
    [10,6,5,8,10,18,4,3,0,12],
    [10,6,5,8,10,18,4,3,0,16],
    [10,6,5,8,10,18,4,3,5,0]]

private theorem longThirteen29Targets104_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets104 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets105 : List (List Nat) := [[10,6,5,8,10,18,4,3,5,1],
    [10,6,5,8,10,18,4,3,5,2],
    [10,6,5,8,10,18,4,3,5,4],
    [10,6,5,8,10,18,4,3,5,6],
    [10,6,5,8,10,18,9,2,10,9],
    [10,6,5,8,10,18,9,2,10,11],
    [10,6,5,8,10,18,9,2,10,15],
    [10,6,5,8,10,18,9,2,10,16],
    [10,6,5,8,10,18,9,2,15,1],
    [10,6,5,8,10,18,9,2,15,4],
    [10,6,5,8,10,18,9,2,15,5],
    [10,6,5,8,10,18,9,2,15,6]]

private theorem longThirteen29Targets105_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets105 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets106 : List (List Nat) := [[10,6,5,8,10,18,9,2,15,9],
    [10,6,5,8,10,18,9,4,4,0],
    [10,6,5,8,10,18,9,9,3,10],
    [10,6,5,8,15,8,4,10,0,0],
    [10,6,5,8,15,8,4,10,0,2],
    [10,6,5,8,15,8,4,10,0,6],
    [10,6,5,8,15,8,4,10,1,0],
    [10,6,5,8,15,8,4,10,1,1],
    [10,6,5,8,15,8,4,10,1,2],
    [10,6,5,8,15,8,4,10,1,5],
    [10,6,5,8,15,8,4,10,1,6],
    [10,6,5,8,15,8,4,10,1,7]]

private theorem longThirteen29Targets106_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets106 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets107 : List (List Nat) := [[10,6,5,8,15,8,4,10,2,3],
    [10,6,5,8,15,8,4,10,2,4],
    [10,6,5,8,15,8,4,10,2,7],
    [10,6,5,8,15,8,4,10,3,2],
    [10,6,5,8,15,8,4,10,3,3],
    [10,6,5,8,15,8,4,10,3,4],
    [10,6,5,8,15,8,4,10,3,6],
    [10,6,5,8,15,8,4,10,3,7],
    [10,6,5,8,15,8,4,10,3,8],
    [10,6,5,8,15,8,4,10,3,9],
    [10,6,5,8,15,8,4,10,4,9],
    [10,6,5,8,15,8,4,10,4,10]]

private theorem longThirteen29Targets107_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets107 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets108 : List (List Nat) := [[10,6,5,8,15,8,4,10,4,12],
    [10,6,5,8,15,8,4,10,4,14],
    [10,6,5,8,15,8,4,10,4,16],
    [10,6,5,8,15,8,4,10,5,9],
    [10,6,5,8,15,8,4,10,5,10],
    [10,6,5,8,15,8,4,10,5,11],
    [10,6,5,8,15,8,4,10,5,12],
    [10,6,5,8,15,8,4,10,5,14],
    [10,6,5,8,15,8,4,10,5,15],
    [10,6,5,8,15,8,4,10,5,16],
    [10,6,5,8,15,8,4,10,5,17],
    [10,6,5,8,15,8,4,10,6,13]]

private theorem longThirteen29Targets108_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets108 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets109 : List (List Nat) := [[10,6,5,8,15,8,4,10,6,17],
    [10,6,5,8,15,8,4,10,7,12],
    [10,6,5,8,15,8,4,10,7,13],
    [10,6,5,8,15,8,4,10,7,14],
    [10,6,5,8,15,8,4,10,7,16],
    [10,6,5,8,15,8,4,10,7,17],
    [10,6,5,8,15,8,4,10,7,18],
    [10,6,5,8,15,8,4,13,0,0],
    [10,6,5,8,15,8,4,13,0,1],
    [10,6,5,8,15,8,4,13,0,2],
    [10,6,5,8,15,8,4,13,0,6],
    [10,6,5,8,15,8,4,13,4,9]]

private theorem longThirteen29Targets109_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets109 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets110 : List (List Nat) := [[10,6,5,8,15,8,4,13,4,10],
    [10,6,5,8,15,8,4,13,4,11],
    [10,6,5,8,15,8,4,13,4,12],
    [10,6,5,8,15,8,4,13,4,14],
    [10,6,5,8,15,8,4,13,4,16],
    [10,6,5,8,15,8,4,14,13,9],
    [14,16,0,4,0,18,14,2,10,9],
    [14,16,0,4,0,18,14,2,10,11],
    [14,16,0,4,0,18,14,2,10,15],
    [14,16,0,4,0,18,14,2,10,16],
    [14,16,0,4,0,18,14,2,15,1],
    [14,16,0,4,0,18,14,2,15,4]]

private theorem longThirteen29Targets110_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets110 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets111 : List (List Nat) := [[14,16,0,4,0,18,14,2,15,5],
    [14,16,0,4,0,18,14,2,15,6],
    [14,16,0,4,0,18,14,2,15,9],
    [14,16,0,4,0,18,14,4,4,0],
    [14,16,0,4,0,18,14,9,3,10],
    [14,16,0,4,5,8,9,10,0,0],
    [14,16,0,4,5,8,9,10,0,2],
    [14,16,0,4,5,8,9,10,0,6],
    [14,16,0,4,5,8,9,10,1,0],
    [14,16,0,4,5,8,9,10,1,1],
    [14,16,0,4,5,8,9,10,1,2],
    [14,16,0,4,5,8,9,10,1,5]]

private theorem longThirteen29Targets111_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets111 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets112 : List (List Nat) := [[14,16,0,4,5,8,9,10,1,6],
    [14,16,0,4,5,8,9,10,1,7],
    [14,16,0,4,5,8,9,10,2,3],
    [14,16,0,4,5,8,9,10,2,4],
    [14,16,0,4,5,8,9,10,2,7],
    [14,16,0,4,5,8,9,10,3,2],
    [14,16,0,4,5,8,9,10,3,3],
    [14,16,0,4,5,8,9,10,3,4],
    [14,16,0,4,5,8,9,10,3,6],
    [14,16,0,4,5,8,9,10,3,7],
    [14,16,0,4,5,8,9,10,3,8],
    [14,16,0,4,5,8,9,10,3,9]]

private theorem longThirteen29Targets112_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets112 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets113 : List (List Nat) := [[14,16,0,4,5,8,9,10,4,9],
    [14,16,0,4,5,8,9,10,4,10],
    [14,16,0,4,5,8,9,10,4,12],
    [14,16,0,4,5,8,9,10,4,14],
    [14,16,0,4,5,8,9,10,4,16],
    [14,16,0,4,5,8,9,10,5,9],
    [14,16,0,4,5,8,9,10,5,10],
    [14,16,0,4,5,8,9,10,5,11],
    [14,16,0,4,5,8,9,10,5,12],
    [14,16,0,4,5,8,9,10,5,14],
    [14,16,0,4,5,8,9,10,5,15],
    [14,16,0,4,5,8,9,10,5,16]]

private theorem longThirteen29Targets113_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets113 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets114 : List (List Nat) := [[14,16,0,4,5,8,9,10,5,17],
    [14,16,0,4,5,8,9,10,6,13],
    [14,16,0,4,5,8,9,10,6,17],
    [14,16,0,4,5,8,9,10,7,12],
    [14,16,0,4,5,8,9,10,7,13],
    [14,16,0,4,5,8,9,10,7,14],
    [14,16,0,4,5,8,9,10,7,16],
    [14,16,0,4,5,8,9,10,7,17],
    [14,16,0,4,5,8,9,10,7,18],
    [14,16,0,4,5,8,9,13,0,0],
    [14,16,0,4,5,8,9,13,0,1],
    [14,16,0,4,5,8,9,13,0,2]]

private theorem longThirteen29Targets114_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets114 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets115 : List (List Nat) := [[14,16,0,4,5,8,9,13,0,6],
    [14,16,0,4,5,8,9,13,4,9],
    [14,16,0,4,5,8,9,13,4,10],
    [14,16,0,4,5,8,9,13,4,11],
    [14,16,0,4,5,8,9,13,4,12],
    [14,16,0,4,5,8,9,13,4,14],
    [14,16,0,4,5,8,9,13,4,16],
    [14,16,0,4,5,8,9,14,13,9],
    [14,16,0,4,5,8,14,9,10,1],
    [14,16,0,4,5,8,14,9,10,6],
    [14,16,0,4,5,8,14,9,11,0],
    [14,16,0,4,5,8,14,9,11,1]]

private theorem longThirteen29Targets115_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets115 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets116 : List (List Nat) := [[14,16,0,4,5,8,14,9,11,2],
    [14,16,0,4,5,8,14,9,11,4],
    [14,16,0,4,5,8,14,9,11,5],
    [14,16,0,4,5,8,14,9,11,6],
    [14,16,0,4,5,8,14,9,12,2],
    [14,16,0,4,5,8,14,9,12,4],
    [14,16,0,4,5,8,14,9,12,7],
    [14,16,0,4,5,8,14,9,12,9],
    [14,16,0,4,5,8,14,9,13,1],
    [14,16,0,4,5,8,14,9,13,2],
    [14,16,0,4,5,8,14,9,13,3],
    [14,16,0,4,5,8,14,9,13,4]]

private theorem longThirteen29Targets116_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets116 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets117 : List (List Nat) := [[14,16,0,4,5,8,14,9,13,6],
    [14,16,0,4,5,8,14,9,13,7],
    [14,16,0,4,5,8,14,9,13,8],
    [14,16,0,4,5,8,14,9,13,9],
    [14,16,0,4,5,8,14,9,14,9],
    [14,16,0,4,5,8,14,9,14,11],
    [14,16,0,4,5,8,14,9,14,14],
    [14,16,0,4,5,8,14,9,14,16],
    [14,16,0,4,5,8,14,9,15,9],
    [14,16,0,4,5,8,14,9,15,10],
    [14,16,0,4,5,8,14,9,15,11],
    [14,16,0,4,5,8,14,9,15,12]]

private theorem longThirteen29Targets117_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets117 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets118 : List (List Nat) := [[14,16,0,4,5,8,14,9,15,14],
    [14,16,0,4,5,8,14,9,15,15],
    [14,16,0,4,5,8,14,9,15,16],
    [14,16,0,4,5,8,14,9,16,12],
    [14,16,0,4,5,8,14,9,16,17],
    [14,16,0,4,5,8,14,9,17,11],
    [14,16,0,4,5,8,14,9,17,12],
    [14,16,0,4,5,8,14,9,17,13],
    [14,16,0,4,5,8,14,9,17,16],
    [14,16,0,4,5,8,14,9,17,17],
    [14,16,0,4,5,8,14,9,17,18],
    [14,16,0,4,5,8,14,12,10,1]]

private theorem longThirteen29Targets118_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets118 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets119 : List (List Nat) := [[14,16,0,4,5,8,14,12,10,5],
    [14,16,0,4,5,8,14,12,10,6],
    [14,16,0,4,5,8,14,12,14,9],
    [14,16,0,4,5,8,14,12,14,11],
    [14,16,0,4,5,8,14,12,14,14],
    [14,16,0,4,5,8,14,12,14,15],
    [14,16,0,4,5,8,14,12,14,16],
    [14,16,0,4,5,8,14,14,3,10],
    [14,16,0,8,10,18,4,0,0,10],
    [14,16,0,8,10,18,4,0,0,12],
    [14,16,0,8,10,18,4,0,0,16],
    [14,16,0,8,10,18,4,0,1,10]]

private theorem longThirteen29Targets119_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets119 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets120 : List (List Nat) := [[14,16,0,8,10,18,4,0,1,11],
    [14,16,0,8,10,18,4,0,1,12],
    [14,16,0,8,10,18,4,0,1,15],
    [14,16,0,8,10,18,4,0,1,16],
    [14,16,0,8,10,18,4,0,1,17],
    [14,16,0,8,10,18,4,0,2,9],
    [14,16,0,8,10,18,4,0,2,13],
    [14,16,0,8,10,18,4,0,2,14],
    [14,16,0,8,10,18,4,0,2,17],
    [14,16,0,8,10,18,4,0,3,9],
    [14,16,0,8,10,18,4,0,3,12],
    [14,16,0,8,10,18,4,0,3,13]]

private theorem longThirteen29Targets120_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets120 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets121 : List (List Nat) := [[14,16,0,8,10,18,4,0,3,14],
    [14,16,0,8,10,18,4,0,3,16],
    [14,16,0,8,10,18,4,0,3,17],
    [14,16,0,8,10,18,4,0,3,18],
    [14,16,0,8,10,18,4,0,5,0],
    [14,16,0,8,10,18,4,0,5,2],
    [14,16,0,8,10,18,4,0,5,4],
    [14,16,0,8,10,18,4,0,5,6],
    [14,16,0,8,10,18,4,0,6,0],
    [14,16,0,8,10,18,4,0,6,1],
    [14,16,0,8,10,18,4,0,6,2],
    [14,16,0,8,10,18,4,0,6,4]]

private theorem longThirteen29Targets121_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets121 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets122 : List (List Nat) := [[14,16,0,8,10,18,4,0,6,5],
    [14,16,0,8,10,18,4,0,6,6],
    [14,16,0,8,10,18,4,0,6,7],
    [14,16,0,8,10,18,4,0,7,3],
    [14,16,0,8,10,18,4,0,7,7],
    [14,16,0,8,10,18,4,0,8,2],
    [14,16,0,8,10,18,4,0,8,3],
    [14,16,0,8,10,18,4,0,8,4],
    [14,16,0,8,10,18,4,0,8,6],
    [14,16,0,8,10,18,4,0,8,7],
    [14,16,0,8,10,18,4,0,8,8],
    [14,16,0,8,10,18,4,0,8,9]]

private theorem longThirteen29Targets122_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets122 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets123 : List (List Nat) := [[14,16,0,8,10,18,4,3,0,10],
    [14,16,0,8,10,18,4,3,0,11],
    [14,16,0,8,10,18,4,3,0,12],
    [14,16,0,8,10,18,4,3,0,16],
    [14,16,0,8,10,18,4,3,5,0],
    [14,16,0,8,10,18,4,3,5,1],
    [14,16,0,8,10,18,4,3,5,2],
    [14,16,0,8,10,18,4,3,5,4],
    [14,16,0,8,10,18,4,3,5,6],
    [14,16,0,8,10,18,9,2,10,9],
    [14,16,0,8,10,18,9,2,10,11],
    [14,16,0,8,10,18,9,2,10,15]]

private theorem longThirteen29Targets123_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets123 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets124 : List (List Nat) := [[14,16,0,8,10,18,9,2,10,16],
    [14,16,0,8,10,18,9,2,15,1],
    [14,16,0,8,10,18,9,2,15,4],
    [14,16,0,8,10,18,9,2,15,5],
    [14,16,0,8,10,18,9,2,15,6],
    [14,16,0,8,10,18,9,2,15,9],
    [14,16,0,8,10,18,9,4,4,0],
    [14,16,0,8,10,18,9,9,3,10],
    [14,16,0,8,15,8,4,10,0,0],
    [14,16,0,8,15,8,4,10,0,2],
    [14,16,0,8,15,8,4,10,0,6],
    [14,16,0,8,15,8,4,10,1,0]]

private theorem longThirteen29Targets124_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets124 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets125 : List (List Nat) := [[14,16,0,8,15,8,4,10,1,1],
    [14,16,0,8,15,8,4,10,1,2],
    [14,16,0,8,15,8,4,10,1,5],
    [14,16,0,8,15,8,4,10,1,6],
    [14,16,0,8,15,8,4,10,1,7],
    [14,16,0,8,15,8,4,10,2,3],
    [14,16,0,8,15,8,4,10,2,4],
    [14,16,0,8,15,8,4,10,2,7],
    [14,16,0,8,15,8,4,10,3,2],
    [14,16,0,8,15,8,4,10,3,3],
    [14,16,0,8,15,8,4,10,3,4],
    [14,16,0,8,15,8,4,10,3,6]]

private theorem longThirteen29Targets125_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets125 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets126 : List (List Nat) := [[14,16,0,8,15,8,4,10,3,7],
    [14,16,0,8,15,8,4,10,3,8],
    [14,16,0,8,15,8,4,10,3,9],
    [14,16,0,8,15,8,4,10,4,9],
    [14,16,0,8,15,8,4,10,4,10],
    [14,16,0,8,15,8,4,10,4,12],
    [14,16,0,8,15,8,4,10,4,14],
    [14,16,0,8,15,8,4,10,4,16],
    [14,16,0,8,15,8,4,10,5,9],
    [14,16,0,8,15,8,4,10,5,10],
    [14,16,0,8,15,8,4,10,5,11],
    [14,16,0,8,15,8,4,10,5,12]]

private theorem longThirteen29Targets126_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets126 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets127 : List (List Nat) := [[14,16,0,8,15,8,4,10,5,14],
    [14,16,0,8,15,8,4,10,5,15],
    [14,16,0,8,15,8,4,10,5,16],
    [14,16,0,8,15,8,4,10,5,17],
    [14,16,0,8,15,8,4,10,6,13],
    [14,16,0,8,15,8,4,10,6,17],
    [14,16,0,8,15,8,4,10,7,12],
    [14,16,0,8,15,8,4,10,7,13],
    [14,16,0,8,15,8,4,10,7,14],
    [14,16,0,8,15,8,4,10,7,16],
    [14,16,0,8,15,8,4,10,7,17],
    [14,16,0,8,15,8,4,10,7,18]]

private theorem longThirteen29Targets127_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets127 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets128 : List (List Nat) := [[14,16,0,8,15,8,4,13,0,0],
    [14,16,0,8,15,8,4,13,0,1],
    [14,16,0,8,15,8,4,13,0,2],
    [14,16,0,8,15,8,4,13,0,6],
    [14,16,0,8,15,8,4,13,4,9],
    [14,16,0,8,15,8,4,13,4,10],
    [14,16,0,8,15,8,4,13,4,11],
    [14,16,0,8,15,8,4,13,4,12],
    [14,16,0,8,15,8,4,13,4,14],
    [14,16,0,8,15,8,4,13,4,16],
    [14,16,0,8,15,8,4,14,13,9],
    [14,16,4,14,0,8,9,10,0,0]]

private theorem longThirteen29Targets128_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets128 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets129 : List (List Nat) := [[14,16,4,14,0,8,9,10,0,2],
    [14,16,4,14,0,8,9,10,0,6],
    [14,16,4,14,0,8,9,10,1,0],
    [14,16,4,14,0,8,9,10,1,1],
    [14,16,4,14,0,8,9,10,1,2],
    [14,16,4,14,0,8,9,10,1,5],
    [14,16,4,14,0,8,9,10,1,6],
    [14,16,4,14,0,8,9,10,1,7],
    [14,16,4,14,0,8,9,10,2,3],
    [14,16,4,14,0,8,9,10,2,4],
    [14,16,4,14,0,8,9,10,2,7],
    [14,16,4,14,0,8,9,10,3,2]]

private theorem longThirteen29Targets129_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets129 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets130 : List (List Nat) := [[14,16,4,14,0,8,9,10,3,3],
    [14,16,4,14,0,8,9,10,3,4],
    [14,16,4,14,0,8,9,10,3,6],
    [14,16,4,14,0,8,9,10,3,7],
    [14,16,4,14,0,8,9,10,3,8],
    [14,16,4,14,0,8,9,10,3,9],
    [14,16,4,14,0,8,9,10,4,9],
    [14,16,4,14,0,8,9,10,4,10],
    [14,16,4,14,0,8,9,10,4,12],
    [14,16,4,14,0,8,9,10,4,14],
    [14,16,4,14,0,8,9,10,4,16],
    [14,16,4,14,0,8,9,10,5,9]]

private theorem longThirteen29Targets130_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets130 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets131 : List (List Nat) := [[14,16,4,14,0,8,9,10,5,10],
    [14,16,4,14,0,8,9,10,5,11],
    [14,16,4,14,0,8,9,10,5,12],
    [14,16,4,14,0,8,9,10,5,14],
    [14,16,4,14,0,8,9,10,5,15],
    [14,16,4,14,0,8,9,10,5,16],
    [14,16,4,14,0,8,9,10,5,17],
    [14,16,4,14,0,8,9,10,6,13],
    [14,16,4,14,0,8,9,10,6,17],
    [14,16,4,14,0,8,9,10,7,12],
    [14,16,4,14,0,8,9,10,7,13],
    [14,16,4,14,0,8,9,10,7,14]]

private theorem longThirteen29Targets131_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets131 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets132 : List (List Nat) := [[14,16,4,14,0,8,9,10,7,16],
    [14,16,4,14,0,8,9,10,7,17],
    [14,16,4,14,0,8,9,10,7,18],
    [14,16,4,14,0,8,9,13,0,0],
    [14,16,4,14,0,8,9,13,0,1],
    [14,16,4,14,0,8,9,13,0,2],
    [14,16,4,14,0,8,9,13,0,6],
    [14,16,4,14,0,8,9,13,4,9],
    [14,16,4,14,0,8,9,13,4,10],
    [14,16,4,14,0,8,9,13,4,11],
    [14,16,4,14,0,8,9,13,4,12],
    [14,16,4,14,0,8,9,13,4,14]]

private theorem longThirteen29Targets132_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets132 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets133 : List (List Nat) := [[14,16,4,14,0,8,9,13,4,16],
    [14,16,4,14,0,8,9,14,13,9],
    [14,16,4,14,0,8,14,9,10,1],
    [14,16,4,14,0,8,14,9,10,6],
    [14,16,4,14,0,8,14,9,11,0],
    [14,16,4,14,0,8,14,9,11,1],
    [14,16,4,14,0,8,14,9,11,2],
    [14,16,4,14,0,8,14,9,11,4],
    [14,16,4,14,0,8,14,9,11,5],
    [14,16,4,14,0,8,14,9,11,6],
    [14,16,4,14,0,8,14,9,12,2],
    [14,16,4,14,0,8,14,9,12,4]]

private theorem longThirteen29Targets133_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets133 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets134 : List (List Nat) := [[14,16,4,14,0,8,14,9,12,7],
    [14,16,4,14,0,8,14,9,12,9],
    [14,16,4,14,0,8,14,9,13,1],
    [14,16,4,14,0,8,14,9,13,2],
    [14,16,4,14,0,8,14,9,13,3],
    [14,16,4,14,0,8,14,9,13,4],
    [14,16,4,14,0,8,14,9,13,6],
    [14,16,4,14,0,8,14,9,13,7],
    [14,16,4,14,0,8,14,9,13,8],
    [14,16,4,14,0,8,14,9,13,9],
    [14,16,4,14,0,8,14,9,14,9],
    [14,16,4,14,0,8,14,9,14,11]]

private theorem longThirteen29Targets134_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets134 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets135 : List (List Nat) := [[14,16,4,14,0,8,14,9,14,14],
    [14,16,4,14,0,8,14,9,14,16],
    [14,16,4,14,0,8,14,9,15,9],
    [14,16,4,14,0,8,14,9,15,10],
    [14,16,4,14,0,8,14,9,15,11],
    [14,16,4,14,0,8,14,9,15,12],
    [14,16,4,14,0,8,14,9,15,14],
    [14,16,4,14,0,8,14,9,15,15],
    [14,16,4,14,0,8,14,9,15,16],
    [14,16,4,14,0,8,14,9,16,12],
    [14,16,4,14,0,8,14,9,16,17],
    [14,16,4,14,0,8,14,9,17,11]]

private theorem longThirteen29Targets135_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets135 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets136 : List (List Nat) := [[14,16,4,14,0,8,14,9,17,12],
    [14,16,4,14,0,8,14,9,17,13],
    [14,16,4,14,0,8,14,9,17,16],
    [14,16,4,14,0,8,14,9,17,17],
    [14,16,4,14,0,8,14,9,17,18],
    [14,16,4,14,0,8,14,12,10,1],
    [14,16,4,14,0,8,14,12,10,5],
    [14,16,4,14,0,8,14,12,10,6],
    [14,16,4,14,0,8,14,12,14,9],
    [14,16,4,14,0,8,14,12,14,11],
    [14,16,4,14,0,8,14,12,14,14],
    [14,16,4,14,0,8,14,12,14,15]]

private theorem longThirteen29Targets136_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets136 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets137 : List (List Nat) := [[14,16,4,14,0,8,14,12,14,16],
    [14,16,4,14,0,8,14,14,3,10],
    [14,16,4,14,4,18,14,2,10,9],
    [14,16,4,14,4,18,14,2,10,11],
    [14,16,4,14,4,18,14,2,10,15],
    [14,16,4,14,4,18,14,2,10,16],
    [14,16,4,14,4,18,14,2,15,1],
    [14,16,4,14,4,18,14,2,15,4],
    [14,16,4,14,4,18,14,2,15,5],
    [14,16,4,14,4,18,14,2,15,6],
    [14,16,4,14,4,18,14,2,15,9],
    [14,16,4,14,4,18,14,4,4,0]]

private theorem longThirteen29Targets137_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets137 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets138 : List (List Nat) := [[14,16,4,14,4,18,14,9,3,10],
    [14,16,4,18,10,8,4,10,0,0],
    [14,16,4,18,10,8,4,10,0,2],
    [14,16,4,18,10,8,4,10,0,6],
    [14,16,4,18,10,8,4,10,1,0],
    [14,16,4,18,10,8,4,10,1,1],
    [14,16,4,18,10,8,4,10,1,2],
    [14,16,4,18,10,8,4,10,1,5],
    [14,16,4,18,10,8,4,10,1,6],
    [14,16,4,18,10,8,4,10,1,7],
    [14,16,4,18,10,8,4,10,2,3],
    [14,16,4,18,10,8,4,10,2,4]]

private theorem longThirteen29Targets138_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets138 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets139 : List (List Nat) := [[14,16,4,18,10,8,4,10,2,7],
    [14,16,4,18,10,8,4,10,3,2],
    [14,16,4,18,10,8,4,10,3,3],
    [14,16,4,18,10,8,4,10,3,4],
    [14,16,4,18,10,8,4,10,3,6],
    [14,16,4,18,10,8,4,10,3,7],
    [14,16,4,18,10,8,4,10,3,8],
    [14,16,4,18,10,8,4,10,3,9],
    [14,16,4,18,10,8,4,10,4,9],
    [14,16,4,18,10,8,4,10,4,10],
    [14,16,4,18,10,8,4,10,4,12],
    [14,16,4,18,10,8,4,10,4,14]]

private theorem longThirteen29Targets139_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets139 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets140 : List (List Nat) := [[14,16,4,18,10,8,4,10,4,16],
    [14,16,4,18,10,8,4,10,5,9],
    [14,16,4,18,10,8,4,10,5,10],
    [14,16,4,18,10,8,4,10,5,11],
    [14,16,4,18,10,8,4,10,5,12],
    [14,16,4,18,10,8,4,10,5,14],
    [14,16,4,18,10,8,4,10,5,15],
    [14,16,4,18,10,8,4,10,5,16],
    [14,16,4,18,10,8,4,10,5,17],
    [14,16,4,18,10,8,4,10,6,13],
    [14,16,4,18,10,8,4,10,6,17],
    [14,16,4,18,10,8,4,10,7,12]]

private theorem longThirteen29Targets140_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets140 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets141 : List (List Nat) := [[14,16,4,18,10,8,4,10,7,13],
    [14,16,4,18,10,8,4,10,7,14],
    [14,16,4,18,10,8,4,10,7,16],
    [14,16,4,18,10,8,4,10,7,17],
    [14,16,4,18,10,8,4,10,7,18],
    [14,16,4,18,10,8,4,13,0,0],
    [14,16,4,18,10,8,4,13,0,1],
    [14,16,4,18,10,8,4,13,0,2],
    [14,16,4,18,10,8,4,13,0,6],
    [14,16,4,18,10,8,4,13,4,9],
    [14,16,4,18,10,8,4,13,4,10],
    [14,16,4,18,10,8,4,13,4,11]]

private theorem longThirteen29Targets141_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets141 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets142 : List (List Nat) := [[14,16,4,18,10,8,4,13,4,12],
    [14,16,4,18,10,8,4,13,4,14],
    [14,16,4,18,10,8,4,13,4,16],
    [14,16,4,18,10,8,4,14,13,9],
    [14,16,4,18,14,18,4,0,0,10],
    [14,16,4,18,14,18,4,0,0,12],
    [14,16,4,18,14,18,4,0,0,16],
    [14,16,4,18,14,18,4,0,1,10],
    [14,16,4,18,14,18,4,0,1,11],
    [14,16,4,18,14,18,4,0,1,12],
    [14,16,4,18,14,18,4,0,1,15],
    [14,16,4,18,14,18,4,0,1,16]]

private theorem longThirteen29Targets142_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets142 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets143 : List (List Nat) := [[14,16,4,18,14,18,4,0,1,17],
    [14,16,4,18,14,18,4,0,2,9],
    [14,16,4,18,14,18,4,0,2,13],
    [14,16,4,18,14,18,4,0,2,14],
    [14,16,4,18,14,18,4,0,2,17],
    [14,16,4,18,14,18,4,0,3,9],
    [14,16,4,18,14,18,4,0,3,12],
    [14,16,4,18,14,18,4,0,3,13],
    [14,16,4,18,14,18,4,0,3,14],
    [14,16,4,18,14,18,4,0,3,16],
    [14,16,4,18,14,18,4,0,3,17],
    [14,16,4,18,14,18,4,0,3,18]]

private theorem longThirteen29Targets143_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets143 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets144 : List (List Nat) := [[14,16,4,18,14,18,4,0,5,0],
    [14,16,4,18,14,18,4,0,5,2],
    [14,16,4,18,14,18,4,0,5,4],
    [14,16,4,18,14,18,4,0,5,6],
    [14,16,4,18,14,18,4,0,6,0],
    [14,16,4,18,14,18,4,0,6,1],
    [14,16,4,18,14,18,4,0,6,2],
    [14,16,4,18,14,18,4,0,6,4],
    [14,16,4,18,14,18,4,0,6,5],
    [14,16,4,18,14,18,4,0,6,6],
    [14,16,4,18,14,18,4,0,6,7],
    [14,16,4,18,14,18,4,0,7,3]]

private theorem longThirteen29Targets144_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets144 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets145 : List (List Nat) := [[14,16,4,18,14,18,4,0,7,7],
    [14,16,4,18,14,18,4,0,8,2],
    [14,16,4,18,14,18,4,0,8,3],
    [14,16,4,18,14,18,4,0,8,4],
    [14,16,4,18,14,18,4,0,8,6],
    [14,16,4,18,14,18,4,0,8,7],
    [14,16,4,18,14,18,4,0,8,8],
    [14,16,4,18,14,18,4,0,8,9],
    [14,16,4,18,14,18,4,3,0,10],
    [14,16,4,18,14,18,4,3,0,11],
    [14,16,4,18,14,18,4,3,0,12],
    [14,16,4,18,14,18,4,3,0,16]]

private theorem longThirteen29Targets145_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets145 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets146 : List (List Nat) := [[14,16,4,18,14,18,4,3,5,0],
    [14,16,4,18,14,18,4,3,5,1],
    [14,16,4,18,14,18,4,3,5,2],
    [14,16,4,18,14,18,4,3,5,4],
    [14,16,4,18,14,18,4,3,5,6],
    [14,16,4,18,14,18,9,2,10,9],
    [14,16,4,18,14,18,9,2,10,11],
    [14,16,4,18,14,18,9,2,10,15],
    [14,16,4,18,14,18,9,2,10,16],
    [14,16,4,18,14,18,9,2,15,1],
    [14,16,4,18,14,18,9,2,15,4],
    [14,16,4,18,14,18,9,2,15,5]]

private theorem longThirteen29Targets146_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets146 longThirteenPhase27Trie=true := by decide

private def longThirteen29Targets147 : List (List Nat) := [[14,16,4,18,14,18,9,2,15,6],
    [14,16,4,18,14,18,9,2,15,9],
    [14,16,4,18,14,18,9,4,4,0],
    [14,16,4,18,14,18,9,9,3,10]]

private theorem longThirteen29Targets147_check :
    inverseCheck tenThirteenPhase28Config longThirteen29Targets147 longThirteenPhase27Trie=true := by decide

private def longThirteen29TargetsAll : List (List Nat) := (((((((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))))++(((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)))))++((((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))))++(((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36))))))++(((((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))))++(((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)))))++((((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))))++(((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73)))))))++((((((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))))++(((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)))))++((((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))))++(((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110))))))++(((((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))))++(((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)))))++((((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))))++(((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147))))))))

private theorem longThirteen29TargetsAll_eq :
    (trieWords 10 longThirteenPhase29Trie)=longThirteen29TargetsAll := by decide

theorem long_thirteen_phase28_certificate :
    inverseCheck tenThirteenPhase28Config (trieWords 10 longThirteenPhase29Trie) longThirteenPhase27Trie=true := by
  rw [longThirteen29TargetsAll_eq]
  change inverseCheck tenThirteenPhase28Config (((((((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))))++(((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)))))++((((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))))++(((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36))))))++(((((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))))++(((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)))))++((((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))))++(((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73)))))))++((((((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))))++(((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)))))++((((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))))++(((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110))))))++(((((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))))++(((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)))))++((((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))))++(((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147)))))))) longThirteenPhase27Trie=true
  exact (inverse_check_append tenThirteenPhase28Config ((((((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))))++(((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)))))++((((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))))++(((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36))))))++(((((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))))++(((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)))))++((((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))))++(((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73))))))) ((((((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))))++(((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)))))++((((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))))++(((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110))))))++(((((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))))++(((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)))))++((((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))))++(((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147))))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (((((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))))++(((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)))))++((((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))))++(((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36)))))) (((((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))))++(((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)))))++((((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))))++(((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73)))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))))++(((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17))))) ((((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))))++(((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3))++((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8)))) (((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12))++((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets0++longThirteen29Targets1)++(longThirteen29Targets2++longThirteen29Targets3)) ((longThirteen29Targets4++longThirteen29Targets5)++(longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets0++longThirteen29Targets1) (longThirteen29Targets2++longThirteen29Targets3) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets0 longThirteen29Targets1 longThirteenPhase27Trie
      longThirteen29Targets0_check longThirteen29Targets1_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets2 longThirteen29Targets3 longThirteenPhase27Trie
      longThirteen29Targets2_check longThirteen29Targets3_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets4++longThirteen29Targets5) (longThirteen29Targets6++(longThirteen29Targets7++longThirteen29Targets8)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets4 longThirteen29Targets5 longThirteenPhase27Trie
      longThirteen29Targets4_check longThirteen29Targets5_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets6 (longThirteen29Targets7++longThirteen29Targets8) longThirteenPhase27Trie
      longThirteen29Targets6_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets7 longThirteen29Targets8 longThirteenPhase27Trie
      longThirteen29Targets7_check longThirteen29Targets8_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets9++longThirteen29Targets10)++(longThirteen29Targets11++longThirteen29Targets12)) ((longThirteen29Targets13++longThirteen29Targets14)++(longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets9++longThirteen29Targets10) (longThirteen29Targets11++longThirteen29Targets12) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets9 longThirteen29Targets10 longThirteenPhase27Trie
      longThirteen29Targets9_check longThirteen29Targets10_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets11 longThirteen29Targets12 longThirteenPhase27Trie
      longThirteen29Targets11_check longThirteen29Targets12_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets13++longThirteen29Targets14) (longThirteen29Targets15++(longThirteen29Targets16++longThirteen29Targets17)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets13 longThirteen29Targets14 longThirteenPhase27Trie
      longThirteen29Targets13_check longThirteen29Targets14_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets15 (longThirteen29Targets16++longThirteen29Targets17) longThirteenPhase27Trie
      longThirteen29Targets15_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets16 longThirteen29Targets17 longThirteenPhase27Trie
      longThirteen29Targets16_check longThirteen29Targets17_check))))) (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21))++((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26)))) (((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)))++((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets18++longThirteen29Targets19)++(longThirteen29Targets20++longThirteen29Targets21)) ((longThirteen29Targets22++longThirteen29Targets23)++(longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets18++longThirteen29Targets19) (longThirteen29Targets20++longThirteen29Targets21) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets18 longThirteen29Targets19 longThirteenPhase27Trie
      longThirteen29Targets18_check longThirteen29Targets19_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets20 longThirteen29Targets21 longThirteenPhase27Trie
      longThirteen29Targets20_check longThirteen29Targets21_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets22++longThirteen29Targets23) (longThirteen29Targets24++(longThirteen29Targets25++longThirteen29Targets26)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets22 longThirteen29Targets23 longThirteenPhase27Trie
      longThirteen29Targets22_check longThirteen29Targets23_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets24 (longThirteen29Targets25++longThirteen29Targets26) longThirteenPhase27Trie
      longThirteen29Targets24_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets25 longThirteen29Targets26 longThirteenPhase27Trie
      longThirteen29Targets25_check longThirteen29Targets26_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets27++longThirteen29Targets28)++(longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31))) ((longThirteen29Targets32++longThirteen29Targets33)++(longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets27++longThirteen29Targets28) (longThirteen29Targets29++(longThirteen29Targets30++longThirteen29Targets31)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets27 longThirteen29Targets28 longThirteenPhase27Trie
      longThirteen29Targets27_check longThirteen29Targets28_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets29 (longThirteen29Targets30++longThirteen29Targets31) longThirteenPhase27Trie
      longThirteen29Targets29_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets30 longThirteen29Targets31 longThirteenPhase27Trie
      longThirteen29Targets30_check longThirteen29Targets31_check))) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets32++longThirteen29Targets33) (longThirteen29Targets34++(longThirteen29Targets35++longThirteen29Targets36)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets32 longThirteen29Targets33 longThirteenPhase27Trie
      longThirteen29Targets32_check longThirteen29Targets33_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets34 (longThirteen29Targets35++longThirteen29Targets36) longThirteenPhase27Trie
      longThirteen29Targets34_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets35 longThirteen29Targets36 longThirteenPhase27Trie
      longThirteen29Targets35_check longThirteen29Targets36_check)))))) (inverse_check_append tenThirteenPhase28Config ((((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))))++(((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54))))) ((((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))))++(((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40))++((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45)))) (((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49))++((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets37++longThirteen29Targets38)++(longThirteen29Targets39++longThirteen29Targets40)) ((longThirteen29Targets41++longThirteen29Targets42)++(longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets37++longThirteen29Targets38) (longThirteen29Targets39++longThirteen29Targets40) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets37 longThirteen29Targets38 longThirteenPhase27Trie
      longThirteen29Targets37_check longThirteen29Targets38_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets39 longThirteen29Targets40 longThirteenPhase27Trie
      longThirteen29Targets39_check longThirteen29Targets40_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets41++longThirteen29Targets42) (longThirteen29Targets43++(longThirteen29Targets44++longThirteen29Targets45)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets41 longThirteen29Targets42 longThirteenPhase27Trie
      longThirteen29Targets41_check longThirteen29Targets42_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets43 (longThirteen29Targets44++longThirteen29Targets45) longThirteenPhase27Trie
      longThirteen29Targets43_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets44 longThirteen29Targets45 longThirteenPhase27Trie
      longThirteen29Targets44_check longThirteen29Targets45_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets46++longThirteen29Targets47)++(longThirteen29Targets48++longThirteen29Targets49)) ((longThirteen29Targets50++longThirteen29Targets51)++(longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets46++longThirteen29Targets47) (longThirteen29Targets48++longThirteen29Targets49) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets46 longThirteen29Targets47 longThirteenPhase27Trie
      longThirteen29Targets46_check longThirteen29Targets47_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets48 longThirteen29Targets49 longThirteenPhase27Trie
      longThirteen29Targets48_check longThirteen29Targets49_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets50++longThirteen29Targets51) (longThirteen29Targets52++(longThirteen29Targets53++longThirteen29Targets54)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets50 longThirteen29Targets51 longThirteenPhase27Trie
      longThirteen29Targets50_check longThirteen29Targets51_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets52 (longThirteen29Targets53++longThirteen29Targets54) longThirteenPhase27Trie
      longThirteen29Targets52_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets53 longThirteen29Targets54 longThirteenPhase27Trie
      longThirteen29Targets53_check longThirteen29Targets54_check))))) (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58))++((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63)))) (((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)))++((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets55++longThirteen29Targets56)++(longThirteen29Targets57++longThirteen29Targets58)) ((longThirteen29Targets59++longThirteen29Targets60)++(longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets55++longThirteen29Targets56) (longThirteen29Targets57++longThirteen29Targets58) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets55 longThirteen29Targets56 longThirteenPhase27Trie
      longThirteen29Targets55_check longThirteen29Targets56_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets57 longThirteen29Targets58 longThirteenPhase27Trie
      longThirteen29Targets57_check longThirteen29Targets58_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets59++longThirteen29Targets60) (longThirteen29Targets61++(longThirteen29Targets62++longThirteen29Targets63)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets59 longThirteen29Targets60 longThirteenPhase27Trie
      longThirteen29Targets59_check longThirteen29Targets60_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets61 (longThirteen29Targets62++longThirteen29Targets63) longThirteenPhase27Trie
      longThirteen29Targets61_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets62 longThirteen29Targets63 longThirteenPhase27Trie
      longThirteen29Targets62_check longThirteen29Targets63_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets64++longThirteen29Targets65)++(longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68))) ((longThirteen29Targets69++longThirteen29Targets70)++(longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets64++longThirteen29Targets65) (longThirteen29Targets66++(longThirteen29Targets67++longThirteen29Targets68)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets64 longThirteen29Targets65 longThirteenPhase27Trie
      longThirteen29Targets64_check longThirteen29Targets65_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets66 (longThirteen29Targets67++longThirteen29Targets68) longThirteenPhase27Trie
      longThirteen29Targets66_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets67 longThirteen29Targets68 longThirteenPhase27Trie
      longThirteen29Targets67_check longThirteen29Targets68_check))) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets69++longThirteen29Targets70) (longThirteen29Targets71++(longThirteen29Targets72++longThirteen29Targets73)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets69 longThirteen29Targets70 longThirteenPhase27Trie
      longThirteen29Targets69_check longThirteen29Targets70_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets71 (longThirteen29Targets72++longThirteen29Targets73) longThirteenPhase27Trie
      longThirteen29Targets71_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets72 longThirteen29Targets73 longThirteenPhase27Trie
      longThirteen29Targets72_check longThirteen29Targets73_check))))))) (inverse_check_append tenThirteenPhase28Config (((((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))))++(((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)))))++((((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))))++(((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110)))))) (((((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))))++(((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)))))++((((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))))++(((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147)))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))))++(((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91))))) ((((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))))++(((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77))++((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82)))) (((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86))++((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets74++longThirteen29Targets75)++(longThirteen29Targets76++longThirteen29Targets77)) ((longThirteen29Targets78++longThirteen29Targets79)++(longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets74++longThirteen29Targets75) (longThirteen29Targets76++longThirteen29Targets77) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets74 longThirteen29Targets75 longThirteenPhase27Trie
      longThirteen29Targets74_check longThirteen29Targets75_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets76 longThirteen29Targets77 longThirteenPhase27Trie
      longThirteen29Targets76_check longThirteen29Targets77_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets78++longThirteen29Targets79) (longThirteen29Targets80++(longThirteen29Targets81++longThirteen29Targets82)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets78 longThirteen29Targets79 longThirteenPhase27Trie
      longThirteen29Targets78_check longThirteen29Targets79_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets80 (longThirteen29Targets81++longThirteen29Targets82) longThirteenPhase27Trie
      longThirteen29Targets80_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets81 longThirteen29Targets82 longThirteenPhase27Trie
      longThirteen29Targets81_check longThirteen29Targets82_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets83++longThirteen29Targets84)++(longThirteen29Targets85++longThirteen29Targets86)) ((longThirteen29Targets87++longThirteen29Targets88)++(longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets83++longThirteen29Targets84) (longThirteen29Targets85++longThirteen29Targets86) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets83 longThirteen29Targets84 longThirteenPhase27Trie
      longThirteen29Targets83_check longThirteen29Targets84_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets85 longThirteen29Targets86 longThirteenPhase27Trie
      longThirteen29Targets85_check longThirteen29Targets86_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets87++longThirteen29Targets88) (longThirteen29Targets89++(longThirteen29Targets90++longThirteen29Targets91)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets87 longThirteen29Targets88 longThirteenPhase27Trie
      longThirteen29Targets87_check longThirteen29Targets88_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets89 (longThirteen29Targets90++longThirteen29Targets91) longThirteenPhase27Trie
      longThirteen29Targets89_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets90 longThirteen29Targets91 longThirteenPhase27Trie
      longThirteen29Targets90_check longThirteen29Targets91_check))))) (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95))++((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100)))) (((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)))++((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets92++longThirteen29Targets93)++(longThirteen29Targets94++longThirteen29Targets95)) ((longThirteen29Targets96++longThirteen29Targets97)++(longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets92++longThirteen29Targets93) (longThirteen29Targets94++longThirteen29Targets95) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets92 longThirteen29Targets93 longThirteenPhase27Trie
      longThirteen29Targets92_check longThirteen29Targets93_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets94 longThirteen29Targets95 longThirteenPhase27Trie
      longThirteen29Targets94_check longThirteen29Targets95_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets96++longThirteen29Targets97) (longThirteen29Targets98++(longThirteen29Targets99++longThirteen29Targets100)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets96 longThirteen29Targets97 longThirteenPhase27Trie
      longThirteen29Targets96_check longThirteen29Targets97_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets98 (longThirteen29Targets99++longThirteen29Targets100) longThirteenPhase27Trie
      longThirteen29Targets98_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets99 longThirteen29Targets100 longThirteenPhase27Trie
      longThirteen29Targets99_check longThirteen29Targets100_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets101++longThirteen29Targets102)++(longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105))) ((longThirteen29Targets106++longThirteen29Targets107)++(longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets101++longThirteen29Targets102) (longThirteen29Targets103++(longThirteen29Targets104++longThirteen29Targets105)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets101 longThirteen29Targets102 longThirteenPhase27Trie
      longThirteen29Targets101_check longThirteen29Targets102_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets103 (longThirteen29Targets104++longThirteen29Targets105) longThirteenPhase27Trie
      longThirteen29Targets103_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets104 longThirteen29Targets105 longThirteenPhase27Trie
      longThirteen29Targets104_check longThirteen29Targets105_check))) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets106++longThirteen29Targets107) (longThirteen29Targets108++(longThirteen29Targets109++longThirteen29Targets110)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets106 longThirteen29Targets107 longThirteenPhase27Trie
      longThirteen29Targets106_check longThirteen29Targets107_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets108 (longThirteen29Targets109++longThirteen29Targets110) longThirteenPhase27Trie
      longThirteen29Targets108_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets109 longThirteen29Targets110 longThirteenPhase27Trie
      longThirteen29Targets109_check longThirteen29Targets110_check)))))) (inverse_check_append tenThirteenPhase28Config ((((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))))++(((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128))))) ((((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))))++(((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147))))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114))++((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119)))) (((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123))++((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets111++longThirteen29Targets112)++(longThirteen29Targets113++longThirteen29Targets114)) ((longThirteen29Targets115++longThirteen29Targets116)++(longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets111++longThirteen29Targets112) (longThirteen29Targets113++longThirteen29Targets114) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets111 longThirteen29Targets112 longThirteenPhase27Trie
      longThirteen29Targets111_check longThirteen29Targets112_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets113 longThirteen29Targets114 longThirteenPhase27Trie
      longThirteen29Targets113_check longThirteen29Targets114_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets115++longThirteen29Targets116) (longThirteen29Targets117++(longThirteen29Targets118++longThirteen29Targets119)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets115 longThirteen29Targets116 longThirteenPhase27Trie
      longThirteen29Targets115_check longThirteen29Targets116_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets117 (longThirteen29Targets118++longThirteen29Targets119) longThirteenPhase27Trie
      longThirteen29Targets117_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets118 longThirteen29Targets119 longThirteenPhase27Trie
      longThirteen29Targets118_check longThirteen29Targets119_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets120++longThirteen29Targets121)++(longThirteen29Targets122++longThirteen29Targets123)) ((longThirteen29Targets124++longThirteen29Targets125)++(longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets120++longThirteen29Targets121) (longThirteen29Targets122++longThirteen29Targets123) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets120 longThirteen29Targets121 longThirteenPhase27Trie
      longThirteen29Targets120_check longThirteen29Targets121_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets122 longThirteen29Targets123 longThirteenPhase27Trie
      longThirteen29Targets122_check longThirteen29Targets123_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets124++longThirteen29Targets125) (longThirteen29Targets126++(longThirteen29Targets127++longThirteen29Targets128)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets124 longThirteen29Targets125 longThirteenPhase27Trie
      longThirteen29Targets124_check longThirteen29Targets125_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets126 (longThirteen29Targets127++longThirteen29Targets128) longThirteenPhase27Trie
      longThirteen29Targets126_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets127 longThirteen29Targets128 longThirteenPhase27Trie
      longThirteen29Targets127_check longThirteen29Targets128_check))))) (inverse_check_append tenThirteenPhase28Config (((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132))++((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137)))) (((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)))++((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147)))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets129++longThirteen29Targets130)++(longThirteen29Targets131++longThirteen29Targets132)) ((longThirteen29Targets133++longThirteen29Targets134)++(longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets129++longThirteen29Targets130) (longThirteen29Targets131++longThirteen29Targets132) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets129 longThirteen29Targets130 longThirteenPhase27Trie
      longThirteen29Targets129_check longThirteen29Targets130_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets131 longThirteen29Targets132 longThirteenPhase27Trie
      longThirteen29Targets131_check longThirteen29Targets132_check)) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets133++longThirteen29Targets134) (longThirteen29Targets135++(longThirteen29Targets136++longThirteen29Targets137)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets133 longThirteen29Targets134 longThirteenPhase27Trie
      longThirteen29Targets133_check longThirteen29Targets134_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets135 (longThirteen29Targets136++longThirteen29Targets137) longThirteenPhase27Trie
      longThirteen29Targets135_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets136 longThirteen29Targets137 longThirteenPhase27Trie
      longThirteen29Targets136_check longThirteen29Targets137_check)))) (inverse_check_append tenThirteenPhase28Config ((longThirteen29Targets138++longThirteen29Targets139)++(longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142))) ((longThirteen29Targets143++longThirteen29Targets144)++(longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147))) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets138++longThirteen29Targets139) (longThirteen29Targets140++(longThirteen29Targets141++longThirteen29Targets142)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets138 longThirteen29Targets139 longThirteenPhase27Trie
      longThirteen29Targets138_check longThirteen29Targets139_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets140 (longThirteen29Targets141++longThirteen29Targets142) longThirteenPhase27Trie
      longThirteen29Targets140_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets141 longThirteen29Targets142 longThirteenPhase27Trie
      longThirteen29Targets141_check longThirteen29Targets142_check))) (inverse_check_append tenThirteenPhase28Config (longThirteen29Targets143++longThirteen29Targets144) (longThirteen29Targets145++(longThirteen29Targets146++longThirteen29Targets147)) longThirteenPhase27Trie
      (inverse_check_append tenThirteenPhase28Config longThirteen29Targets143 longThirteen29Targets144 longThirteenPhase27Trie
      longThirteen29Targets143_check longThirteen29Targets144_check) (inverse_check_append tenThirteenPhase28Config longThirteen29Targets145 (longThirteen29Targets146++longThirteen29Targets147) longThirteenPhase27Trie
      longThirteen29Targets145_check (inverse_check_append tenThirteenPhase28Config longThirteen29Targets146 longThirteen29Targets147 longThirteenPhase27Trie
      longThirteen29Targets146_check longThirteen29Targets147_check))))))))

theorem long_thirteen_phase27_prefix_certificate :
    (trieWords 10 longThirteenPhase27Trie).all (fun xs => decide (xs.take 8∈longThirteenPhase27Targets))=true := by decide

#print axioms long_thirteen_phase28_certificate
#print axioms long_thirteen_phase27_prefix_certificate

end UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenTables
