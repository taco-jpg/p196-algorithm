import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirtyEightTenThirteenPrefixTables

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


def longThirteenPhase29Trie : DigitTrie := .node false [(9, .node false [(16, .node false [(10, .node false [(3, .node false [(10, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(15, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])])]),(8, .node false [(0, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(5, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])])])]),(14, .node false [(13, .node false [(10, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])]),(14, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])]),(18, .node false [(0, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])]),(4, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])])])])]),(10, .node false [(1, .node false [(10, .node false [(13, .node false [(10, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])]),(14, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])]),(18, .node false [(0, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])]),(4, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])])]),(15, .node false [(3, .node false [(10, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(15, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])])]),(8, .node false [(0, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(5, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])])])])]),(6, .node false [(0, .node false [(14, .node false [(0, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])]),(4, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])]),(18, .node false [(10, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])]),(14, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])])]),(5, .node false [(4, .node false [(0, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(5, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])])]),(8, .node false [(10, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(15, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])])])])])]),(14, .node false [(16, .node false [(0, .node false [(4, .node false [(0, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(5, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])])]),(8, .node false [(10, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])]),(15, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])])])]),(4, .node false [(14, .node false [(0, .node false [(8, .node false [(9, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])]),(14, .node false [(9, .node false [(10, .node false [(1, .node true []),(6, .node true [])]),(11, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(12, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(13, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(15, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(12, .node true []),(17, .node true [])]),(17, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(12, .node false [(10, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(14, .node false [(3, .node false [(10, .node true [])])])])])]),(4, .node false [(18, .node false [(14, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])]),(18, .node false [(10, .node false [(8, .node false [(4, .node false [(10, .node false [(0, .node false [(0, .node true []),(2, .node true []),(6, .node true [])]),(1, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(2, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(5, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(17, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(13, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(6, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(14, .node false [(13, .node false [(9, .node true [])])])])])]),(14, .node false [(18, .node false [(4, .node false [(0, .node false [(0, .node false [(10, .node true []),(12, .node true []),(16, .node true [])]),(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(2, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(7, .node false [(3, .node true []),(7, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(3, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(16, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])])])]),(9, .node false [(2, .node false [(10, .node false [(9, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(15, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(4, .node false [(4, .node false [(0, .node true [])])]),(9, .node false [(3, .node false [(10, .node true [])])])])])])])])])])]

private def longThirteen31Targets0 : List (List Nat) := [[4,0,9,9,9,10,13,10,4],
    [4,0,9,9,9,10,13,10,8],
    [4,0,9,9,9,10,13,10,9],
    [4,0,9,9,9,10,13,14,18],
    [4,0,9,9,9,10,18,0,4],
    [4,0,9,9,9,10,18,0,9],
    [4,0,9,9,9,12,3,3,0],
    [4,0,9,9,9,12,3,3,1],
    [4,0,9,9,9,12,3,3,5],
    [4,0,9,9,9,12,3,3,6],
    [4,0,9,9,9,12,3,7,9],
    [4,0,9,9,9,12,3,7,10]]

private theorem longThirteen31Targets0_check :
    inverseCheck phase30Config longThirteen31Targets0 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets1 : List (List Nat) := [[4,0,9,9,9,12,3,7,11],
    [4,0,9,9,9,12,3,7,14],
    [4,0,9,9,9,12,3,7,15],
    [4,0,9,9,9,12,3,7,16],
    [4,0,9,9,9,12,7,13,0],
    [4,0,9,9,9,12,7,13,1],
    [4,0,9,9,9,12,7,13,5],
    [4,0,9,9,9,12,7,17,9],
    [4,0,9,9,9,12,7,17,10],
    [4,0,9,9,9,12,7,17,11],
    [4,0,9,9,9,12,7,17,14],
    [4,0,9,9,9,12,7,17,15]]

private theorem longThirteen31Targets1_check :
    inverseCheck phase30Config longThirteen31Targets1 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets2 : List (List Nat) := [[4,0,9,9,9,13,1,0,12],
    [4,0,9,9,9,13,1,0,13],
    [4,0,9,9,9,13,1,0,16],
    [4,0,9,9,9,13,1,0,17],
    [4,0,9,9,9,13,1,0,18],
    [4,0,9,9,9,13,1,3,0],
    [4,0,9,9,9,13,1,3,1],
    [4,0,9,9,9,13,1,3,5],
    [4,0,9,9,9,13,1,5,2],
    [4,0,9,9,9,13,1,5,3],
    [4,0,9,9,9,13,1,5,6],
    [4,0,9,9,9,13,1,5,7]]

private theorem longThirteen31Targets2_check :
    inverseCheck phase30Config longThirteen31Targets2 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets3 : List (List Nat) := [[4,0,9,9,9,13,1,5,8],
    [4,0,9,9,9,13,1,7,9],
    [4,0,9,9,9,13,1,7,10],
    [4,0,9,9,9,13,1,7,11],
    [4,0,9,9,9,13,1,7,14],
    [4,0,9,9,9,13,1,7,15],
    [4,0,9,9,9,13,5,10,11],
    [4,0,9,9,9,13,5,10,12],
    [4,0,9,9,9,13,5,10,13],
    [4,0,9,9,9,13,5,10,16],
    [4,0,9,9,9,13,5,10,17],
    [4,0,9,9,9,13,5,13,0]]

private theorem longThirteen31Targets3_check :
    inverseCheck phase30Config longThirteen31Targets3 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets4 : List (List Nat) := [[4,0,9,9,9,13,5,13,4],
    [4,0,9,9,9,13,5,13,5],
    [4,0,9,9,9,13,5,15,1],
    [4,0,9,9,9,13,5,15,2],
    [4,0,9,9,9,13,5,15,3],
    [4,0,9,9,9,13,5,15,6],
    [4,0,9,9,9,13,5,15,7],
    [4,0,9,9,9,13,5,17,9],
    [4,0,9,9,9,13,5,17,10],
    [4,0,9,9,9,13,5,17,14],
    [4,0,9,9,9,13,5,17,15],
    [4,0,9,9,14,10,3,10,14]]

private theorem longThirteen31Targets4_check :
    inverseCheck phase30Config longThirteen31Targets4 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets5 : List (List Nat) := [[4,0,9,9,14,10,3,10,18],
    [4,0,9,9,14,10,3,15,8],
    [4,0,9,9,14,10,8,0,9],
    [4,0,9,9,14,10,8,0,14],
    [4,0,9,9,14,10,8,5,9],
    [4,0,9,9,14,11,13,2,10],
    [4,0,9,9,14,11,13,2,11],
    [4,0,9,9,14,11,13,2,15],
    [4,0,9,9,14,11,13,2,16],
    [4,0,9,9,14,11,13,7,0],
    [4,0,9,9,14,11,13,7,1],
    [4,0,9,9,14,11,13,7,4]]

private theorem longThirteen31Targets5_check :
    inverseCheck phase30Config longThirteen31Targets5 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets6 : List (List Nat) := [[4,0,9,9,14,11,13,7,5],
    [4,0,9,9,14,11,13,7,6],
    [4,0,9,9,14,11,17,12,9],
    [4,0,9,9,14,11,17,12,10],
    [4,0,9,9,14,11,17,12,11],
    [4,0,9,9,14,11,17,12,15],
    [4,0,9,9,14,11,17,17,0],
    [4,0,9,9,14,11,17,17,1],
    [4,0,9,9,14,11,17,17,4],
    [4,0,9,9,14,11,17,17,5],
    [4,0,9,9,14,11,17,17,9],
    [4,0,9,9,14,12,9,11,0]]

private theorem longThirteen31Targets6_check :
    inverseCheck phase30Config longThirteen31Targets6 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets7 : List (List Nat) := [[4,0,9,9,14,12,9,11,5],
    [4,0,9,9,14,12,9,13,0],
    [4,0,9,9,14,12,9,13,1],
    [4,0,9,9,14,12,9,13,3],
    [4,0,9,9,14,12,9,13,5],
    [4,0,9,9,14,12,9,13,6],
    [4,0,9,9,14,12,9,13,7],
    [4,0,9,9,14,12,9,13,8],
    [4,0,9,9,14,12,9,15,10],
    [4,0,9,9,14,12,9,15,15],
    [4,0,9,9,14,12,9,17,10],
    [4,0,9,9,14,12,9,17,11]]

private theorem longThirteen31Targets7_check :
    inverseCheck phase30Config longThirteen31Targets7 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets8 : List (List Nat) := [[4,0,9,9,14,12,9,17,13],
    [4,0,9,9,14,12,9,17,15],
    [4,0,9,9,14,12,9,17,16],
    [4,0,9,9,14,12,9,17,17],
    [4,0,9,9,14,12,9,17,18],
    [4,0,9,9,14,12,11,0,2],
    [4,0,9,9,14,12,11,0,3],
    [4,0,9,9,14,12,11,0,6],
    [4,0,9,9,14,12,11,0,7],
    [4,0,9,9,14,12,11,0,8],
    [4,0,9,9,14,12,11,2,10],
    [4,0,9,9,14,12,11,2,11]]

private theorem longThirteen31Targets8_check :
    inverseCheck phase30Config longThirteen31Targets8 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets9 : List (List Nat) := [[4,0,9,9,14,12,11,2,15],
    [4,0,9,9,14,12,11,4,12],
    [4,0,9,9,14,12,11,4,13],
    [4,0,9,9,14,12,11,4,16],
    [4,0,9,9,14,12,11,4,17],
    [4,0,9,9,14,12,11,4,18],
    [4,0,9,9,14,12,11,7,0],
    [4,0,9,9,14,12,11,7,1],
    [4,0,9,9,14,12,11,7,4],
    [4,0,9,9,14,12,11,7,5],
    [4,0,9,9,14,12,15,10,1],
    [4,0,9,9,14,12,15,10,2]]

private theorem longThirteen31Targets9_check :
    inverseCheck phase30Config longThirteen31Targets9 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets10 : List (List Nat) := [[4,0,9,9,14,12,15,10,3],
    [4,0,9,9,14,12,15,10,6],
    [4,0,9,9,14,12,15,10,7],
    [4,0,9,9,14,12,15,12,9],
    [4,0,9,9,14,12,15,12,10],
    [4,0,9,9,14,12,15,12,14],
    [4,0,9,9,14,12,15,12,15],
    [4,0,9,9,14,12,15,14,11],
    [4,0,9,9,14,12,15,14,12],
    [4,0,9,9,14,12,15,14,13],
    [4,0,9,9,14,12,15,14,16],
    [4,0,9,9,14,12,15,14,17]]

private theorem longThirteen31Targets10_check :
    inverseCheck phase30Config longThirteen31Targets10 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets11 : List (List Nat) := [[4,0,9,9,14,12,15,17,0],
    [4,0,9,9,14,12,15,17,4],
    [4,0,9,9,14,12,15,17,5],
    [4,0,9,9,14,12,15,17,9],
    [4,0,9,12,16,4,1,0,10],
    [4,0,9,12,16,4,1,0,11],
    [4,0,9,12,16,4,1,0,12],
    [4,0,9,12,16,4,1,0,14],
    [4,0,9,12,16,4,1,0,15],
    [4,0,9,12,16,4,1,0,16],
    [4,0,9,12,16,4,1,0,17],
    [4,0,9,12,16,4,1,0,18]]

private theorem longThirteen31Targets11_check :
    inverseCheck phase30Config longThirteen31Targets11 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets12 : List (List Nat) := [[4,0,9,12,16,4,1,1,0],
    [4,0,9,12,16,4,1,1,5],
    [4,0,9,12,16,4,1,2,13],
    [4,0,9,12,16,4,1,2,18],
    [4,0,9,12,16,4,1,3,2],
    [4,0,9,12,16,4,1,3,3],
    [4,0,9,12,16,4,1,3,4],
    [4,0,9,12,16,4,1,3,7],
    [4,0,9,12,16,4,1,3,8],
    [4,0,9,12,16,4,1,5,0],
    [4,0,9,12,16,4,1,5,1],
    [4,0,9,12,16,4,1,5,2]]

private theorem longThirteen31Targets12_check :
    inverseCheck phase30Config longThirteen31Targets12 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets13 : List (List Nat) := [[4,0,9,12,16,4,1,5,4],
    [4,0,9,12,16,4,1,5,5],
    [4,0,9,12,16,4,1,5,6],
    [4,0,9,12,16,4,1,5,7],
    [4,0,9,12,16,4,1,5,8],
    [4,0,9,12,16,4,1,5,9],
    [4,0,9,12,16,4,1,5,10],
    [4,0,9,12,16,4,1,5,14],
    [4,0,9,12,16,4,1,5,15],
    [4,0,9,12,16,4,1,7,3],
    [4,0,9,12,16,4,1,7,8],
    [4,0,9,12,16,4,1,7,12]]

private theorem longThirteen31Targets13_check :
    inverseCheck phase30Config longThirteen31Targets13 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets14 : List (List Nat) := [[4,0,9,12,16,4,1,7,13],
    [4,0,9,12,16,4,1,7,17],
    [4,0,9,12,16,4,1,7,18],
    [4,0,9,12,16,4,3,3,10],
    [4,0,9,12,16,4,3,3,11],
    [4,0,9,12,16,4,3,3,15],
    [4,0,9,12,16,4,3,8,0],
    [4,0,9,12,16,4,3,8,1],
    [4,0,9,12,16,4,3,8,4],
    [4,0,9,12,16,4,3,8,5],
    [4,0,9,12,16,9,0,10,10],
    [4,0,9,12,16,9,0,10,11]]

private theorem longThirteen31Targets14_check :
    inverseCheck phase30Config longThirteen31Targets14 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets15 : List (List Nat) := [[4,0,9,12,16,9,0,10,12],
    [4,0,9,12,16,9,0,10,13],
    [4,0,9,12,16,9,0,10,14],
    [4,0,9,12,16,9,0,10,15],
    [4,0,9,12,16,9,0,10,16],
    [4,0,9,12,16,9,0,10,18],
    [4,0,9,12,16,9,0,11,0],
    [4,0,9,12,16,9,0,11,4],
    [4,0,9,12,16,9,0,12,13],
    [4,0,9,12,16,9,0,12,17],
    [4,0,9,12,16,9,0,13,2],
    [4,0,9,12,16,9,0,13,3]]

private theorem longThirteen31Targets15_check :
    inverseCheck phase30Config longThirteen31Targets15 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets16 : List (List Nat) := [[4,0,9,12,16,9,0,13,4],
    [4,0,9,12,16,9,0,13,6],
    [4,0,9,12,16,9,0,13,7],
    [4,0,9,12,16,9,0,13,9],
    [4,0,9,12,16,9,0,15,0],
    [4,0,9,12,16,9,0,15,1],
    [4,0,9,12,16,9,0,15,2],
    [4,0,9,12,16,9,0,15,3],
    [4,0,9,12,16,9,0,15,4],
    [4,0,9,12,16,9,0,15,5],
    [4,0,9,12,16,9,0,15,6],
    [4,0,9,12,16,9,0,15,8]]

private theorem longThirteen31Targets16_check :
    inverseCheck phase30Config longThirteen31Targets16 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets17 : List (List Nat) := [[4,0,9,12,16,9,0,15,9],
    [4,0,9,12,16,9,0,15,10],
    [4,0,9,12,16,9,0,15,14],
    [4,0,9,12,16,9,0,17,3],
    [4,0,9,12,16,9,0,17,7],
    [4,0,9,12,16,9,0,17,12],
    [4,0,9,12,16,9,0,17,13],
    [4,0,9,12,16,9,0,17,16],
    [4,0,9,12,16,9,0,17,17],
    [4,0,9,12,16,9,2,13,10],
    [4,0,9,12,16,9,2,13,14],
    [4,0,9,12,16,9,2,13,15]]

private theorem longThirteen31Targets17_check :
    inverseCheck phase30Config longThirteen31Targets17 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets18 : List (List Nat) := [[4,0,9,12,16,9,2,18,0],
    [4,0,9,12,16,9,2,18,4],
    [4,0,9,12,16,9,2,18,5],
    [4,0,9,12,16,9,2,18,9],
    [4,0,9,14,14,0,4,0,9],
    [4,0,9,14,14,0,4,0,14],
    [4,0,9,14,14,0,4,5,9],
    [4,0,9,14,14,0,8,10,14],
    [4,0,9,14,14,0,8,10,18],
    [4,0,9,14,14,0,8,15,8],
    [4,0,9,14,14,1,13,12,9],
    [4,0,9,14,14,1,13,12,10]]

private theorem longThirteen31Targets18_check :
    inverseCheck phase30Config longThirteen31Targets18 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets19 : List (List Nat) := [[4,0,9,14,14,1,13,12,11],
    [4,0,9,14,14,1,13,12,15],
    [4,0,9,14,14,1,13,17,0],
    [4,0,9,14,14,1,13,17,1],
    [4,0,9,14,14,1,13,17,4],
    [4,0,9,14,14,1,13,17,5],
    [4,0,9,14,14,1,13,17,9],
    [4,0,9,14,14,1,18,2,10],
    [4,0,9,14,14,1,18,2,11],
    [4,0,9,14,14,1,18,2,15],
    [4,0,9,14,14,1,18,2,16],
    [4,0,9,14,14,1,18,7,0]]

private theorem longThirteen31Targets19_check :
    inverseCheck phase30Config longThirteen31Targets19 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets20 : List (List Nat) := [[4,0,9,14,14,1,18,7,1],
    [4,0,9,14,14,1,18,7,4],
    [4,0,9,14,14,1,18,7,5],
    [4,0,9,14,14,1,18,7,6],
    [4,0,9,14,14,2,10,1,1],
    [4,0,9,14,14,2,10,1,5],
    [4,0,9,14,14,2,10,3,1],
    [4,0,9,14,14,2,10,3,2],
    [4,0,9,14,14,2,10,3,3],
    [4,0,9,14,14,2,10,3,4],
    [4,0,9,14,14,2,10,3,5],
    [4,0,9,14,14,2,10,3,6]]

private theorem longThirteen31Targets20_check :
    inverseCheck phase30Config longThirteen31Targets20 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets21 : List (List Nat) := [[4,0,9,14,14,2,10,3,8],
    [4,0,9,14,14,2,10,5,11],
    [4,0,9,14,14,2,10,5,15],
    [4,0,9,14,14,2,10,7,11],
    [4,0,9,14,14,2,10,7,12],
    [4,0,9,14,14,2,10,7,13],
    [4,0,9,14,14,2,10,7,14],
    [4,0,9,14,14,2,10,7,15],
    [4,0,9,14,14,2,10,7,16],
    [4,0,9,14,14,2,10,7,18],
    [4,0,9,14,14,2,11,10,1],
    [4,0,9,14,14,2,11,10,2]]

private theorem longThirteen31Targets21_check :
    inverseCheck phase30Config longThirteen31Targets21 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets22 : List (List Nat) := [[4,0,9,14,14,2,11,10,3],
    [4,0,9,14,14,2,11,10,6],
    [4,0,9,14,14,2,11,10,7],
    [4,0,9,14,14,2,11,12,9],
    [4,0,9,14,14,2,11,12,10],
    [4,0,9,14,14,2,11,12,14],
    [4,0,9,14,14,2,11,12,15],
    [4,0,9,14,14,2,11,14,11],
    [4,0,9,14,14,2,11,14,12],
    [4,0,9,14,14,2,11,14,13],
    [4,0,9,14,14,2,11,14,16],
    [4,0,9,14,14,2,11,14,17]]

private theorem longThirteen31Targets22_check :
    inverseCheck phase30Config longThirteen31Targets22 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets23 : List (List Nat) := [[4,0,9,14,14,2,11,17,0],
    [4,0,9,14,14,2,11,17,4],
    [4,0,9,14,14,2,11,17,5],
    [4,0,9,14,14,2,11,17,9],
    [4,0,9,14,14,2,16,0,2],
    [4,0,9,14,14,2,16,0,3],
    [4,0,9,14,14,2,16,0,6],
    [4,0,9,14,14,2,16,0,7],
    [4,0,9,14,14,2,16,0,8],
    [4,0,9,14,14,2,16,2,10],
    [4,0,9,14,14,2,16,2,11],
    [4,0,9,14,14,2,16,2,15]]

private theorem longThirteen31Targets23_check :
    inverseCheck phase30Config longThirteen31Targets23 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets24 : List (List Nat) := [[4,0,9,14,14,2,16,4,12],
    [4,0,9,14,14,2,16,4,13],
    [4,0,9,14,14,2,16,4,16],
    [4,0,9,14,14,2,16,4,17],
    [4,0,9,14,14,2,16,4,18],
    [4,0,9,14,14,2,16,7,0],
    [4,0,9,14,14,2,16,7,1],
    [4,0,9,14,14,2,16,7,4],
    [4,0,9,14,14,2,16,7,5],
    [4,0,14,12,6,4,11,0,0],
    [4,0,14,12,6,4,11,0,1],
    [4,0,14,12,6,4,11,0,2]]

private theorem longThirteen31Targets24_check :
    inverseCheck phase30Config longThirteen31Targets24 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets25 : List (List Nat) := [[4,0,14,12,6,4,11,0,4],
    [4,0,14,12,6,4,11,0,5],
    [4,0,14,12,6,4,11,0,6],
    [4,0,14,12,6,4,11,0,7],
    [4,0,14,12,6,4,11,0,8],
    [4,0,14,12,6,4,11,0,10],
    [4,0,14,12,6,4,11,0,15],
    [4,0,14,12,6,4,11,2,3],
    [4,0,14,12,6,4,11,2,8],
    [4,0,14,12,6,4,11,2,9],
    [4,0,14,12,6,4,11,2,12],
    [4,0,14,12,6,4,11,2,13]]

private theorem longThirteen31Targets25_check :
    inverseCheck phase30Config longThirteen31Targets25 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets26 : List (List Nat) := [[4,0,14,12,6,4,11,2,14],
    [4,0,14,12,6,4,11,2,17],
    [4,0,14,12,6,4,11,2,18],
    [4,0,14,12,6,4,11,4,10],
    [4,0,14,12,6,4,11,4,11],
    [4,0,14,12,6,4,11,4,12],
    [4,0,14,12,6,4,11,4,14],
    [4,0,14,12,6,4,11,4,15],
    [4,0,14,12,6,4,11,4,16],
    [4,0,14,12,6,4,11,4,17],
    [4,0,14,12,6,4,11,4,18],
    [4,0,14,12,6,4,11,5,0]]

private theorem longThirteen31Targets26_check :
    inverseCheck phase30Config longThirteen31Targets26 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets27 : List (List Nat) := [[4,0,14,12,6,4,11,5,4],
    [4,0,14,12,6,4,11,5,5],
    [4,0,14,12,6,4,11,6,13],
    [4,0,14,12,6,4,11,6,18],
    [4,0,14,12,6,4,11,7,2],
    [4,0,14,12,6,4,11,7,3],
    [4,0,14,12,6,4,11,7,7],
    [4,0,14,12,6,4,11,7,8],
    [4,0,14,12,6,4,13,3,0],
    [4,0,14,12,6,4,13,3,1],
    [4,0,14,12,6,4,13,3,5],
    [4,0,14,12,6,4,13,7,9]]

private theorem longThirteen31Targets27_check :
    inverseCheck phase30Config longThirteen31Targets27 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets28 : List (List Nat) := [[4,0,14,12,6,4,13,7,10],
    [4,0,14,12,6,4,13,7,11],
    [4,0,14,12,6,4,13,7,14],
    [4,0,14,12,6,4,13,7,15],
    [4,0,14,14,4,0,14,0,4],
    [4,0,14,14,4,0,14,0,9],
    [4,0,14,14,4,0,18,10,4],
    [4,0,14,14,4,0,18,10,8],
    [4,0,14,14,4,0,18,10,9],
    [4,0,14,14,4,0,18,14,18],
    [4,0,14,14,4,2,3,13,0],
    [4,0,14,14,4,2,3,13,1]]

private theorem longThirteen31Targets28_check :
    inverseCheck phase30Config longThirteen31Targets28 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets29 : List (List Nat) := [[4,0,14,14,4,2,3,13,5],
    [4,0,14,14,4,2,3,17,9],
    [4,0,14,14,4,2,3,17,10],
    [4,0,14,14,4,2,3,17,11],
    [4,0,14,14,4,2,3,17,14],
    [4,0,14,14,4,2,3,17,15],
    [4,0,14,14,4,2,8,3,0],
    [4,0,14,14,4,2,8,3,1],
    [4,0,14,14,4,2,8,3,5],
    [4,0,14,14,4,2,8,3,6],
    [4,0,14,14,4,2,8,7,9],
    [4,0,14,14,4,2,8,7,10]]

private theorem longThirteen31Targets29_check :
    inverseCheck phase30Config longThirteen31Targets29 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets30 : List (List Nat) := [[4,0,14,14,4,2,8,7,11],
    [4,0,14,14,4,2,8,7,14],
    [4,0,14,14,4,2,8,7,15],
    [4,0,14,14,4,2,8,7,16],
    [4,0,14,14,4,3,0,1,11],
    [4,0,14,14,4,3,0,1,15],
    [4,0,14,14,4,3,0,3,11],
    [4,0,14,14,4,3,0,3,12],
    [4,0,14,14,4,3,0,3,13],
    [4,0,14,14,4,3,0,3,14],
    [4,0,14,14,4,3,0,3,15],
    [4,0,14,14,4,3,0,3,16]]

private theorem longThirteen31Targets30_check :
    inverseCheck phase30Config longThirteen31Targets30 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets31 : List (List Nat) := [[4,0,14,14,4,3,0,3,18],
    [4,0,14,14,4,3,0,6,1],
    [4,0,14,14,4,3,0,6,5],
    [4,0,14,14,4,3,0,8,1],
    [4,0,14,14,4,3,0,8,2],
    [4,0,14,14,4,3,0,8,3],
    [4,0,14,14,4,3,0,8,4],
    [4,0,14,14,4,3,0,8,5],
    [4,0,14,14,4,3,0,8,6],
    [4,0,14,14,4,3,0,8,8],
    [4,0,14,14,4,3,1,10,11],
    [4,0,14,14,4,3,1,10,12]]

private theorem longThirteen31Targets31_check :
    inverseCheck phase30Config longThirteen31Targets31 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets32 : List (List Nat) := [[4,0,14,14,4,3,1,10,13],
    [4,0,14,14,4,3,1,10,16],
    [4,0,14,14,4,3,1,10,17],
    [4,0,14,14,4,3,1,13,0],
    [4,0,14,14,4,3,1,13,4],
    [4,0,14,14,4,3,1,13,5],
    [4,0,14,14,4,3,1,15,1],
    [4,0,14,14,4,3,1,15,2],
    [4,0,14,14,4,3,1,15,3],
    [4,0,14,14,4,3,1,15,6],
    [4,0,14,14,4,3,1,15,7],
    [4,0,14,14,4,3,1,17,9]]

private theorem longThirteen31Targets32_check :
    inverseCheck phase30Config longThirteen31Targets32 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets33 : List (List Nat) := [[4,0,14,14,4,3,1,17,10],
    [4,0,14,14,4,3,1,17,14],
    [4,0,14,14,4,3,1,17,15],
    [4,0,14,14,4,3,6,0,12],
    [4,0,14,14,4,3,6,0,13],
    [4,0,14,14,4,3,6,0,16],
    [4,0,14,14,4,3,6,0,17],
    [4,0,14,14,4,3,6,0,18],
    [4,0,14,14,4,3,6,3,0],
    [4,0,14,14,4,3,6,3,1],
    [4,0,14,14,4,3,6,3,5],
    [4,0,14,14,4,3,6,5,2]]

private theorem longThirteen31Targets33_check :
    inverseCheck phase30Config longThirteen31Targets33 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets34 : List (List Nat) := [[4,0,14,14,4,3,6,5,3],
    [4,0,14,14,4,3,6,5,6],
    [4,0,14,14,4,3,6,5,7],
    [4,0,14,14,4,3,6,5,8],
    [4,0,14,14,4,3,6,7,9],
    [4,0,14,14,4,3,6,7,10],
    [4,0,14,14,4,3,6,7,11],
    [4,0,14,14,4,3,6,7,14],
    [4,0,14,14,4,3,6,7,15],
    [4,0,14,14,9,0,4,0,9],
    [4,0,14,14,9,0,4,0,14],
    [4,0,14,14,9,0,4,5,9]]

private theorem longThirteen31Targets34_check :
    inverseCheck phase30Config longThirteen31Targets34 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets35 : List (List Nat) := [[4,0,14,14,9,0,8,10,14],
    [4,0,14,14,9,0,8,10,18],
    [4,0,14,14,9,0,8,15,8],
    [4,0,14,14,9,1,13,12,9],
    [4,0,14,14,9,1,13,12,10],
    [4,0,14,14,9,1,13,12,11],
    [4,0,14,14,9,1,13,12,15],
    [4,0,14,14,9,1,13,17,0],
    [4,0,14,14,9,1,13,17,1],
    [4,0,14,14,9,1,13,17,4],
    [4,0,14,14,9,1,13,17,5],
    [4,0,14,14,9,1,13,17,9]]

private theorem longThirteen31Targets35_check :
    inverseCheck phase30Config longThirteen31Targets35 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets36 : List (List Nat) := [[4,0,14,14,9,1,18,2,10],
    [4,0,14,14,9,1,18,2,11],
    [4,0,14,14,9,1,18,2,15],
    [4,0,14,14,9,1,18,2,16],
    [4,0,14,14,9,1,18,7,0],
    [4,0,14,14,9,1,18,7,1],
    [4,0,14,14,9,1,18,7,4],
    [4,0,14,14,9,1,18,7,5],
    [4,0,14,14,9,1,18,7,6],
    [4,0,14,14,9,2,10,1,1],
    [4,0,14,14,9,2,10,1,5],
    [4,0,14,14,9,2,10,3,1]]

private theorem longThirteen31Targets36_check :
    inverseCheck phase30Config longThirteen31Targets36 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets37 : List (List Nat) := [[4,0,14,14,9,2,10,3,2],
    [4,0,14,14,9,2,10,3,3],
    [4,0,14,14,9,2,10,3,4],
    [4,0,14,14,9,2,10,3,5],
    [4,0,14,14,9,2,10,3,6],
    [4,0,14,14,9,2,10,3,8],
    [4,0,14,14,9,2,10,5,11],
    [4,0,14,14,9,2,10,5,15],
    [4,0,14,14,9,2,10,7,11],
    [4,0,14,14,9,2,10,7,12],
    [4,0,14,14,9,2,10,7,13],
    [4,0,14,14,9,2,10,7,14]]

private theorem longThirteen31Targets37_check :
    inverseCheck phase30Config longThirteen31Targets37 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets38 : List (List Nat) := [[4,0,14,14,9,2,10,7,15],
    [4,0,14,14,9,2,10,7,16],
    [4,0,14,14,9,2,10,7,18],
    [4,0,14,14,9,2,11,10,1],
    [4,0,14,14,9,2,11,10,2],
    [4,0,14,14,9,2,11,10,3],
    [4,0,14,14,9,2,11,10,6],
    [4,0,14,14,9,2,11,10,7],
    [4,0,14,14,9,2,11,12,9],
    [4,0,14,14,9,2,11,12,10],
    [4,0,14,14,9,2,11,12,14],
    [4,0,14,14,9,2,11,12,15]]

private theorem longThirteen31Targets38_check :
    inverseCheck phase30Config longThirteen31Targets38 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets39 : List (List Nat) := [[4,0,14,14,9,2,11,14,11],
    [4,0,14,14,9,2,11,14,12],
    [4,0,14,14,9,2,11,14,13],
    [4,0,14,14,9,2,11,14,16],
    [4,0,14,14,9,2,11,14,17],
    [4,0,14,14,9,2,11,17,0],
    [4,0,14,14,9,2,11,17,4],
    [4,0,14,14,9,2,11,17,5],
    [4,0,14,14,9,2,11,17,9],
    [4,0,14,14,9,2,16,0,2],
    [4,0,14,14,9,2,16,0,3],
    [4,0,14,14,9,2,16,0,6]]

private theorem longThirteen31Targets39_check :
    inverseCheck phase30Config longThirteen31Targets39 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets40 : List (List Nat) := [[4,0,14,14,9,2,16,0,7],
    [4,0,14,14,9,2,16,0,8],
    [4,0,14,14,9,2,16,2,10],
    [4,0,14,14,9,2,16,2,11],
    [4,0,14,14,9,2,16,2,15],
    [4,0,14,14,9,2,16,4,12],
    [4,0,14,14,9,2,16,4,13],
    [4,0,14,14,9,2,16,4,16],
    [4,0,14,14,9,2,16,4,17],
    [4,0,14,14,9,2,16,4,18],
    [4,0,14,14,9,2,16,7,0],
    [4,0,14,14,9,2,16,7,1]]

private theorem longThirteen31Targets40_check :
    inverseCheck phase30Config longThirteen31Targets40 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets41 : List (List Nat) := [[4,0,14,14,9,2,16,7,4],
    [4,0,14,14,9,2,16,7,5],
    [4,5,9,2,16,14,0,10,10],
    [4,5,9,2,16,14,0,10,11],
    [4,5,9,2,16,14,0,10,12],
    [4,5,9,2,16,14,0,10,13],
    [4,5,9,2,16,14,0,10,14],
    [4,5,9,2,16,14,0,10,15],
    [4,5,9,2,16,14,0,10,16],
    [4,5,9,2,16,14,0,10,18],
    [4,5,9,2,16,14,0,11,0],
    [4,5,9,2,16,14,0,11,4]]

private theorem longThirteen31Targets41_check :
    inverseCheck phase30Config longThirteen31Targets41 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets42 : List (List Nat) := [[4,5,9,2,16,14,0,12,13],
    [4,5,9,2,16,14,0,12,17],
    [4,5,9,2,16,14,0,13,2],
    [4,5,9,2,16,14,0,13,3],
    [4,5,9,2,16,14,0,13,4],
    [4,5,9,2,16,14,0,13,6],
    [4,5,9,2,16,14,0,13,7],
    [4,5,9,2,16,14,0,13,9],
    [4,5,9,2,16,14,0,15,0],
    [4,5,9,2,16,14,0,15,1],
    [4,5,9,2,16,14,0,15,2],
    [4,5,9,2,16,14,0,15,3]]

private theorem longThirteen31Targets42_check :
    inverseCheck phase30Config longThirteen31Targets42 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets43 : List (List Nat) := [[4,5,9,2,16,14,0,15,4],
    [4,5,9,2,16,14,0,15,5],
    [4,5,9,2,16,14,0,15,6],
    [4,5,9,2,16,14,0,15,8],
    [4,5,9,2,16,14,0,15,9],
    [4,5,9,2,16,14,0,15,10],
    [4,5,9,2,16,14,0,15,14],
    [4,5,9,2,16,14,0,17,3],
    [4,5,9,2,16,14,0,17,7],
    [4,5,9,2,16,14,0,17,12],
    [4,5,9,2,16,14,0,17,13],
    [4,5,9,2,16,14,0,17,16]]

private theorem longThirteen31Targets43_check :
    inverseCheck phase30Config longThirteen31Targets43 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets44 : List (List Nat) := [[4,5,9,2,16,14,0,17,17],
    [4,5,9,2,16,14,2,13,10],
    [4,5,9,2,16,14,2,13,14],
    [4,5,9,2,16,14,2,13,15],
    [4,5,9,2,16,14,2,18,0],
    [4,5,9,2,16,14,2,18,4],
    [4,5,9,2,16,14,2,18,5],
    [4,5,9,2,16,14,2,18,9],
    [4,5,9,7,6,9,11,0,0],
    [4,5,9,7,6,9,11,0,1],
    [4,5,9,7,6,9,11,0,2],
    [4,5,9,7,6,9,11,0,4]]

private theorem longThirteen31Targets44_check :
    inverseCheck phase30Config longThirteen31Targets44 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets45 : List (List Nat) := [[4,5,9,7,6,9,11,0,5],
    [4,5,9,7,6,9,11,0,6],
    [4,5,9,7,6,9,11,0,7],
    [4,5,9,7,6,9,11,0,8],
    [4,5,9,7,6,9,11,0,10],
    [4,5,9,7,6,9,11,0,15],
    [4,5,9,7,6,9,11,2,3],
    [4,5,9,7,6,9,11,2,8],
    [4,5,9,7,6,9,11,2,9],
    [4,5,9,7,6,9,11,2,12],
    [4,5,9,7,6,9,11,2,13],
    [4,5,9,7,6,9,11,2,14]]

private theorem longThirteen31Targets45_check :
    inverseCheck phase30Config longThirteen31Targets45 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets46 : List (List Nat) := [[4,5,9,7,6,9,11,2,17],
    [4,5,9,7,6,9,11,2,18],
    [4,5,9,7,6,9,11,4,10],
    [4,5,9,7,6,9,11,4,11],
    [4,5,9,7,6,9,11,4,12],
    [4,5,9,7,6,9,11,4,14],
    [4,5,9,7,6,9,11,4,15],
    [4,5,9,7,6,9,11,4,16],
    [4,5,9,7,6,9,11,4,17],
    [4,5,9,7,6,9,11,4,18],
    [4,5,9,7,6,9,11,5,0],
    [4,5,9,7,6,9,11,5,4]]

private theorem longThirteen31Targets46_check :
    inverseCheck phase30Config longThirteen31Targets46 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets47 : List (List Nat) := [[4,5,9,7,6,9,11,5,5],
    [4,5,9,7,6,9,11,6,13],
    [4,5,9,7,6,9,11,6,18],
    [4,5,9,7,6,9,11,7,2],
    [4,5,9,7,6,9,11,7,3],
    [4,5,9,7,6,9,11,7,7],
    [4,5,9,7,6,9,11,7,8],
    [4,5,9,7,6,9,13,3,0],
    [4,5,9,7,6,9,13,3,1],
    [4,5,9,7,6,9,13,3,5],
    [4,5,9,7,6,9,13,7,9],
    [4,5,9,7,6,9,13,7,10]]

private theorem longThirteen31Targets47_check :
    inverseCheck phase30Config longThirteen31Targets47 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets48 : List (List Nat) := [[4,5,9,7,6,9,13,7,11],
    [4,5,9,7,6,9,13,7,14],
    [4,5,9,7,6,9,13,7,15],
    [4,5,9,7,6,14,10,10,0],
    [4,5,9,7,6,14,10,10,1],
    [4,5,9,7,6,14,10,10,2],
    [4,5,9,7,6,14,10,10,3],
    [4,5,9,7,6,14,10,10,4],
    [4,5,9,7,6,14,10,10,5],
    [4,5,9,7,6,14,10,10,6],
    [4,5,9,7,6,14,10,10,8],
    [4,5,9,7,6,14,10,10,9]]

private theorem longThirteen31Targets48_check :
    inverseCheck phase30Config longThirteen31Targets48 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets49 : List (List Nat) := [[4,5,9,7,6,14,10,10,10],
    [4,5,9,7,6,14,10,10,14],
    [4,5,9,7,6,14,10,12,3],
    [4,5,9,7,6,14,10,12,7],
    [4,5,9,7,6,14,10,12,12],
    [4,5,9,7,6,14,10,12,13],
    [4,5,9,7,6,14,10,12,14],
    [4,5,9,7,6,14,10,12,16],
    [4,5,9,7,6,14,10,12,17],
    [4,5,9,7,6,14,10,14,10],
    [4,5,9,7,6,14,10,14,11],
    [4,5,9,7,6,14,10,14,12]]

private theorem longThirteen31Targets49_check :
    inverseCheck phase30Config longThirteen31Targets49 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets50 : List (List Nat) := [[4,5,9,7,6,14,10,14,13],
    [4,5,9,7,6,14,10,14,14],
    [4,5,9,7,6,14,10,14,15],
    [4,5,9,7,6,14,10,14,16],
    [4,5,9,7,6,14,10,14,18],
    [4,5,9,7,6,14,10,15,0],
    [4,5,9,7,6,14,10,15,4],
    [4,5,9,7,6,14,10,15,9],
    [4,5,9,7,6,14,10,16,13],
    [4,5,9,7,6,14,10,16,17],
    [4,5,9,7,6,14,10,17,2],
    [4,5,9,7,6,14,10,17,3]]

private theorem longThirteen31Targets50_check :
    inverseCheck phase30Config longThirteen31Targets50 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets51 : List (List Nat) := [[4,5,9,7,6,14,10,17,6],
    [4,5,9,7,6,14,10,17,7],
    [4,5,9,7,6,14,12,13,0],
    [4,5,9,7,6,14,12,13,4],
    [4,5,9,7,6,14,12,13,5],
    [4,5,9,7,6,14,12,17,10],
    [4,5,9,7,6,14,12,17,14],
    [4,5,9,7,6,14,12,17,15],
    [4,5,9,9,9,0,14,0,4],
    [4,5,9,9,9,0,14,0,9],
    [4,5,9,9,9,0,18,10,4],
    [4,5,9,9,9,0,18,10,8]]

private theorem longThirteen31Targets51_check :
    inverseCheck phase30Config longThirteen31Targets51 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets52 : List (List Nat) := [[4,5,9,9,9,0,18,10,9],
    [4,5,9,9,9,0,18,14,18],
    [4,5,9,9,9,2,3,13,0],
    [4,5,9,9,9,2,3,13,1],
    [4,5,9,9,9,2,3,13,5],
    [4,5,9,9,9,2,3,17,9],
    [4,5,9,9,9,2,3,17,10],
    [4,5,9,9,9,2,3,17,11],
    [4,5,9,9,9,2,3,17,14],
    [4,5,9,9,9,2,3,17,15],
    [4,5,9,9,9,2,8,3,0],
    [4,5,9,9,9,2,8,3,1]]

private theorem longThirteen31Targets52_check :
    inverseCheck phase30Config longThirteen31Targets52 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets53 : List (List Nat) := [[4,5,9,9,9,2,8,3,5],
    [4,5,9,9,9,2,8,3,6],
    [4,5,9,9,9,2,8,7,9],
    [4,5,9,9,9,2,8,7,10],
    [4,5,9,9,9,2,8,7,11],
    [4,5,9,9,9,2,8,7,14],
    [4,5,9,9,9,2,8,7,15],
    [4,5,9,9,9,2,8,7,16],
    [4,5,9,9,9,3,0,1,11],
    [4,5,9,9,9,3,0,1,15],
    [4,5,9,9,9,3,0,3,11],
    [4,5,9,9,9,3,0,3,12]]

private theorem longThirteen31Targets53_check :
    inverseCheck phase30Config longThirteen31Targets53 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets54 : List (List Nat) := [[4,5,9,9,9,3,0,3,13],
    [4,5,9,9,9,3,0,3,14],
    [4,5,9,9,9,3,0,3,15],
    [4,5,9,9,9,3,0,3,16],
    [4,5,9,9,9,3,0,3,18],
    [4,5,9,9,9,3,0,6,1],
    [4,5,9,9,9,3,0,6,5],
    [4,5,9,9,9,3,0,8,1],
    [4,5,9,9,9,3,0,8,2],
    [4,5,9,9,9,3,0,8,3],
    [4,5,9,9,9,3,0,8,4],
    [4,5,9,9,9,3,0,8,5]]

private theorem longThirteen31Targets54_check :
    inverseCheck phase30Config longThirteen31Targets54 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets55 : List (List Nat) := [[4,5,9,9,9,3,0,8,6],
    [4,5,9,9,9,3,0,8,8],
    [4,5,9,9,9,3,1,10,11],
    [4,5,9,9,9,3,1,10,12],
    [4,5,9,9,9,3,1,10,13],
    [4,5,9,9,9,3,1,10,16],
    [4,5,9,9,9,3,1,10,17],
    [4,5,9,9,9,3,1,13,0],
    [4,5,9,9,9,3,1,13,4],
    [4,5,9,9,9,3,1,13,5],
    [4,5,9,9,9,3,1,15,1],
    [4,5,9,9,9,3,1,15,2]]

private theorem longThirteen31Targets55_check :
    inverseCheck phase30Config longThirteen31Targets55 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets56 : List (List Nat) := [[4,5,9,9,9,3,1,15,3],
    [4,5,9,9,9,3,1,15,6],
    [4,5,9,9,9,3,1,15,7],
    [4,5,9,9,9,3,1,17,9],
    [4,5,9,9,9,3,1,17,10],
    [4,5,9,9,9,3,1,17,14],
    [4,5,9,9,9,3,1,17,15],
    [4,5,9,9,9,3,6,0,12],
    [4,5,9,9,9,3,6,0,13],
    [4,5,9,9,9,3,6,0,16],
    [4,5,9,9,9,3,6,0,17],
    [4,5,9,9,9,3,6,0,18]]

private theorem longThirteen31Targets56_check :
    inverseCheck phase30Config longThirteen31Targets56 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets57 : List (List Nat) := [[4,5,9,9,9,3,6,3,0],
    [4,5,9,9,9,3,6,3,1],
    [4,5,9,9,9,3,6,3,5],
    [4,5,9,9,9,3,6,5,2],
    [4,5,9,9,9,3,6,5,3],
    [4,5,9,9,9,3,6,5,6],
    [4,5,9,9,9,3,6,5,7],
    [4,5,9,9,9,3,6,5,8],
    [4,5,9,9,9,3,6,7,9],
    [4,5,9,9,9,3,6,7,10],
    [4,5,9,9,9,3,6,7,11],
    [4,5,9,9,9,3,6,7,14]]

private theorem longThirteen31Targets57_check :
    inverseCheck phase30Config longThirteen31Targets57 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets58 : List (List Nat) := [[4,5,9,9,9,3,6,7,15],
    [4,5,9,9,9,5,4,0,9],
    [4,5,9,9,9,5,4,0,14],
    [4,5,9,9,9,5,4,5,9],
    [4,5,9,9,9,5,8,10,14],
    [4,5,9,9,9,5,8,10,18],
    [4,5,9,9,9,5,8,15,8],
    [4,5,9,9,9,6,13,12,9],
    [4,5,9,9,9,6,13,12,10],
    [4,5,9,9,9,6,13,12,11],
    [4,5,9,9,9,6,13,12,15],
    [4,5,9,9,9,6,13,17,0]]

private theorem longThirteen31Targets58_check :
    inverseCheck phase30Config longThirteen31Targets58 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets59 : List (List Nat) := [[4,5,9,9,9,6,13,17,1],
    [4,5,9,9,9,6,13,17,4],
    [4,5,9,9,9,6,13,17,5],
    [4,5,9,9,9,6,13,17,9],
    [4,5,9,9,9,6,18,2,10],
    [4,5,9,9,9,6,18,2,11],
    [4,5,9,9,9,6,18,2,15],
    [4,5,9,9,9,6,18,2,16],
    [4,5,9,9,9,6,18,7,0],
    [4,5,9,9,9,6,18,7,1],
    [4,5,9,9,9,6,18,7,4],
    [4,5,9,9,9,6,18,7,5]]

private theorem longThirteen31Targets59_check :
    inverseCheck phase30Config longThirteen31Targets59 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets60 : List (List Nat) := [[4,5,9,9,9,6,18,7,6],
    [4,5,9,9,9,7,9,16,0],
    [4,5,9,9,9,7,9,16,5],
    [4,5,9,9,9,7,9,18,0],
    [4,5,9,9,9,7,9,18,1],
    [4,5,9,9,9,7,9,18,3],
    [4,5,9,9,9,7,9,18,5],
    [4,5,9,9,9,7,9,18,6],
    [4,5,9,9,9,7,9,18,7],
    [4,5,9,9,9,7,9,18,8],
    [4,5,9,9,9,7,10,1,1],
    [4,5,9,9,9,7,10,1,5]]

private theorem longThirteen31Targets60_check :
    inverseCheck phase30Config longThirteen31Targets60 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets61 : List (List Nat) := [[4,5,9,9,9,7,10,3,1],
    [4,5,9,9,9,7,10,3,2],
    [4,5,9,9,9,7,10,3,3],
    [4,5,9,9,9,7,10,3,4],
    [4,5,9,9,9,7,10,3,5],
    [4,5,9,9,9,7,10,3,6],
    [4,5,9,9,9,7,10,3,8],
    [4,5,9,9,9,7,10,5,11],
    [4,5,9,9,9,7,10,5,15],
    [4,5,9,9,9,7,10,7,11],
    [4,5,9,9,9,7,10,7,12],
    [4,5,9,9,9,7,10,7,13]]

private theorem longThirteen31Targets61_check :
    inverseCheck phase30Config longThirteen31Targets61 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets62 : List (List Nat) := [[4,5,9,9,9,7,10,7,14],
    [4,5,9,9,9,7,10,7,15],
    [4,5,9,9,9,7,10,7,16],
    [4,5,9,9,9,7,10,7,18],
    [4,5,9,9,9,7,11,10,1],
    [4,5,9,9,9,7,11,10,2],
    [4,5,9,9,9,7,11,10,3],
    [4,5,9,9,9,7,11,10,6],
    [4,5,9,9,9,7,11,10,7],
    [4,5,9,9,9,7,11,12,9],
    [4,5,9,9,9,7,11,12,10],
    [4,5,9,9,9,7,11,12,14]]

private theorem longThirteen31Targets62_check :
    inverseCheck phase30Config longThirteen31Targets62 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets63 : List (List Nat) := [[4,5,9,9,9,7,11,12,15],
    [4,5,9,9,9,7,11,14,11],
    [4,5,9,9,9,7,11,14,12],
    [4,5,9,9,9,7,11,14,13],
    [4,5,9,9,9,7,11,14,16],
    [4,5,9,9,9,7,11,14,17],
    [4,5,9,9,9,7,11,17,0],
    [4,5,9,9,9,7,11,17,4],
    [4,5,9,9,9,7,11,17,5],
    [4,5,9,9,9,7,11,17,9],
    [4,5,9,9,9,7,14,15,10],
    [4,5,9,9,9,7,14,15,15]]

private theorem longThirteen31Targets63_check :
    inverseCheck phase30Config longThirteen31Targets63 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets64 : List (List Nat) := [[4,5,9,9,9,7,14,17,10],
    [4,5,9,9,9,7,14,17,11],
    [4,5,9,9,9,7,14,17,13],
    [4,5,9,9,9,7,14,17,15],
    [4,5,9,9,9,7,14,17,16],
    [4,5,9,9,9,7,14,17,17],
    [4,5,9,9,9,7,14,17,18],
    [4,5,9,9,9,7,16,0,2],
    [4,5,9,9,9,7,16,0,3],
    [4,5,9,9,9,7,16,0,6],
    [4,5,9,9,9,7,16,0,7],
    [4,5,9,9,9,7,16,0,8]]

private theorem longThirteen31Targets64_check :
    inverseCheck phase30Config longThirteen31Targets64 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets65 : List (List Nat) := [[4,5,9,9,9,7,16,2,10],
    [4,5,9,9,9,7,16,2,11],
    [4,5,9,9,9,7,16,2,15],
    [4,5,9,9,9,7,16,4,12],
    [4,5,9,9,9,7,16,4,13],
    [4,5,9,9,9,7,16,4,16],
    [4,5,9,9,9,7,16,4,17],
    [4,5,9,9,9,7,16,4,18],
    [4,5,9,9,9,7,16,7,0],
    [4,5,9,9,9,7,16,7,1],
    [4,5,9,9,9,7,16,7,4],
    [4,5,9,9,9,7,16,7,5]]

private theorem longThirteen31Targets65_check :
    inverseCheck phase30Config longThirteen31Targets65 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets66 : List (List Nat) := [[8,10,14,2,6,9,11,0,0],
    [8,10,14,2,6,9,11,0,1],
    [8,10,14,2,6,9,11,0,2],
    [8,10,14,2,6,9,11,0,4],
    [8,10,14,2,6,9,11,0,5],
    [8,10,14,2,6,9,11,0,6],
    [8,10,14,2,6,9,11,0,7],
    [8,10,14,2,6,9,11,0,8],
    [8,10,14,2,6,9,11,0,10],
    [8,10,14,2,6,9,11,0,15],
    [8,10,14,2,6,9,11,2,3],
    [8,10,14,2,6,9,11,2,8]]

private theorem longThirteen31Targets66_check :
    inverseCheck phase30Config longThirteen31Targets66 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets67 : List (List Nat) := [[8,10,14,2,6,9,11,2,9],
    [8,10,14,2,6,9,11,2,12],
    [8,10,14,2,6,9,11,2,13],
    [8,10,14,2,6,9,11,2,14],
    [8,10,14,2,6,9,11,2,17],
    [8,10,14,2,6,9,11,2,18],
    [8,10,14,2,6,9,11,4,10],
    [8,10,14,2,6,9,11,4,11],
    [8,10,14,2,6,9,11,4,12],
    [8,10,14,2,6,9,11,4,14],
    [8,10,14,2,6,9,11,4,15],
    [8,10,14,2,6,9,11,4,16]]

private theorem longThirteen31Targets67_check :
    inverseCheck phase30Config longThirteen31Targets67 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets68 : List (List Nat) := [[8,10,14,2,6,9,11,4,17],
    [8,10,14,2,6,9,11,4,18],
    [8,10,14,2,6,9,11,5,0],
    [8,10,14,2,6,9,11,5,4],
    [8,10,14,2,6,9,11,5,5],
    [8,10,14,2,6,9,11,6,13],
    [8,10,14,2,6,9,11,6,18],
    [8,10,14,2,6,9,11,7,2],
    [8,10,14,2,6,9,11,7,3],
    [8,10,14,2,6,9,11,7,7],
    [8,10,14,2,6,9,11,7,8],
    [8,10,14,2,6,9,13,3,0]]

private theorem longThirteen31Targets68_check :
    inverseCheck phase30Config longThirteen31Targets68 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets69 : List (List Nat) := [[8,10,14,2,6,9,13,3,1],
    [8,10,14,2,6,9,13,3,5],
    [8,10,14,2,6,9,13,7,9],
    [8,10,14,2,6,9,13,7,10],
    [8,10,14,2,6,9,13,7,11],
    [8,10,14,2,6,9,13,7,14],
    [8,10,14,2,6,9,13,7,15],
    [8,10,14,2,6,14,10,10,0],
    [8,10,14,2,6,14,10,10,1],
    [8,10,14,2,6,14,10,10,2],
    [8,10,14,2,6,14,10,10,3],
    [8,10,14,2,6,14,10,10,4]]

private theorem longThirteen31Targets69_check :
    inverseCheck phase30Config longThirteen31Targets69 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets70 : List (List Nat) := [[8,10,14,2,6,14,10,10,5],
    [8,10,14,2,6,14,10,10,6],
    [8,10,14,2,6,14,10,10,8],
    [8,10,14,2,6,14,10,10,9],
    [8,10,14,2,6,14,10,10,10],
    [8,10,14,2,6,14,10,10,14],
    [8,10,14,2,6,14,10,12,3],
    [8,10,14,2,6,14,10,12,7],
    [8,10,14,2,6,14,10,12,12],
    [8,10,14,2,6,14,10,12,13],
    [8,10,14,2,6,14,10,12,14],
    [8,10,14,2,6,14,10,12,16]]

private theorem longThirteen31Targets70_check :
    inverseCheck phase30Config longThirteen31Targets70 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets71 : List (List Nat) := [[8,10,14,2,6,14,10,12,17],
    [8,10,14,2,6,14,10,14,10],
    [8,10,14,2,6,14,10,14,11],
    [8,10,14,2,6,14,10,14,12],
    [8,10,14,2,6,14,10,14,13],
    [8,10,14,2,6,14,10,14,14],
    [8,10,14,2,6,14,10,14,15],
    [8,10,14,2,6,14,10,14,16],
    [8,10,14,2,6,14,10,14,18],
    [8,10,14,2,6,14,10,15,0],
    [8,10,14,2,6,14,10,15,4],
    [8,10,14,2,6,14,10,15,9]]

private theorem longThirteen31Targets71_check :
    inverseCheck phase30Config longThirteen31Targets71 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets72 : List (List Nat) := [[8,10,14,2,6,14,10,16,13],
    [8,10,14,2,6,14,10,16,17],
    [8,10,14,2,6,14,10,17,2],
    [8,10,14,2,6,14,10,17,3],
    [8,10,14,2,6,14,10,17,6],
    [8,10,14,2,6,14,10,17,7],
    [8,10,14,2,6,14,12,13,0],
    [8,10,14,2,6,14,12,13,4],
    [8,10,14,2,6,14,12,13,5],
    [8,10,14,2,6,14,12,17,10],
    [8,10,14,2,6,14,12,17,14],
    [8,10,14,2,6,14,12,17,15]]

private theorem longThirteen31Targets72_check :
    inverseCheck phase30Config longThirteen31Targets72 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets73 : List (List Nat) := [[8,10,14,4,4,10,13,10,4],
    [8,10,14,4,4,10,13,10,8],
    [8,10,14,4,4,10,13,10,9],
    [8,10,14,4,4,10,13,14,18],
    [8,10,14,4,4,10,18,0,4],
    [8,10,14,4,4,10,18,0,9],
    [8,10,14,4,4,12,3,3,0],
    [8,10,14,4,4,12,3,3,1],
    [8,10,14,4,4,12,3,3,5],
    [8,10,14,4,4,12,3,3,6],
    [8,10,14,4,4,12,3,7,9],
    [8,10,14,4,4,12,3,7,10]]

private theorem longThirteen31Targets73_check :
    inverseCheck phase30Config longThirteen31Targets73 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets74 : List (List Nat) := [[8,10,14,4,4,12,3,7,11],
    [8,10,14,4,4,12,3,7,14],
    [8,10,14,4,4,12,3,7,15],
    [8,10,14,4,4,12,3,7,16],
    [8,10,14,4,4,12,7,13,0],
    [8,10,14,4,4,12,7,13,1],
    [8,10,14,4,4,12,7,13,5],
    [8,10,14,4,4,12,7,17,9],
    [8,10,14,4,4,12,7,17,10],
    [8,10,14,4,4,12,7,17,11],
    [8,10,14,4,4,12,7,17,14],
    [8,10,14,4,4,12,7,17,15]]

private theorem longThirteen31Targets74_check :
    inverseCheck phase30Config longThirteen31Targets74 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets75 : List (List Nat) := [[8,10,14,4,4,13,1,0,12],
    [8,10,14,4,4,13,1,0,13],
    [8,10,14,4,4,13,1,0,16],
    [8,10,14,4,4,13,1,0,17],
    [8,10,14,4,4,13,1,0,18],
    [8,10,14,4,4,13,1,3,0],
    [8,10,14,4,4,13,1,3,1],
    [8,10,14,4,4,13,1,3,5],
    [8,10,14,4,4,13,1,5,2],
    [8,10,14,4,4,13,1,5,3],
    [8,10,14,4,4,13,1,5,6],
    [8,10,14,4,4,13,1,5,7]]

private theorem longThirteen31Targets75_check :
    inverseCheck phase30Config longThirteen31Targets75 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets76 : List (List Nat) := [[8,10,14,4,4,13,1,5,8],
    [8,10,14,4,4,13,1,7,9],
    [8,10,14,4,4,13,1,7,10],
    [8,10,14,4,4,13,1,7,11],
    [8,10,14,4,4,13,1,7,14],
    [8,10,14,4,4,13,1,7,15],
    [8,10,14,4,4,13,5,10,11],
    [8,10,14,4,4,13,5,10,12],
    [8,10,14,4,4,13,5,10,13],
    [8,10,14,4,4,13,5,10,16],
    [8,10,14,4,4,13,5,10,17],
    [8,10,14,4,4,13,5,13,0]]

private theorem longThirteen31Targets76_check :
    inverseCheck phase30Config longThirteen31Targets76 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets77 : List (List Nat) := [[8,10,14,4,4,13,5,13,4],
    [8,10,14,4,4,13,5,13,5],
    [8,10,14,4,4,13,5,15,1],
    [8,10,14,4,4,13,5,15,2],
    [8,10,14,4,4,13,5,15,3],
    [8,10,14,4,4,13,5,15,6],
    [8,10,14,4,4,13,5,15,7],
    [8,10,14,4,4,13,5,17,9],
    [8,10,14,4,4,13,5,17,10],
    [8,10,14,4,4,13,5,17,14],
    [8,10,14,4,4,13,5,17,15],
    [8,10,14,9,4,0,14,0,4]]

private theorem longThirteen31Targets77_check :
    inverseCheck phase30Config longThirteen31Targets77 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets78 : List (List Nat) := [[8,10,14,9,4,0,14,0,9],
    [8,10,14,9,4,0,18,10,4],
    [8,10,14,9,4,0,18,10,8],
    [8,10,14,9,4,0,18,10,9],
    [8,10,14,9,4,0,18,14,18],
    [8,10,14,9,4,2,3,13,0],
    [8,10,14,9,4,2,3,13,1],
    [8,10,14,9,4,2,3,13,5],
    [8,10,14,9,4,2,3,17,9],
    [8,10,14,9,4,2,3,17,10],
    [8,10,14,9,4,2,3,17,11],
    [8,10,14,9,4,2,3,17,14]]

private theorem longThirteen31Targets78_check :
    inverseCheck phase30Config longThirteen31Targets78 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets79 : List (List Nat) := [[8,10,14,9,4,2,3,17,15],
    [8,10,14,9,4,2,8,3,0],
    [8,10,14,9,4,2,8,3,1],
    [8,10,14,9,4,2,8,3,5],
    [8,10,14,9,4,2,8,3,6],
    [8,10,14,9,4,2,8,7,9],
    [8,10,14,9,4,2,8,7,10],
    [8,10,14,9,4,2,8,7,11],
    [8,10,14,9,4,2,8,7,14],
    [8,10,14,9,4,2,8,7,15],
    [8,10,14,9,4,2,8,7,16],
    [8,10,14,9,4,3,0,1,11]]

private theorem longThirteen31Targets79_check :
    inverseCheck phase30Config longThirteen31Targets79 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets80 : List (List Nat) := [[8,10,14,9,4,3,0,1,15],
    [8,10,14,9,4,3,0,3,11],
    [8,10,14,9,4,3,0,3,12],
    [8,10,14,9,4,3,0,3,13],
    [8,10,14,9,4,3,0,3,14],
    [8,10,14,9,4,3,0,3,15],
    [8,10,14,9,4,3,0,3,16],
    [8,10,14,9,4,3,0,3,18],
    [8,10,14,9,4,3,0,6,1],
    [8,10,14,9,4,3,0,6,5],
    [8,10,14,9,4,3,0,8,1],
    [8,10,14,9,4,3,0,8,2]]

private theorem longThirteen31Targets80_check :
    inverseCheck phase30Config longThirteen31Targets80 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets81 : List (List Nat) := [[8,10,14,9,4,3,0,8,3],
    [8,10,14,9,4,3,0,8,4],
    [8,10,14,9,4,3,0,8,5],
    [8,10,14,9,4,3,0,8,6],
    [8,10,14,9,4,3,0,8,8],
    [8,10,14,9,4,3,1,10,11],
    [8,10,14,9,4,3,1,10,12],
    [8,10,14,9,4,3,1,10,13],
    [8,10,14,9,4,3,1,10,16],
    [8,10,14,9,4,3,1,10,17],
    [8,10,14,9,4,3,1,13,0],
    [8,10,14,9,4,3,1,13,4]]

private theorem longThirteen31Targets81_check :
    inverseCheck phase30Config longThirteen31Targets81 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets82 : List (List Nat) := [[8,10,14,9,4,3,1,13,5],
    [8,10,14,9,4,3,1,15,1],
    [8,10,14,9,4,3,1,15,2],
    [8,10,14,9,4,3,1,15,3],
    [8,10,14,9,4,3,1,15,6],
    [8,10,14,9,4,3,1,15,7],
    [8,10,14,9,4,3,1,17,9],
    [8,10,14,9,4,3,1,17,10],
    [8,10,14,9,4,3,1,17,14],
    [8,10,14,9,4,3,1,17,15],
    [8,10,14,9,4,3,6,0,12],
    [8,10,14,9,4,3,6,0,13]]

private theorem longThirteen31Targets82_check :
    inverseCheck phase30Config longThirteen31Targets82 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets83 : List (List Nat) := [[8,10,14,9,4,3,6,0,16],
    [8,10,14,9,4,3,6,0,17],
    [8,10,14,9,4,3,6,0,18],
    [8,10,14,9,4,3,6,3,0],
    [8,10,14,9,4,3,6,3,1],
    [8,10,14,9,4,3,6,3,5],
    [8,10,14,9,4,3,6,5,2],
    [8,10,14,9,4,3,6,5,3],
    [8,10,14,9,4,3,6,5,6],
    [8,10,14,9,4,3,6,5,7],
    [8,10,14,9,4,3,6,5,8],
    [8,10,14,9,4,3,6,7,9]]

private theorem longThirteen31Targets83_check :
    inverseCheck phase30Config longThirteen31Targets83 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets84 : List (List Nat) := [[8,10,14,9,4,3,6,7,10],
    [8,10,14,9,4,3,6,7,11],
    [8,10,14,9,4,3,6,7,14],
    [8,10,14,9,4,3,6,7,15],
    [8,10,14,9,9,0,4,0,9],
    [8,10,14,9,9,0,4,0,14],
    [8,10,14,9,9,0,4,5,9],
    [8,10,14,9,9,0,8,10,14],
    [8,10,14,9,9,0,8,10,18],
    [8,10,14,9,9,0,8,15,8],
    [8,10,14,9,9,1,13,12,9],
    [8,10,14,9,9,1,13,12,10]]

private theorem longThirteen31Targets84_check :
    inverseCheck phase30Config longThirteen31Targets84 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets85 : List (List Nat) := [[8,10,14,9,9,1,13,12,11],
    [8,10,14,9,9,1,13,12,15],
    [8,10,14,9,9,1,13,17,0],
    [8,10,14,9,9,1,13,17,1],
    [8,10,14,9,9,1,13,17,4],
    [8,10,14,9,9,1,13,17,5],
    [8,10,14,9,9,1,13,17,9],
    [8,10,14,9,9,1,18,2,10],
    [8,10,14,9,9,1,18,2,11],
    [8,10,14,9,9,1,18,2,15],
    [8,10,14,9,9,1,18,2,16],
    [8,10,14,9,9,1,18,7,0]]

private theorem longThirteen31Targets85_check :
    inverseCheck phase30Config longThirteen31Targets85 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets86 : List (List Nat) := [[8,10,14,9,9,1,18,7,1],
    [8,10,14,9,9,1,18,7,4],
    [8,10,14,9,9,1,18,7,5],
    [8,10,14,9,9,1,18,7,6],
    [8,10,14,9,9,2,10,1,1],
    [8,10,14,9,9,2,10,1,5],
    [8,10,14,9,9,2,10,3,1],
    [8,10,14,9,9,2,10,3,2],
    [8,10,14,9,9,2,10,3,3],
    [8,10,14,9,9,2,10,3,4],
    [8,10,14,9,9,2,10,3,5],
    [8,10,14,9,9,2,10,3,6]]

private theorem longThirteen31Targets86_check :
    inverseCheck phase30Config longThirteen31Targets86 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets87 : List (List Nat) := [[8,10,14,9,9,2,10,3,8],
    [8,10,14,9,9,2,10,5,11],
    [8,10,14,9,9,2,10,5,15],
    [8,10,14,9,9,2,10,7,11],
    [8,10,14,9,9,2,10,7,12],
    [8,10,14,9,9,2,10,7,13],
    [8,10,14,9,9,2,10,7,14],
    [8,10,14,9,9,2,10,7,15],
    [8,10,14,9,9,2,10,7,16],
    [8,10,14,9,9,2,10,7,18],
    [8,10,14,9,9,2,11,10,1],
    [8,10,14,9,9,2,11,10,2]]

private theorem longThirteen31Targets87_check :
    inverseCheck phase30Config longThirteen31Targets87 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets88 : List (List Nat) := [[8,10,14,9,9,2,11,10,3],
    [8,10,14,9,9,2,11,10,6],
    [8,10,14,9,9,2,11,10,7],
    [8,10,14,9,9,2,11,12,9],
    [8,10,14,9,9,2,11,12,10],
    [8,10,14,9,9,2,11,12,14],
    [8,10,14,9,9,2,11,12,15],
    [8,10,14,9,9,2,11,14,11],
    [8,10,14,9,9,2,11,14,12],
    [8,10,14,9,9,2,11,14,13],
    [8,10,14,9,9,2,11,14,16],
    [8,10,14,9,9,2,11,14,17]]

private theorem longThirteen31Targets88_check :
    inverseCheck phase30Config longThirteen31Targets88 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets89 : List (List Nat) := [[8,10,14,9,9,2,11,17,0],
    [8,10,14,9,9,2,11,17,4],
    [8,10,14,9,9,2,11,17,5],
    [8,10,14,9,9,2,11,17,9],
    [8,10,14,9,9,2,16,0,2],
    [8,10,14,9,9,2,16,0,3],
    [8,10,14,9,9,2,16,0,6],
    [8,10,14,9,9,2,16,0,7],
    [8,10,14,9,9,2,16,0,8],
    [8,10,14,9,9,2,16,2,10],
    [8,10,14,9,9,2,16,2,11],
    [8,10,14,9,9,2,16,2,15]]

private theorem longThirteen31Targets89_check :
    inverseCheck phase30Config longThirteen31Targets89 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets90 : List (List Nat) := [[8,10,14,9,9,2,16,4,12],
    [8,10,14,9,9,2,16,4,13],
    [8,10,14,9,9,2,16,4,16],
    [8,10,14,9,9,2,16,4,17],
    [8,10,14,9,9,2,16,4,18],
    [8,10,14,9,9,2,16,7,0],
    [8,10,14,9,9,2,16,7,1],
    [8,10,14,9,9,2,16,7,4],
    [8,10,14,9,9,2,16,7,5],
    [8,10,18,12,6,4,11,0,0],
    [8,10,18,12,6,4,11,0,1],
    [8,10,18,12,6,4,11,0,2]]

private theorem longThirteen31Targets90_check :
    inverseCheck phase30Config longThirteen31Targets90 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets91 : List (List Nat) := [[8,10,18,12,6,4,11,0,4],
    [8,10,18,12,6,4,11,0,5],
    [8,10,18,12,6,4,11,0,6],
    [8,10,18,12,6,4,11,0,7],
    [8,10,18,12,6,4,11,0,8],
    [8,10,18,12,6,4,11,0,10],
    [8,10,18,12,6,4,11,0,15],
    [8,10,18,12,6,4,11,2,3],
    [8,10,18,12,6,4,11,2,8],
    [8,10,18,12,6,4,11,2,9],
    [8,10,18,12,6,4,11,2,12],
    [8,10,18,12,6,4,11,2,13]]

private theorem longThirteen31Targets91_check :
    inverseCheck phase30Config longThirteen31Targets91 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets92 : List (List Nat) := [[8,10,18,12,6,4,11,2,14],
    [8,10,18,12,6,4,11,2,17],
    [8,10,18,12,6,4,11,2,18],
    [8,10,18,12,6,4,11,4,10],
    [8,10,18,12,6,4,11,4,11],
    [8,10,18,12,6,4,11,4,12],
    [8,10,18,12,6,4,11,4,14],
    [8,10,18,12,6,4,11,4,15],
    [8,10,18,12,6,4,11,4,16],
    [8,10,18,12,6,4,11,4,17],
    [8,10,18,12,6,4,11,4,18],
    [8,10,18,12,6,4,11,5,0]]

private theorem longThirteen31Targets92_check :
    inverseCheck phase30Config longThirteen31Targets92 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets93 : List (List Nat) := [[8,10,18,12,6,4,11,5,4],
    [8,10,18,12,6,4,11,5,5],
    [8,10,18,12,6,4,11,6,13],
    [8,10,18,12,6,4,11,6,18],
    [8,10,18,12,6,4,11,7,2],
    [8,10,18,12,6,4,11,7,3],
    [8,10,18,12,6,4,11,7,7],
    [8,10,18,12,6,4,11,7,8],
    [8,10,18,12,6,4,13,3,0],
    [8,10,18,12,6,4,13,3,1],
    [8,10,18,12,6,4,13,3,5],
    [8,10,18,12,6,4,13,7,9]]

private theorem longThirteen31Targets93_check :
    inverseCheck phase30Config longThirteen31Targets93 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets94 : List (List Nat) := [[8,10,18,12,6,4,13,7,10],
    [8,10,18,12,6,4,13,7,11],
    [8,10,18,12,6,4,13,7,14],
    [8,10,18,12,6,4,13,7,15],
    [8,10,18,16,16,4,1,0,10],
    [8,10,18,16,16,4,1,0,11],
    [8,10,18,16,16,4,1,0,12],
    [8,10,18,16,16,4,1,0,14],
    [8,10,18,16,16,4,1,0,15],
    [8,10,18,16,16,4,1,0,16],
    [8,10,18,16,16,4,1,0,17],
    [8,10,18,16,16,4,1,0,18]]

private theorem longThirteen31Targets94_check :
    inverseCheck phase30Config longThirteen31Targets94 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets95 : List (List Nat) := [[8,10,18,16,16,4,1,1,0],
    [8,10,18,16,16,4,1,1,5],
    [8,10,18,16,16,4,1,2,13],
    [8,10,18,16,16,4,1,2,18],
    [8,10,18,16,16,4,1,3,2],
    [8,10,18,16,16,4,1,3,3],
    [8,10,18,16,16,4,1,3,4],
    [8,10,18,16,16,4,1,3,7],
    [8,10,18,16,16,4,1,3,8],
    [8,10,18,16,16,4,1,5,0],
    [8,10,18,16,16,4,1,5,1],
    [8,10,18,16,16,4,1,5,2]]

private theorem longThirteen31Targets95_check :
    inverseCheck phase30Config longThirteen31Targets95 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets96 : List (List Nat) := [[8,10,18,16,16,4,1,5,4],
    [8,10,18,16,16,4,1,5,5],
    [8,10,18,16,16,4,1,5,6],
    [8,10,18,16,16,4,1,5,7],
    [8,10,18,16,16,4,1,5,8],
    [8,10,18,16,16,4,1,5,9],
    [8,10,18,16,16,4,1,5,10],
    [8,10,18,16,16,4,1,5,14],
    [8,10,18,16,16,4,1,5,15],
    [8,10,18,16,16,4,1,7,3],
    [8,10,18,16,16,4,1,7,8],
    [8,10,18,16,16,4,1,7,12]]

private theorem longThirteen31Targets96_check :
    inverseCheck phase30Config longThirteen31Targets96 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets97 : List (List Nat) := [[8,10,18,16,16,4,1,7,13],
    [8,10,18,16,16,4,1,7,17],
    [8,10,18,16,16,4,1,7,18],
    [8,10,18,16,16,4,3,3,10],
    [8,10,18,16,16,4,3,3,11],
    [8,10,18,16,16,4,3,3,15],
    [8,10,18,16,16,4,3,8,0],
    [8,10,18,16,16,4,3,8,1],
    [8,10,18,16,16,4,3,8,4],
    [8,10,18,16,16,4,3,8,5],
    [8,10,18,16,16,9,0,10,10],
    [8,10,18,16,16,9,0,10,11]]

private theorem longThirteen31Targets97_check :
    inverseCheck phase30Config longThirteen31Targets97 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets98 : List (List Nat) := [[8,10,18,16,16,9,0,10,12],
    [8,10,18,16,16,9,0,10,13],
    [8,10,18,16,16,9,0,10,14],
    [8,10,18,16,16,9,0,10,15],
    [8,10,18,16,16,9,0,10,16],
    [8,10,18,16,16,9,0,10,18],
    [8,10,18,16,16,9,0,11,0],
    [8,10,18,16,16,9,0,11,4],
    [8,10,18,16,16,9,0,12,13],
    [8,10,18,16,16,9,0,12,17],
    [8,10,18,16,16,9,0,13,2],
    [8,10,18,16,16,9,0,13,3]]

private theorem longThirteen31Targets98_check :
    inverseCheck phase30Config longThirteen31Targets98 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets99 : List (List Nat) := [[8,10,18,16,16,9,0,13,4],
    [8,10,18,16,16,9,0,13,6],
    [8,10,18,16,16,9,0,13,7],
    [8,10,18,16,16,9,0,13,9],
    [8,10,18,16,16,9,0,15,0],
    [8,10,18,16,16,9,0,15,1],
    [8,10,18,16,16,9,0,15,2],
    [8,10,18,16,16,9,0,15,3],
    [8,10,18,16,16,9,0,15,4],
    [8,10,18,16,16,9,0,15,5],
    [8,10,18,16,16,9,0,15,6],
    [8,10,18,16,16,9,0,15,8]]

private theorem longThirteen31Targets99_check :
    inverseCheck phase30Config longThirteen31Targets99 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets100 : List (List Nat) := [[8,10,18,16,16,9,0,15,9],
    [8,10,18,16,16,9,0,15,10],
    [8,10,18,16,16,9,0,15,14],
    [8,10,18,16,16,9,0,17,3],
    [8,10,18,16,16,9,0,17,7],
    [8,10,18,16,16,9,0,17,12],
    [8,10,18,16,16,9,0,17,13],
    [8,10,18,16,16,9,0,17,16],
    [8,10,18,16,16,9,0,17,17],
    [8,10,18,16,16,9,2,13,10],
    [8,10,18,16,16,9,2,13,14],
    [8,10,18,16,16,9,2,13,15]]

private theorem longThirteen31Targets100_check :
    inverseCheck phase30Config longThirteen31Targets100 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets101 : List (List Nat) := [[8,10,18,16,16,9,2,18,0],
    [8,10,18,16,16,9,2,18,4],
    [8,10,18,16,16,9,2,18,5],
    [8,10,18,16,16,9,2,18,9],
    [8,10,18,18,18,10,3,10,14],
    [8,10,18,18,18,10,3,10,18],
    [8,10,18,18,18,10,3,15,8],
    [8,10,18,18,18,10,8,0,9],
    [8,10,18,18,18,10,8,0,14],
    [8,10,18,18,18,10,8,5,9],
    [8,10,18,18,18,11,13,2,10],
    [8,10,18,18,18,11,13,2,11]]

private theorem longThirteen31Targets101_check :
    inverseCheck phase30Config longThirteen31Targets101 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets102 : List (List Nat) := [[8,10,18,18,18,11,13,2,15],
    [8,10,18,18,18,11,13,2,16],
    [8,10,18,18,18,11,13,7,0],
    [8,10,18,18,18,11,13,7,1],
    [8,10,18,18,18,11,13,7,4],
    [8,10,18,18,18,11,13,7,5],
    [8,10,18,18,18,11,13,7,6],
    [8,10,18,18,18,11,17,12,9],
    [8,10,18,18,18,11,17,12,10],
    [8,10,18,18,18,11,17,12,11],
    [8,10,18,18,18,11,17,12,15],
    [8,10,18,18,18,11,17,17,0]]

private theorem longThirteen31Targets102_check :
    inverseCheck phase30Config longThirteen31Targets102 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets103 : List (List Nat) := [[8,10,18,18,18,11,17,17,1],
    [8,10,18,18,18,11,17,17,4],
    [8,10,18,18,18,11,17,17,5],
    [8,10,18,18,18,11,17,17,9],
    [8,10,18,18,18,12,9,11,0],
    [8,10,18,18,18,12,9,11,5],
    [8,10,18,18,18,12,9,13,0],
    [8,10,18,18,18,12,9,13,1],
    [8,10,18,18,18,12,9,13,3],
    [8,10,18,18,18,12,9,13,5],
    [8,10,18,18,18,12,9,13,6],
    [8,10,18,18,18,12,9,13,7]]

private theorem longThirteen31Targets103_check :
    inverseCheck phase30Config longThirteen31Targets103 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets104 : List (List Nat) := [[8,10,18,18,18,12,9,13,8],
    [8,10,18,18,18,12,9,15,10],
    [8,10,18,18,18,12,9,15,15],
    [8,10,18,18,18,12,9,17,10],
    [8,10,18,18,18,12,9,17,11],
    [8,10,18,18,18,12,9,17,13],
    [8,10,18,18,18,12,9,17,15],
    [8,10,18,18,18,12,9,17,16],
    [8,10,18,18,18,12,9,17,17],
    [8,10,18,18,18,12,9,17,18],
    [8,10,18,18,18,12,11,0,2],
    [8,10,18,18,18,12,11,0,3]]

private theorem longThirteen31Targets104_check :
    inverseCheck phase30Config longThirteen31Targets104 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets105 : List (List Nat) := [[8,10,18,18,18,12,11,0,6],
    [8,10,18,18,18,12,11,0,7],
    [8,10,18,18,18,12,11,0,8],
    [8,10,18,18,18,12,11,2,10],
    [8,10,18,18,18,12,11,2,11],
    [8,10,18,18,18,12,11,2,15],
    [8,10,18,18,18,12,11,4,12],
    [8,10,18,18,18,12,11,4,13],
    [8,10,18,18,18,12,11,4,16],
    [8,10,18,18,18,12,11,4,17],
    [8,10,18,18,18,12,11,4,18],
    [8,10,18,18,18,12,11,7,0]]

private theorem longThirteen31Targets105_check :
    inverseCheck phase30Config longThirteen31Targets105 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets106 : List (List Nat) := [[8,10,18,18,18,12,11,7,1],
    [8,10,18,18,18,12,11,7,4],
    [8,10,18,18,18,12,11,7,5],
    [8,10,18,18,18,12,15,10,1],
    [8,10,18,18,18,12,15,10,2],
    [8,10,18,18,18,12,15,10,3],
    [8,10,18,18,18,12,15,10,6],
    [8,10,18,18,18,12,15,10,7],
    [8,10,18,18,18,12,15,12,9],
    [8,10,18,18,18,12,15,12,10],
    [8,10,18,18,18,12,15,12,14],
    [8,10,18,18,18,12,15,12,15]]

private theorem longThirteen31Targets106_check :
    inverseCheck phase30Config longThirteen31Targets106 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets107 : List (List Nat) := [[8,10,18,18,18,12,15,14,11],
    [8,10,18,18,18,12,15,14,12],
    [8,10,18,18,18,12,15,14,13],
    [8,10,18,18,18,12,15,14,16],
    [8,10,18,18,18,12,15,14,17],
    [8,10,18,18,18,12,15,17,0],
    [8,10,18,18,18,12,15,17,4],
    [8,10,18,18,18,12,15,17,5],
    [8,10,18,18,18,12,15,17,9],
    [8,10,18,18,18,14,13,10,4],
    [8,10,18,18,18,14,13,10,8],
    [8,10,18,18,18,14,13,10,9]]

private theorem longThirteen31Targets107_check :
    inverseCheck phase30Config longThirteen31Targets107 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets108 : List (List Nat) := [[8,10,18,18,18,14,13,14,18],
    [8,10,18,18,18,14,18,0,4],
    [8,10,18,18,18,14,18,0,9],
    [8,10,18,18,18,16,3,3,0],
    [8,10,18,18,18,16,3,3,1],
    [8,10,18,18,18,16,3,3,5],
    [8,10,18,18,18,16,3,3,6],
    [8,10,18,18,18,16,3,7,9],
    [8,10,18,18,18,16,3,7,10],
    [8,10,18,18,18,16,3,7,11],
    [8,10,18,18,18,16,3,7,14],
    [8,10,18,18,18,16,3,7,15]]

private theorem longThirteen31Targets108_check :
    inverseCheck phase30Config longThirteen31Targets108 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets109 : List (List Nat) := [[8,10,18,18,18,16,3,7,16],
    [8,10,18,18,18,16,7,13,0],
    [8,10,18,18,18,16,7,13,1],
    [8,10,18,18,18,16,7,13,5],
    [8,10,18,18,18,16,7,17,9],
    [8,10,18,18,18,16,7,17,10],
    [8,10,18,18,18,16,7,17,11],
    [8,10,18,18,18,16,7,17,14],
    [8,10,18,18,18,16,7,17,15],
    [8,10,18,18,18,17,1,0,12],
    [8,10,18,18,18,17,1,0,13],
    [8,10,18,18,18,17,1,0,16]]

private theorem longThirteen31Targets109_check :
    inverseCheck phase30Config longThirteen31Targets109 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets110 : List (List Nat) := [[8,10,18,18,18,17,1,0,17],
    [8,10,18,18,18,17,1,0,18],
    [8,10,18,18,18,17,1,3,0],
    [8,10,18,18,18,17,1,3,1],
    [8,10,18,18,18,17,1,3,5],
    [8,10,18,18,18,17,1,5,2],
    [8,10,18,18,18,17,1,5,3],
    [8,10,18,18,18,17,1,5,6],
    [8,10,18,18,18,17,1,5,7],
    [8,10,18,18,18,17,1,5,8],
    [8,10,18,18,18,17,1,7,9],
    [8,10,18,18,18,17,1,7,10]]

private theorem longThirteen31Targets110_check :
    inverseCheck phase30Config longThirteen31Targets110 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets111 : List (List Nat) := [[8,10,18,18,18,17,1,7,11],
    [8,10,18,18,18,17,1,7,14],
    [8,10,18,18,18,17,1,7,15],
    [8,10,18,18,18,17,4,6,1],
    [8,10,18,18,18,17,4,6,5],
    [8,10,18,18,18,17,4,8,1],
    [8,10,18,18,18,17,4,8,2],
    [8,10,18,18,18,17,4,8,3],
    [8,10,18,18,18,17,4,8,4],
    [8,10,18,18,18,17,4,8,5],
    [8,10,18,18,18,17,4,8,6],
    [8,10,18,18,18,17,4,8,8]]

private theorem longThirteen31Targets111_check :
    inverseCheck phase30Config longThirteen31Targets111 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets112 : List (List Nat) := [[8,10,18,18,18,17,5,10,11],
    [8,10,18,18,18,17,5,10,12],
    [8,10,18,18,18,17,5,10,13],
    [8,10,18,18,18,17,5,10,16],
    [8,10,18,18,18,17,5,10,17],
    [8,10,18,18,18,17,5,13,0],
    [8,10,18,18,18,17,5,13,4],
    [8,10,18,18,18,17,5,13,5],
    [8,10,18,18,18,17,5,15,1],
    [8,10,18,18,18,17,5,15,2],
    [8,10,18,18,18,17,5,15,3],
    [8,10,18,18,18,17,5,15,6]]

private theorem longThirteen31Targets112_check :
    inverseCheck phase30Config longThirteen31Targets112 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets113 : List (List Nat) := [[8,10,18,18,18,17,5,15,7],
    [8,10,18,18,18,17,5,17,9],
    [8,10,18,18,18,17,5,17,10],
    [8,10,18,18,18,17,5,17,14],
    [8,10,18,18,18,17,5,17,15],
    [8,10,18,18,18,17,9,5,11],
    [8,10,18,18,18,17,9,5,15],
    [8,10,18,18,18,17,9,7,11],
    [8,10,18,18,18,17,9,7,12],
    [8,10,18,18,18,17,9,7,13],
    [8,10,18,18,18,17,9,7,14],
    [8,10,18,18,18,17,9,7,15]]

private theorem longThirteen31Targets113_check :
    inverseCheck phase30Config longThirteen31Targets113 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets114 : List (List Nat) := [[8,10,18,18,18,17,9,7,16],
    [8,10,18,18,18,17,9,7,18],
    [8,15,8,12,16,4,1,0,10],
    [8,15,8,12,16,4,1,0,11],
    [8,15,8,12,16,4,1,0,12],
    [8,15,8,12,16,4,1,0,14],
    [8,15,8,12,16,4,1,0,15],
    [8,15,8,12,16,4,1,0,16],
    [8,15,8,12,16,4,1,0,17],
    [8,15,8,12,16,4,1,0,18],
    [8,15,8,12,16,4,1,1,0],
    [8,15,8,12,16,4,1,1,5]]

private theorem longThirteen31Targets114_check :
    inverseCheck phase30Config longThirteen31Targets114 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets115 : List (List Nat) := [[8,15,8,12,16,4,1,2,13],
    [8,15,8,12,16,4,1,2,18],
    [8,15,8,12,16,4,1,3,2],
    [8,15,8,12,16,4,1,3,3],
    [8,15,8,12,16,4,1,3,4],
    [8,15,8,12,16,4,1,3,7],
    [8,15,8,12,16,4,1,3,8],
    [8,15,8,12,16,4,1,5,0],
    [8,15,8,12,16,4,1,5,1],
    [8,15,8,12,16,4,1,5,2],
    [8,15,8,12,16,4,1,5,4],
    [8,15,8,12,16,4,1,5,5]]

private theorem longThirteen31Targets115_check :
    inverseCheck phase30Config longThirteen31Targets115 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets116 : List (List Nat) := [[8,15,8,12,16,4,1,5,6],
    [8,15,8,12,16,4,1,5,7],
    [8,15,8,12,16,4,1,5,8],
    [8,15,8,12,16,4,1,5,9],
    [8,15,8,12,16,4,1,5,10],
    [8,15,8,12,16,4,1,5,14],
    [8,15,8,12,16,4,1,5,15],
    [8,15,8,12,16,4,1,7,3],
    [8,15,8,12,16,4,1,7,8],
    [8,15,8,12,16,4,1,7,12],
    [8,15,8,12,16,4,1,7,13],
    [8,15,8,12,16,4,1,7,17]]

private theorem longThirteen31Targets116_check :
    inverseCheck phase30Config longThirteen31Targets116 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets117 : List (List Nat) := [[8,15,8,12,16,4,1,7,18],
    [8,15,8,12,16,4,3,3,10],
    [8,15,8,12,16,4,3,3,11],
    [8,15,8,12,16,4,3,3,15],
    [8,15,8,12,16,4,3,8,0],
    [8,15,8,12,16,4,3,8,1],
    [8,15,8,12,16,4,3,8,4],
    [8,15,8,12,16,4,3,8,5],
    [8,15,8,12,16,9,0,10,10],
    [8,15,8,12,16,9,0,10,11],
    [8,15,8,12,16,9,0,10,12],
    [8,15,8,12,16,9,0,10,13]]

private theorem longThirteen31Targets117_check :
    inverseCheck phase30Config longThirteen31Targets117 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets118 : List (List Nat) := [[8,15,8,12,16,9,0,10,14],
    [8,15,8,12,16,9,0,10,15],
    [8,15,8,12,16,9,0,10,16],
    [8,15,8,12,16,9,0,10,18],
    [8,15,8,12,16,9,0,11,0],
    [8,15,8,12,16,9,0,11,4],
    [8,15,8,12,16,9,0,12,13],
    [8,15,8,12,16,9,0,12,17],
    [8,15,8,12,16,9,0,13,2],
    [8,15,8,12,16,9,0,13,3],
    [8,15,8,12,16,9,0,13,4],
    [8,15,8,12,16,9,0,13,6]]

private theorem longThirteen31Targets118_check :
    inverseCheck phase30Config longThirteen31Targets118 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets119 : List (List Nat) := [[8,15,8,12,16,9,0,13,7],
    [8,15,8,12,16,9,0,13,9],
    [8,15,8,12,16,9,0,15,0],
    [8,15,8,12,16,9,0,15,1],
    [8,15,8,12,16,9,0,15,2],
    [8,15,8,12,16,9,0,15,3],
    [8,15,8,12,16,9,0,15,4],
    [8,15,8,12,16,9,0,15,5],
    [8,15,8,12,16,9,0,15,6],
    [8,15,8,12,16,9,0,15,8],
    [8,15,8,12,16,9,0,15,9],
    [8,15,8,12,16,9,0,15,10]]

private theorem longThirteen31Targets119_check :
    inverseCheck phase30Config longThirteen31Targets119 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets120 : List (List Nat) := [[8,15,8,12,16,9,0,15,14],
    [8,15,8,12,16,9,0,17,3],
    [8,15,8,12,16,9,0,17,7],
    [8,15,8,12,16,9,0,17,12],
    [8,15,8,12,16,9,0,17,13],
    [8,15,8,12,16,9,0,17,16],
    [8,15,8,12,16,9,0,17,17],
    [8,15,8,12,16,9,2,13,10],
    [8,15,8,12,16,9,2,13,14],
    [8,15,8,12,16,9,2,13,15],
    [8,15,8,12,16,9,2,18,0],
    [8,15,8,12,16,9,2,18,4]]

private theorem longThirteen31Targets120_check :
    inverseCheck phase30Config longThirteen31Targets120 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets121 : List (List Nat) := [[8,15,8,12,16,9,2,18,5],
    [8,15,8,12,16,9,2,18,9],
    [8,15,8,17,6,4,11,0,0],
    [8,15,8,17,6,4,11,0,1],
    [8,15,8,17,6,4,11,0,2],
    [8,15,8,17,6,4,11,0,4],
    [8,15,8,17,6,4,11,0,5],
    [8,15,8,17,6,4,11,0,6],
    [8,15,8,17,6,4,11,0,7],
    [8,15,8,17,6,4,11,0,8],
    [8,15,8,17,6,4,11,0,10],
    [8,15,8,17,6,4,11,0,15]]

private theorem longThirteen31Targets121_check :
    inverseCheck phase30Config longThirteen31Targets121 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets122 : List (List Nat) := [[8,15,8,17,6,4,11,2,3],
    [8,15,8,17,6,4,11,2,8],
    [8,15,8,17,6,4,11,2,9],
    [8,15,8,17,6,4,11,2,12],
    [8,15,8,17,6,4,11,2,13],
    [8,15,8,17,6,4,11,2,14],
    [8,15,8,17,6,4,11,2,17],
    [8,15,8,17,6,4,11,2,18],
    [8,15,8,17,6,4,11,4,10],
    [8,15,8,17,6,4,11,4,11],
    [8,15,8,17,6,4,11,4,12],
    [8,15,8,17,6,4,11,4,14]]

private theorem longThirteen31Targets122_check :
    inverseCheck phase30Config longThirteen31Targets122 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets123 : List (List Nat) := [[8,15,8,17,6,4,11,4,15],
    [8,15,8,17,6,4,11,4,16],
    [8,15,8,17,6,4,11,4,17],
    [8,15,8,17,6,4,11,4,18],
    [8,15,8,17,6,4,11,5,0],
    [8,15,8,17,6,4,11,5,4],
    [8,15,8,17,6,4,11,5,5],
    [8,15,8,17,6,4,11,6,13],
    [8,15,8,17,6,4,11,6,18],
    [8,15,8,17,6,4,11,7,2],
    [8,15,8,17,6,4,11,7,3],
    [8,15,8,17,6,4,11,7,7]]

private theorem longThirteen31Targets123_check :
    inverseCheck phase30Config longThirteen31Targets123 longThirteenPhase29Trie=true := by decide

private def longThirteen31Targets124 : List (List Nat) := [[8,15,8,17,6,4,11,7,8],
    [8,15,8,17,6,4,13,3,0],
    [8,15,8,17,6,4,13,3,1],
    [8,15,8,17,6,4,13,3,5],
    [8,15,8,17,6,4,13,7,9],
    [8,15,8,17,6,4,13,7,10],
    [8,15,8,17,6,4,13,7,11],
    [8,15,8,17,6,4,13,7,14],
    [8,15,8,17,6,4,13,7,15]]

private theorem longThirteen31Targets124_check :
    inverseCheck phase30Config longThirteen31Targets124 longThirteenPhase29Trie=true := by decide

private def longThirteen31TargetsAll : List (List Nat) := ((((((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)))++(((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14))))++((((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)))++(((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30)))))++((((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)))++(((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45))))++((((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)))++(((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61))))))++(((((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)))++(((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76))))++((((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)))++(((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92)))))++(((((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)))++(((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108))))++((((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)))++(((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124)))))))

private theorem longThirteen31TargetsAll_eq :
    (trieWords 9 longThirteenPhase31Trie)=longThirteen31TargetsAll := by decide

theorem long_thirteen_phase30_certificate :
    inverseCheck phase30Config (trieWords 9 longThirteenPhase31Trie) longThirteenPhase29Trie=true := by
  rw [longThirteen31TargetsAll_eq]
  change inverseCheck phase30Config ((((((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)))++(((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14))))++((((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)))++(((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30)))))++((((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)))++(((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45))))++((((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)))++(((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61))))))++(((((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)))++(((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76))))++((((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)))++(((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92)))))++(((((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)))++(((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108))))++((((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)))++(((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124))))))) longThirteenPhase29Trie=true
  exact (inverse_check_append phase30Config (((((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)))++(((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14))))++((((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)))++(((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30)))))++((((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)))++(((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45))))++((((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)))++(((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61)))))) (((((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)))++(((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76))))++((((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)))++(((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92)))))++(((((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)))++(((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108))))++((((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)))++(((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124)))))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)))++(((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14))))++((((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)))++(((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30))))) ((((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)))++(((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45))))++((((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)))++(((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61))))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)))++(((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14)))) ((((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)))++(((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30)))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2))++((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6))) (((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10))++((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets0++(longThirteen31Targets1++longThirteen31Targets2)) ((longThirteen31Targets3++longThirteen31Targets4)++(longThirteen31Targets5++longThirteen31Targets6)) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets0 (longThirteen31Targets1++longThirteen31Targets2) longThirteenPhase29Trie
      longThirteen31Targets0_check (inverse_check_append phase30Config longThirteen31Targets1 longThirteen31Targets2 longThirteenPhase29Trie
      longThirteen31Targets1_check longThirteen31Targets2_check)) (inverse_check_append phase30Config (longThirteen31Targets3++longThirteen31Targets4) (longThirteen31Targets5++longThirteen31Targets6) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets3 longThirteen31Targets4 longThirteenPhase29Trie
      longThirteen31Targets3_check longThirteen31Targets4_check) (inverse_check_append phase30Config longThirteen31Targets5 longThirteen31Targets6 longThirteenPhase29Trie
      longThirteen31Targets5_check longThirteen31Targets6_check))) (inverse_check_append phase30Config ((longThirteen31Targets7++longThirteen31Targets8)++(longThirteen31Targets9++longThirteen31Targets10)) ((longThirteen31Targets11++longThirteen31Targets12)++(longThirteen31Targets13++longThirteen31Targets14)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets7++longThirteen31Targets8) (longThirteen31Targets9++longThirteen31Targets10) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets7 longThirteen31Targets8 longThirteenPhase29Trie
      longThirteen31Targets7_check longThirteen31Targets8_check) (inverse_check_append phase30Config longThirteen31Targets9 longThirteen31Targets10 longThirteenPhase29Trie
      longThirteen31Targets9_check longThirteen31Targets10_check)) (inverse_check_append phase30Config (longThirteen31Targets11++longThirteen31Targets12) (longThirteen31Targets13++longThirteen31Targets14) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets11 longThirteen31Targets12 longThirteenPhase29Trie
      longThirteen31Targets11_check longThirteen31Targets12_check) (inverse_check_append phase30Config longThirteen31Targets13 longThirteen31Targets14 longThirteenPhase29Trie
      longThirteen31Targets13_check longThirteen31Targets14_check)))) (inverse_check_append phase30Config (((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18))++((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22))) (((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26))++((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets15++longThirteen31Targets16)++(longThirteen31Targets17++longThirteen31Targets18)) ((longThirteen31Targets19++longThirteen31Targets20)++(longThirteen31Targets21++longThirteen31Targets22)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets15++longThirteen31Targets16) (longThirteen31Targets17++longThirteen31Targets18) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets15 longThirteen31Targets16 longThirteenPhase29Trie
      longThirteen31Targets15_check longThirteen31Targets16_check) (inverse_check_append phase30Config longThirteen31Targets17 longThirteen31Targets18 longThirteenPhase29Trie
      longThirteen31Targets17_check longThirteen31Targets18_check)) (inverse_check_append phase30Config (longThirteen31Targets19++longThirteen31Targets20) (longThirteen31Targets21++longThirteen31Targets22) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets19 longThirteen31Targets20 longThirteenPhase29Trie
      longThirteen31Targets19_check longThirteen31Targets20_check) (inverse_check_append phase30Config longThirteen31Targets21 longThirteen31Targets22 longThirteenPhase29Trie
      longThirteen31Targets21_check longThirteen31Targets22_check))) (inverse_check_append phase30Config ((longThirteen31Targets23++longThirteen31Targets24)++(longThirteen31Targets25++longThirteen31Targets26)) ((longThirteen31Targets27++longThirteen31Targets28)++(longThirteen31Targets29++longThirteen31Targets30)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets23++longThirteen31Targets24) (longThirteen31Targets25++longThirteen31Targets26) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets23 longThirteen31Targets24 longThirteenPhase29Trie
      longThirteen31Targets23_check longThirteen31Targets24_check) (inverse_check_append phase30Config longThirteen31Targets25 longThirteen31Targets26 longThirteenPhase29Trie
      longThirteen31Targets25_check longThirteen31Targets26_check)) (inverse_check_append phase30Config (longThirteen31Targets27++longThirteen31Targets28) (longThirteen31Targets29++longThirteen31Targets30) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets27 longThirteen31Targets28 longThirteenPhase29Trie
      longThirteen31Targets27_check longThirteen31Targets28_check) (inverse_check_append phase30Config longThirteen31Targets29 longThirteen31Targets30 longThirteenPhase29Trie
      longThirteen31Targets29_check longThirteen31Targets30_check))))) (inverse_check_append phase30Config (((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)))++(((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45)))) ((((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)))++(((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61)))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33))++((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37))) (((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41))++((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets31++(longThirteen31Targets32++longThirteen31Targets33)) ((longThirteen31Targets34++longThirteen31Targets35)++(longThirteen31Targets36++longThirteen31Targets37)) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets31 (longThirteen31Targets32++longThirteen31Targets33) longThirteenPhase29Trie
      longThirteen31Targets31_check (inverse_check_append phase30Config longThirteen31Targets32 longThirteen31Targets33 longThirteenPhase29Trie
      longThirteen31Targets32_check longThirteen31Targets33_check)) (inverse_check_append phase30Config (longThirteen31Targets34++longThirteen31Targets35) (longThirteen31Targets36++longThirteen31Targets37) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets34 longThirteen31Targets35 longThirteenPhase29Trie
      longThirteen31Targets34_check longThirteen31Targets35_check) (inverse_check_append phase30Config longThirteen31Targets36 longThirteen31Targets37 longThirteenPhase29Trie
      longThirteen31Targets36_check longThirteen31Targets37_check))) (inverse_check_append phase30Config ((longThirteen31Targets38++longThirteen31Targets39)++(longThirteen31Targets40++longThirteen31Targets41)) ((longThirteen31Targets42++longThirteen31Targets43)++(longThirteen31Targets44++longThirteen31Targets45)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets38++longThirteen31Targets39) (longThirteen31Targets40++longThirteen31Targets41) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets38 longThirteen31Targets39 longThirteenPhase29Trie
      longThirteen31Targets38_check longThirteen31Targets39_check) (inverse_check_append phase30Config longThirteen31Targets40 longThirteen31Targets41 longThirteenPhase29Trie
      longThirteen31Targets40_check longThirteen31Targets41_check)) (inverse_check_append phase30Config (longThirteen31Targets42++longThirteen31Targets43) (longThirteen31Targets44++longThirteen31Targets45) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets42 longThirteen31Targets43 longThirteenPhase29Trie
      longThirteen31Targets42_check longThirteen31Targets43_check) (inverse_check_append phase30Config longThirteen31Targets44 longThirteen31Targets45 longThirteenPhase29Trie
      longThirteen31Targets44_check longThirteen31Targets45_check)))) (inverse_check_append phase30Config (((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49))++((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53))) (((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57))++((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets46++longThirteen31Targets47)++(longThirteen31Targets48++longThirteen31Targets49)) ((longThirteen31Targets50++longThirteen31Targets51)++(longThirteen31Targets52++longThirteen31Targets53)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets46++longThirteen31Targets47) (longThirteen31Targets48++longThirteen31Targets49) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets46 longThirteen31Targets47 longThirteenPhase29Trie
      longThirteen31Targets46_check longThirteen31Targets47_check) (inverse_check_append phase30Config longThirteen31Targets48 longThirteen31Targets49 longThirteenPhase29Trie
      longThirteen31Targets48_check longThirteen31Targets49_check)) (inverse_check_append phase30Config (longThirteen31Targets50++longThirteen31Targets51) (longThirteen31Targets52++longThirteen31Targets53) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets50 longThirteen31Targets51 longThirteenPhase29Trie
      longThirteen31Targets50_check longThirteen31Targets51_check) (inverse_check_append phase30Config longThirteen31Targets52 longThirteen31Targets53 longThirteenPhase29Trie
      longThirteen31Targets52_check longThirteen31Targets53_check))) (inverse_check_append phase30Config ((longThirteen31Targets54++longThirteen31Targets55)++(longThirteen31Targets56++longThirteen31Targets57)) ((longThirteen31Targets58++longThirteen31Targets59)++(longThirteen31Targets60++longThirteen31Targets61)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets54++longThirteen31Targets55) (longThirteen31Targets56++longThirteen31Targets57) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets54 longThirteen31Targets55 longThirteenPhase29Trie
      longThirteen31Targets54_check longThirteen31Targets55_check) (inverse_check_append phase30Config longThirteen31Targets56 longThirteen31Targets57 longThirteenPhase29Trie
      longThirteen31Targets56_check longThirteen31Targets57_check)) (inverse_check_append phase30Config (longThirteen31Targets58++longThirteen31Targets59) (longThirteen31Targets60++longThirteen31Targets61) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets58 longThirteen31Targets59 longThirteenPhase29Trie
      longThirteen31Targets58_check longThirteen31Targets59_check) (inverse_check_append phase30Config longThirteen31Targets60 longThirteen31Targets61 longThirteenPhase29Trie
      longThirteen31Targets60_check longThirteen31Targets61_check)))))) (inverse_check_append phase30Config ((((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)))++(((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76))))++((((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)))++(((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92))))) (((((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)))++(((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108))))++((((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)))++(((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124))))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)))++(((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76)))) ((((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)))++(((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92)))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64))++((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68))) (((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72))++((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets62++(longThirteen31Targets63++longThirteen31Targets64)) ((longThirteen31Targets65++longThirteen31Targets66)++(longThirteen31Targets67++longThirteen31Targets68)) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets62 (longThirteen31Targets63++longThirteen31Targets64) longThirteenPhase29Trie
      longThirteen31Targets62_check (inverse_check_append phase30Config longThirteen31Targets63 longThirteen31Targets64 longThirteenPhase29Trie
      longThirteen31Targets63_check longThirteen31Targets64_check)) (inverse_check_append phase30Config (longThirteen31Targets65++longThirteen31Targets66) (longThirteen31Targets67++longThirteen31Targets68) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets65 longThirteen31Targets66 longThirteenPhase29Trie
      longThirteen31Targets65_check longThirteen31Targets66_check) (inverse_check_append phase30Config longThirteen31Targets67 longThirteen31Targets68 longThirteenPhase29Trie
      longThirteen31Targets67_check longThirteen31Targets68_check))) (inverse_check_append phase30Config ((longThirteen31Targets69++longThirteen31Targets70)++(longThirteen31Targets71++longThirteen31Targets72)) ((longThirteen31Targets73++longThirteen31Targets74)++(longThirteen31Targets75++longThirteen31Targets76)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets69++longThirteen31Targets70) (longThirteen31Targets71++longThirteen31Targets72) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets69 longThirteen31Targets70 longThirteenPhase29Trie
      longThirteen31Targets69_check longThirteen31Targets70_check) (inverse_check_append phase30Config longThirteen31Targets71 longThirteen31Targets72 longThirteenPhase29Trie
      longThirteen31Targets71_check longThirteen31Targets72_check)) (inverse_check_append phase30Config (longThirteen31Targets73++longThirteen31Targets74) (longThirteen31Targets75++longThirteen31Targets76) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets73 longThirteen31Targets74 longThirteenPhase29Trie
      longThirteen31Targets73_check longThirteen31Targets74_check) (inverse_check_append phase30Config longThirteen31Targets75 longThirteen31Targets76 longThirteenPhase29Trie
      longThirteen31Targets75_check longThirteen31Targets76_check)))) (inverse_check_append phase30Config (((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80))++((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84))) (((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88))++((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets77++longThirteen31Targets78)++(longThirteen31Targets79++longThirteen31Targets80)) ((longThirteen31Targets81++longThirteen31Targets82)++(longThirteen31Targets83++longThirteen31Targets84)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets77++longThirteen31Targets78) (longThirteen31Targets79++longThirteen31Targets80) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets77 longThirteen31Targets78 longThirteenPhase29Trie
      longThirteen31Targets77_check longThirteen31Targets78_check) (inverse_check_append phase30Config longThirteen31Targets79 longThirteen31Targets80 longThirteenPhase29Trie
      longThirteen31Targets79_check longThirteen31Targets80_check)) (inverse_check_append phase30Config (longThirteen31Targets81++longThirteen31Targets82) (longThirteen31Targets83++longThirteen31Targets84) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets81 longThirteen31Targets82 longThirteenPhase29Trie
      longThirteen31Targets81_check longThirteen31Targets82_check) (inverse_check_append phase30Config longThirteen31Targets83 longThirteen31Targets84 longThirteenPhase29Trie
      longThirteen31Targets83_check longThirteen31Targets84_check))) (inverse_check_append phase30Config ((longThirteen31Targets85++longThirteen31Targets86)++(longThirteen31Targets87++longThirteen31Targets88)) ((longThirteen31Targets89++longThirteen31Targets90)++(longThirteen31Targets91++longThirteen31Targets92)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets85++longThirteen31Targets86) (longThirteen31Targets87++longThirteen31Targets88) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets85 longThirteen31Targets86 longThirteenPhase29Trie
      longThirteen31Targets85_check longThirteen31Targets86_check) (inverse_check_append phase30Config longThirteen31Targets87 longThirteen31Targets88 longThirteenPhase29Trie
      longThirteen31Targets87_check longThirteen31Targets88_check)) (inverse_check_append phase30Config (longThirteen31Targets89++longThirteen31Targets90) (longThirteen31Targets91++longThirteen31Targets92) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets89 longThirteen31Targets90 longThirteenPhase29Trie
      longThirteen31Targets89_check longThirteen31Targets90_check) (inverse_check_append phase30Config longThirteen31Targets91 longThirteen31Targets92 longThirteenPhase29Trie
      longThirteen31Targets91_check longThirteen31Targets92_check))))) (inverse_check_append phase30Config ((((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)))++(((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108)))) ((((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)))++(((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124)))) longThirteenPhase29Trie
      (inverse_check_append phase30Config (((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96))++((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100))) (((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104))++((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets93++longThirteen31Targets94)++(longThirteen31Targets95++longThirteen31Targets96)) ((longThirteen31Targets97++longThirteen31Targets98)++(longThirteen31Targets99++longThirteen31Targets100)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets93++longThirteen31Targets94) (longThirteen31Targets95++longThirteen31Targets96) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets93 longThirteen31Targets94 longThirteenPhase29Trie
      longThirteen31Targets93_check longThirteen31Targets94_check) (inverse_check_append phase30Config longThirteen31Targets95 longThirteen31Targets96 longThirteenPhase29Trie
      longThirteen31Targets95_check longThirteen31Targets96_check)) (inverse_check_append phase30Config (longThirteen31Targets97++longThirteen31Targets98) (longThirteen31Targets99++longThirteen31Targets100) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets97 longThirteen31Targets98 longThirteenPhase29Trie
      longThirteen31Targets97_check longThirteen31Targets98_check) (inverse_check_append phase30Config longThirteen31Targets99 longThirteen31Targets100 longThirteenPhase29Trie
      longThirteen31Targets99_check longThirteen31Targets100_check))) (inverse_check_append phase30Config ((longThirteen31Targets101++longThirteen31Targets102)++(longThirteen31Targets103++longThirteen31Targets104)) ((longThirteen31Targets105++longThirteen31Targets106)++(longThirteen31Targets107++longThirteen31Targets108)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets101++longThirteen31Targets102) (longThirteen31Targets103++longThirteen31Targets104) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets101 longThirteen31Targets102 longThirteenPhase29Trie
      longThirteen31Targets101_check longThirteen31Targets102_check) (inverse_check_append phase30Config longThirteen31Targets103 longThirteen31Targets104 longThirteenPhase29Trie
      longThirteen31Targets103_check longThirteen31Targets104_check)) (inverse_check_append phase30Config (longThirteen31Targets105++longThirteen31Targets106) (longThirteen31Targets107++longThirteen31Targets108) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets105 longThirteen31Targets106 longThirteenPhase29Trie
      longThirteen31Targets105_check longThirteen31Targets106_check) (inverse_check_append phase30Config longThirteen31Targets107 longThirteen31Targets108 longThirteenPhase29Trie
      longThirteen31Targets107_check longThirteen31Targets108_check)))) (inverse_check_append phase30Config (((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112))++((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116))) (((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120))++((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124))) longThirteenPhase29Trie
      (inverse_check_append phase30Config ((longThirteen31Targets109++longThirteen31Targets110)++(longThirteen31Targets111++longThirteen31Targets112)) ((longThirteen31Targets113++longThirteen31Targets114)++(longThirteen31Targets115++longThirteen31Targets116)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets109++longThirteen31Targets110) (longThirteen31Targets111++longThirteen31Targets112) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets109 longThirteen31Targets110 longThirteenPhase29Trie
      longThirteen31Targets109_check longThirteen31Targets110_check) (inverse_check_append phase30Config longThirteen31Targets111 longThirteen31Targets112 longThirteenPhase29Trie
      longThirteen31Targets111_check longThirteen31Targets112_check)) (inverse_check_append phase30Config (longThirteen31Targets113++longThirteen31Targets114) (longThirteen31Targets115++longThirteen31Targets116) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets113 longThirteen31Targets114 longThirteenPhase29Trie
      longThirteen31Targets113_check longThirteen31Targets114_check) (inverse_check_append phase30Config longThirteen31Targets115 longThirteen31Targets116 longThirteenPhase29Trie
      longThirteen31Targets115_check longThirteen31Targets116_check))) (inverse_check_append phase30Config ((longThirteen31Targets117++longThirteen31Targets118)++(longThirteen31Targets119++longThirteen31Targets120)) ((longThirteen31Targets121++longThirteen31Targets122)++(longThirteen31Targets123++longThirteen31Targets124)) longThirteenPhase29Trie
      (inverse_check_append phase30Config (longThirteen31Targets117++longThirteen31Targets118) (longThirteen31Targets119++longThirteen31Targets120) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets117 longThirteen31Targets118 longThirteenPhase29Trie
      longThirteen31Targets117_check longThirteen31Targets118_check) (inverse_check_append phase30Config longThirteen31Targets119 longThirteen31Targets120 longThirteenPhase29Trie
      longThirteen31Targets119_check longThirteen31Targets120_check)) (inverse_check_append phase30Config (longThirteen31Targets121++longThirteen31Targets122) (longThirteen31Targets123++longThirteen31Targets124) longThirteenPhase29Trie
      (inverse_check_append phase30Config longThirteen31Targets121 longThirteen31Targets122 longThirteenPhase29Trie
      longThirteen31Targets121_check longThirteen31Targets122_check) (inverse_check_append phase30Config longThirteen31Targets123 longThirteen31Targets124 longThirteenPhase29Trie
      longThirteen31Targets123_check longThirteen31Targets124_check)))))))

#print axioms long_thirteen_phase30_certificate


end UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenTables
