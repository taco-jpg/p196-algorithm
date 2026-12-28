import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirtyEightTenThirteenPhaseTwentyEightTables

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


def tenThirteenPhase26Config : PrefixConfig :=
  ⟨0,0,0,0,true,[[4],[5],[6],[7],[8],[9]],[1],[]⟩

def tenThirteenPhase24Config : PrefixConfig :=
  ⟨1,0,0,1,false,[[]],[0,1],[]⟩

def tenThirteenPhase22Config : PrefixConfig :=
  ⟨0,0,0,4,false,[[3],[7]],[0,1],[10]⟩

def longThirteenPhase25Trie : DigitTrie := .node false [(5, .node false [(9, .node false [(10, .node false [(11, .node false [(10, .node false [(9, .node false [(14, .node false [(0, .node true [])]),(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(12, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])]),(16, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])])]),(15, .node false [(2, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])]),(4, .node false [(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(6, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(9, .node false [(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])])])])]),(16, .node false [(0, .node false [(10, .node false [(4, .node false [(0, .node true []),(1, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(9, .node false [(0, .node true [])])]),(12, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])]),(17, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])])]),(5, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])])])]),(12, .node false [(14, .node false [(5, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])]),(7, .node false [(3, .node false [(4, .node false [(18, .node true [])])])])])])]),(12, .node false [(0, .node false [(4, .node false [(15, .node false [(9, .node false [(14, .node false [(0, .node true [])]),(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(12, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])]),(14, .node false [(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])])]),(16, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])])]),(17, .node false [(12, .node false [(14, .node false [(8, .node true [])])])])])])]),(14, .node false [(10, .node false [(1, .node false [(11, .node false [(2, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])]),(6, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])])]),(15, .node false [(9, .node false [(14, .node false [(0, .node true [])]),(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(12, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])]),(14, .node false [(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])])]),(16, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])])])]),(6, .node false [(1, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])]),(5, .node false [(10, .node false [(4, .node false [(0, .node true []),(1, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(9, .node false [(0, .node true [])])]),(12, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])]),(14, .node false [(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(17, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])])])])]),(12, .node false [(4, .node false [(5, .node false [(10, .node false [(4, .node false [(0, .node true []),(1, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(9, .node false [(0, .node true [])])]),(12, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])]),(14, .node false [(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(17, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])])]),(7, .node false [(13, .node false [(4, .node false [(8, .node true [])]),(9, .node false [(8, .node true [])])])])]),(9, .node false [(5, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])]),(7, .node false [(3, .node false [(4, .node false [(18, .node true [])])])])])])]),(16, .node false [(10, .node false [(4, .node false [(5, .node false [(10, .node false [(4, .node false [(0, .node true []),(1, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(9, .node false [(0, .node true [])])]),(12, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])]),(14, .node false [(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(17, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])])]),(7, .node false [(13, .node false [(4, .node false [(8, .node true [])]),(9, .node false [(8, .node true [])])])])]),(9, .node false [(5, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])]),(7, .node false [(3, .node false [(4, .node false [(18, .node true [])])])])])])])]),(7, .node false [(12, .node false [(12, .node false [(4, .node false [(5, .node false [(10, .node false [(4, .node false [(0, .node true []),(1, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(9, .node false [(0, .node true [])])]),(12, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])]),(14, .node false [(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(17, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])])]),(7, .node false [(13, .node false [(4, .node false [(8, .node true [])]),(9, .node false [(8, .node true [])])])])]),(9, .node false [(5, .node false [(0, .node false [(4, .node false [(10, .node true []),(11, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(5, .node true [])])]),(2, .node false [(12, .node false [(0, .node true []),(5, .node true [])]),(16, .node false [(10, .node true []),(15, .node true [])])]),(7, .node false [(2, .node false [(1, .node true []),(5, .node true [])]),(6, .node false [(11, .node true []),(15, .node true [])])])]),(7, .node false [(3, .node false [(4, .node false [(18, .node true [])])])])])]),(14, .node false [(7, .node false [(0, .node false [(1, .node false [(3, .node false [(11, .node true []),(12, .node true []),(16, .node true [])]),(4, .node false [(18, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(6, .node true [])])]),(3, .node false [(11, .node false [(1, .node true []),(6, .node true [])]),(15, .node false [(11, .node true []),(14, .node true []),(16, .node true [])])]),(5, .node false [(13, .node false [(11, .node true []),(15, .node true []),(16, .node true [])]),(18, .node false [(1, .node true []),(5, .node true []),(6, .node true [])])]),(8, .node false [(1, .node false [(2, .node true []),(6, .node true [])]),(4, .node false [(13, .node true [])]),(5, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])])]),(4, .node false [(15, .node false [(13, .node false [(1, .node true []),(5, .node true []),(6, .node true [])]),(17, .node false [(11, .node true []),(15, .node true []),(16, .node true [])])]),(18, .node false [(0, .node false [(12, .node true []),(16, .node true [])]),(4, .node false [(3, .node true [])]),(5, .node false [(2, .node true []),(4, .node true []),(6, .node true [])]),(9, .node false [(3, .node true [])])])])])])]),(17, .node false [(2, .node false [(4, .node false [(15, .node false [(9, .node false [(14, .node false [(0, .node true [])]),(18, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])]),(12, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])])]),(14, .node false [(8, .node false [(10, .node true []),(11, .node true []),(15, .node true [])])]),(16, .node false [(11, .node false [(10, .node true []),(15, .node true [])]),(16, .node false [(0, .node true []),(5, .node true [])])])]),(17, .node false [(12, .node false [(14, .node false [(8, .node true [])])])])])])])])]

def longThirteenPhase23Trie : DigitTrie := .node false [(1, .node false [(12, .node false [(12, .node false [(2, .node false [(9, .node false [(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])]),(14, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])]),(7, .node false [(9, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(4, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])])])])]),(16, .node false [(12, .node false [(18, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])]),(14, .node false [(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])])]),(17, .node false [(8, .node false [(9, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])]),(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(14, .node false [(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])])])]),(17, .node false [(2, .node false [(3, .node false [(4, .node false [(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(4, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])])])])]),(6, .node false [(13, .node false [(4, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])])]),(8, .node false [(9, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])]),(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(14, .node false [(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])]),(17, .node false [(18, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])]),(14, .node false [(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])])])])])]),(2, .node false [(13, .node false [(2, .node false [(11, .node false [(10, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])]),(15, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])])]),(16, .node false [(0, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])]),(5, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])])])]),(7, .node false [(1, .node false [(11, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])]),(15, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])])]),(6, .node false [(1, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])]),(5, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])])])])]),(17, .node false [(12, .node false [(11, .node false [(0, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])]),(5, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])])]),(15, .node false [(10, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])]),(15, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])])])]),(17, .node false [(1, .node false [(1, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])]),(5, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])])]),(5, .node false [(11, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])]),(15, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])])])])])]),(6, .node false [(2, .node false [(12, .node false [(12, .node false [(18, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])]),(14, .node false [(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])])]),(17, .node false [(8, .node false [(9, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])]),(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(14, .node false [(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])])]),(17, .node false [(2, .node false [(9, .node false [(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])]),(14, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])]),(7, .node false [(9, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(4, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])])])])])]),(7, .node false [(2, .node false [(13, .node false [(4, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])])]),(8, .node false [(9, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])]),(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(14, .node false [(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])])])]),(17, .node false [(18, .node false [(9, .node false [(13, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(7, .node true [])])]),(14, .node false [(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])])])]),(7, .node false [(3, .node false [(4, .node false [(10, .node false [(3, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])]),(9, .node false [(0, .node false [(4, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(4, .node false [(18, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])])])])])])]),(7, .node false [(3, .node false [(3, .node false [(1, .node false [(11, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])]),(15, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])])]),(6, .node false [(1, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])]),(5, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])])])]),(7, .node false [(11, .node false [(10, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])]),(15, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])])]),(16, .node false [(0, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])]),(5, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])])])])]),(7, .node false [(13, .node false [(1, .node false [(1, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])]),(5, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])])]),(5, .node false [(11, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])]),(15, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])])])]),(17, .node false [(11, .node false [(0, .node false [(12, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(17, .node false [(0, .node false [(4, .node true [])])])]),(5, .node false [(2, .node false [(10, .node false [(14, .node true [])])]),(7, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])])]),(15, .node false [(10, .node false [(12, .node false [(0, .node false [(4, .node true [])])]),(16, .node false [(10, .node false [(4, .node true []),(9, .node true [])])])]),(15, .node false [(2, .node false [(0, .node false [(9, .node true []),(14, .node true [])])]),(6, .node false [(10, .node false [(14, .node true [])])])])])])])])]

private def longThirteen27Targets0 : List (List Nat) := [[1,1,11,0,11,12,1,17],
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
    [1,1,11,0,11,16,18,11]]

private theorem longThirteen27Targets0_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets0 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets1 : List (List Nat) := [[1,1,11,0,11,16,18,15],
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
    [1,1,11,5,1,12,14,1]]

private theorem longThirteen27Targets1_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets1 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets2 : List (List Nat) := [[1,1,11,5,1,12,16,7],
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
    [1,1,11,5,6,2,12,7]]

private theorem longThirteen27Targets2_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets2 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets3 : List (List Nat) := [[1,1,11,5,6,2,14,9],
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
    [1,1,15,10,11,2,6,17]]

private theorem longThirteen27Targets3_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets3 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets4 : List (List Nat) := [[1,1,15,10,11,2,9,0],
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
    [1,1,15,10,15,12,8,16]]

private theorem longThirteen27Targets4_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets4 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets5 : List (List Nat) := [[1,1,15,10,15,12,9,1],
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
    [1,1,15,15,1,2,16,17]]

private theorem longThirteen27Targets5_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets5 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets6 : List (List Nat) := [[1,1,15,15,1,7,2,7],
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
    [1,1,15,15,5,17,1,17]]

private theorem longThirteen27Targets6_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets6 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets7 : List (List Nat) := [[1,1,15,15,5,17,6,7],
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
    [1,6,1,1,1,17,6,7]]

private theorem longThirteen27Targets7_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets7 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets8 : List (List Nat) := [[1,6,1,1,1,17,8,10],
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
    [1,6,1,1,6,7,9,0]]

private theorem longThirteen27Targets8_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets8 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets9 : List (List Nat) := [[1,6,1,1,6,7,9,1],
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
    [1,6,1,5,11,16,16,7]]

private theorem longThirteen27Targets9_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets9 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets10 : List (List Nat) := [[1,6,1,5,11,16,18,9],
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
    [1,6,1,5,16,6,16,17]]

private theorem longThirteen27Targets10_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets10 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets11 : List (List Nat) := [[1,6,5,11,1,2,9,10],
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
    [1,6,5,11,5,12,11,17]]

private theorem longThirteen27Targets11_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets11 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets12 : List (List Nat) := [[1,6,5,11,5,12,14,1],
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
    [1,6,5,15,11,2,4,10]]

private theorem longThirteen27Targets12_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets12 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets13 : List (List Nat) := [[1,6,5,15,11,2,4,11],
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
    [1,6,5,15,15,12,8,10]]

private theorem longThirteen27Targets13_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets13 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets14 : List (List Nat) := [[1,6,5,15,15,12,8,11],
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
    [5,11,10,10,11,2,6,17]]

private theorem longThirteen27Targets14_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets14 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets15 : List (List Nat) := [[5,11,10,10,11,2,9,0],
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
    [5,11,10,10,15,12,8,16]]

private theorem longThirteen27Targets15_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets15 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets16 : List (List Nat) := [[5,11,10,10,15,12,9,1],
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
    [5,11,10,15,1,2,16,17]]

private theorem longThirteen27Targets16_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets16 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets17 : List (List Nat) := [[5,11,10,15,1,7,2,7],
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
    [5,11,10,15,5,17,1,17]]

private theorem longThirteen27Targets17_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets17 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets18 : List (List Nat) := [[5,11,10,15,5,17,6,7],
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
    [5,11,15,0,11,12,9,1]]

private theorem longThirteen27Targets18_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets18 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets19 : List (List Nat) := [[5,11,15,0,11,16,11,17],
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
    [5,11,15,0,16,2,9,6]]

private theorem longThirteen27Targets19_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets19 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets20 : List (List Nat) := [[5,11,15,0,16,6,12,7],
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
    [5,11,15,5,1,17,8,11]]

private theorem longThirteen27Targets20_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets20 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets21 : List (List Nat) := [[5,11,15,5,1,17,8,16],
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
    [5,11,15,5,6,7,9,6]]

private theorem longThirteen27Targets21_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets21 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets22 : List (List Nat) := [[5,16,0,11,1,2,9,10],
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
    [5,16,0,11,5,12,11,17]]

private theorem longThirteen27Targets22_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets22 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets23 : List (List Nat) := [[5,16,0,11,5,12,14,1],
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
    [5,16,0,15,11,2,4,10]]

private theorem longThirteen27Targets23_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets23 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets24 : List (List Nat) := [[5,16,0,15,11,2,4,11],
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
    [5,16,0,15,15,12,8,10]]

private theorem longThirteen27Targets24_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets24 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets25 : List (List Nat) := [[5,16,0,15,15,12,8,11],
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
    [5,16,5,1,1,12,18,9]]

private theorem longThirteen27Targets25_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets25 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets26 : List (List Nat) := [[5,16,5,1,1,12,18,11],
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
    [5,16,5,1,6,2,14,11]]

private theorem longThirteen27Targets26_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets26 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets27 : List (List Nat) := [[5,16,5,1,6,2,16,17],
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
    [5,16,5,5,11,12,8,11]]

private theorem longThirteen27Targets27_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets27 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets28 : List (List Nat) := [[5,16,5,5,11,12,8,16],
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
    [5,16,5,5,16,2,9,0]]

private theorem longThirteen27Targets28_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets28 longThirteenPhase25Trie=true := by decide

private def longThirteen27Targets29 : List (List Nat) := [[5,16,5,5,16,2,9,1],
    [5,16,5,5,16,2,9,6],
    [5,16,5,5,16,6,12,7],
    [5,16,5,5,16,6,16,17]]

private theorem longThirteen27Targets29_check :
    inverseCheck tenThirteenPhase26Config longThirteen27Targets29 longThirteenPhase25Trie=true := by decide

private def longThirteen27TargetsAll : List (List Nat) := ((((longThirteen27Targets0++(longThirteen27Targets1++longThirteen27Targets2))++((longThirteen27Targets3++longThirteen27Targets4)++(longThirteen27Targets5++longThirteen27Targets6)))++(((longThirteen27Targets7++longThirteen27Targets8)++(longThirteen27Targets9++longThirteen27Targets10))++((longThirteen27Targets11++longThirteen27Targets12)++(longThirteen27Targets13++longThirteen27Targets14))))++(((longThirteen27Targets15++(longThirteen27Targets16++longThirteen27Targets17))++((longThirteen27Targets18++longThirteen27Targets19)++(longThirteen27Targets20++longThirteen27Targets21)))++(((longThirteen27Targets22++longThirteen27Targets23)++(longThirteen27Targets24++longThirteen27Targets25))++((longThirteen27Targets26++longThirteen27Targets27)++(longThirteen27Targets28++longThirteen27Targets29)))))

private theorem longThirteen27TargetsAll_eq :
    (longThirteenPhase27Targets)=longThirteen27TargetsAll := by decide

theorem long_thirteen_phase26_certificate :
    inverseCheck tenThirteenPhase26Config (longThirteenPhase27Targets) longThirteenPhase25Trie=true := by
  rw [longThirteen27TargetsAll_eq]
  change inverseCheck tenThirteenPhase26Config ((((longThirteen27Targets0++(longThirteen27Targets1++longThirteen27Targets2))++((longThirteen27Targets3++longThirteen27Targets4)++(longThirteen27Targets5++longThirteen27Targets6)))++(((longThirteen27Targets7++longThirteen27Targets8)++(longThirteen27Targets9++longThirteen27Targets10))++((longThirteen27Targets11++longThirteen27Targets12)++(longThirteen27Targets13++longThirteen27Targets14))))++(((longThirteen27Targets15++(longThirteen27Targets16++longThirteen27Targets17))++((longThirteen27Targets18++longThirteen27Targets19)++(longThirteen27Targets20++longThirteen27Targets21)))++(((longThirteen27Targets22++longThirteen27Targets23)++(longThirteen27Targets24++longThirteen27Targets25))++((longThirteen27Targets26++longThirteen27Targets27)++(longThirteen27Targets28++longThirteen27Targets29))))) longThirteenPhase25Trie=true
  exact (inverse_check_append tenThirteenPhase26Config (((longThirteen27Targets0++(longThirteen27Targets1++longThirteen27Targets2))++((longThirteen27Targets3++longThirteen27Targets4)++(longThirteen27Targets5++longThirteen27Targets6)))++(((longThirteen27Targets7++longThirteen27Targets8)++(longThirteen27Targets9++longThirteen27Targets10))++((longThirteen27Targets11++longThirteen27Targets12)++(longThirteen27Targets13++longThirteen27Targets14)))) (((longThirteen27Targets15++(longThirteen27Targets16++longThirteen27Targets17))++((longThirteen27Targets18++longThirteen27Targets19)++(longThirteen27Targets20++longThirteen27Targets21)))++(((longThirteen27Targets22++longThirteen27Targets23)++(longThirteen27Targets24++longThirteen27Targets25))++((longThirteen27Targets26++longThirteen27Targets27)++(longThirteen27Targets28++longThirteen27Targets29)))) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config ((longThirteen27Targets0++(longThirteen27Targets1++longThirteen27Targets2))++((longThirteen27Targets3++longThirteen27Targets4)++(longThirteen27Targets5++longThirteen27Targets6))) (((longThirteen27Targets7++longThirteen27Targets8)++(longThirteen27Targets9++longThirteen27Targets10))++((longThirteen27Targets11++longThirteen27Targets12)++(longThirteen27Targets13++longThirteen27Targets14))) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets0++(longThirteen27Targets1++longThirteen27Targets2)) ((longThirteen27Targets3++longThirteen27Targets4)++(longThirteen27Targets5++longThirteen27Targets6)) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets0 (longThirteen27Targets1++longThirteen27Targets2) longThirteenPhase25Trie
      longThirteen27Targets0_check (inverse_check_append tenThirteenPhase26Config longThirteen27Targets1 longThirteen27Targets2 longThirteenPhase25Trie
      longThirteen27Targets1_check longThirteen27Targets2_check)) (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets3++longThirteen27Targets4) (longThirteen27Targets5++longThirteen27Targets6) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets3 longThirteen27Targets4 longThirteenPhase25Trie
      longThirteen27Targets3_check longThirteen27Targets4_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets5 longThirteen27Targets6 longThirteenPhase25Trie
      longThirteen27Targets5_check longThirteen27Targets6_check))) (inverse_check_append tenThirteenPhase26Config ((longThirteen27Targets7++longThirteen27Targets8)++(longThirteen27Targets9++longThirteen27Targets10)) ((longThirteen27Targets11++longThirteen27Targets12)++(longThirteen27Targets13++longThirteen27Targets14)) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets7++longThirteen27Targets8) (longThirteen27Targets9++longThirteen27Targets10) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets7 longThirteen27Targets8 longThirteenPhase25Trie
      longThirteen27Targets7_check longThirteen27Targets8_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets9 longThirteen27Targets10 longThirteenPhase25Trie
      longThirteen27Targets9_check longThirteen27Targets10_check)) (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets11++longThirteen27Targets12) (longThirteen27Targets13++longThirteen27Targets14) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets11 longThirteen27Targets12 longThirteenPhase25Trie
      longThirteen27Targets11_check longThirteen27Targets12_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets13 longThirteen27Targets14 longThirteenPhase25Trie
      longThirteen27Targets13_check longThirteen27Targets14_check)))) (inverse_check_append tenThirteenPhase26Config ((longThirteen27Targets15++(longThirteen27Targets16++longThirteen27Targets17))++((longThirteen27Targets18++longThirteen27Targets19)++(longThirteen27Targets20++longThirteen27Targets21))) (((longThirteen27Targets22++longThirteen27Targets23)++(longThirteen27Targets24++longThirteen27Targets25))++((longThirteen27Targets26++longThirteen27Targets27)++(longThirteen27Targets28++longThirteen27Targets29))) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets15++(longThirteen27Targets16++longThirteen27Targets17)) ((longThirteen27Targets18++longThirteen27Targets19)++(longThirteen27Targets20++longThirteen27Targets21)) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets15 (longThirteen27Targets16++longThirteen27Targets17) longThirteenPhase25Trie
      longThirteen27Targets15_check (inverse_check_append tenThirteenPhase26Config longThirteen27Targets16 longThirteen27Targets17 longThirteenPhase25Trie
      longThirteen27Targets16_check longThirteen27Targets17_check)) (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets18++longThirteen27Targets19) (longThirteen27Targets20++longThirteen27Targets21) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets18 longThirteen27Targets19 longThirteenPhase25Trie
      longThirteen27Targets18_check longThirteen27Targets19_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets20 longThirteen27Targets21 longThirteenPhase25Trie
      longThirteen27Targets20_check longThirteen27Targets21_check))) (inverse_check_append tenThirteenPhase26Config ((longThirteen27Targets22++longThirteen27Targets23)++(longThirteen27Targets24++longThirteen27Targets25)) ((longThirteen27Targets26++longThirteen27Targets27)++(longThirteen27Targets28++longThirteen27Targets29)) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets22++longThirteen27Targets23) (longThirteen27Targets24++longThirteen27Targets25) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets22 longThirteen27Targets23 longThirteenPhase25Trie
      longThirteen27Targets22_check longThirteen27Targets23_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets24 longThirteen27Targets25 longThirteenPhase25Trie
      longThirteen27Targets24_check longThirteen27Targets25_check)) (inverse_check_append tenThirteenPhase26Config (longThirteen27Targets26++longThirteen27Targets27) (longThirteen27Targets28++longThirteen27Targets29) longThirteenPhase25Trie
      (inverse_check_append tenThirteenPhase26Config longThirteen27Targets26 longThirteen27Targets27 longThirteenPhase25Trie
      longThirteen27Targets26_check longThirteen27Targets27_check) (inverse_check_append tenThirteenPhase26Config longThirteen27Targets28 longThirteen27Targets29 longThirteenPhase25Trie
      longThirteen27Targets28_check longThirteen27Targets29_check)))))

private def longThirteen25Targets0 : List (List Nat) := [[5,9,10,11,10,9,14,0],
    [5,9,10,11,10,9,18,10],
    [5,9,10,11,10,9,18,14],
    [5,9,10,11,10,9,18,15],
    [5,9,10,11,10,12,1,11],
    [5,9,10,11,10,12,1,15],
    [5,9,10,11,10,12,6,1],
    [5,9,10,11,10,12,6,5],
    [5,9,10,11,10,16,11,10],
    [5,9,10,11,10,16,11,15],
    [5,9,10,11,10,16,16,0],
    [5,9,10,11,10,16,16,5]]

private theorem longThirteen25Targets0_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets0 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets1 : List (List Nat) := [[5,9,10,11,15,2,2,1],
    [5,9,10,11,15,2,2,5],
    [5,9,10,11,15,2,6,11],
    [5,9,10,11,15,2,6,15],
    [5,9,10,11,15,4,9,0],
    [5,9,10,11,15,4,9,1],
    [5,9,10,11,15,4,9,5],
    [5,9,10,11,15,6,12,0],
    [5,9,10,11,15,6,12,5],
    [5,9,10,11,15,6,16,10],
    [5,9,10,11,15,6,16,15],
    [5,9,10,11,15,9,8,10]]

private theorem longThirteen25Targets1_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets1 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets2 : List (List Nat) := [[5,9,10,11,15,9,8,11],
    [5,9,10,11,15,9,8,15],
    [5,9,10,16,0,10,4,0],
    [5,9,10,16,0,10,4,1],
    [5,9,10,16,0,10,8,10],
    [5,9,10,16,0,10,8,11],
    [5,9,10,16,0,10,8,15],
    [5,9,10,16,0,10,9,0],
    [5,9,10,16,0,12,11,10],
    [5,9,10,16,0,12,11,15],
    [5,9,10,16,0,12,16,0],
    [5,9,10,16,0,12,16,5]]

private theorem longThirteen25Targets2_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets2 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets3 : List (List Nat) := [[5,9,10,16,0,17,1,11],
    [5,9,10,16,0,17,1,15],
    [5,9,10,16,0,17,6,1],
    [5,9,10,16,0,17,6,5],
    [5,9,10,16,5,0,4,10],
    [5,9,10,16,5,0,4,11],
    [5,9,10,16,5,0,9,0],
    [5,9,10,16,5,0,9,1],
    [5,9,10,16,5,0,9,5],
    [5,9,10,16,5,2,12,0],
    [5,9,10,16,5,2,12,5],
    [5,9,10,16,5,2,16,10]]

private theorem longThirteen25Targets3_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets3 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets4 : List (List Nat) := [[5,9,10,16,5,2,16,15],
    [5,9,10,16,5,7,2,1],
    [5,9,10,16,5,7,2,5],
    [5,9,10,16,5,7,6,11],
    [5,9,10,16,5,7,6,15],
    [5,9,12,14,5,0,4,10],
    [5,9,12,14,5,0,4,11],
    [5,9,12,14,5,0,9,0],
    [5,9,12,14,5,0,9,1],
    [5,9,12,14,5,0,9,5],
    [5,9,12,14,5,2,12,0],
    [5,9,12,14,5,2,12,5]]

private theorem longThirteen25Targets4_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets4 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets5 : List (List Nat) := [[5,9,12,14,5,2,16,10],
    [5,9,12,14,5,2,16,15],
    [5,9,12,14,5,7,2,1],
    [5,9,12,14,5,7,2,5],
    [5,9,12,14,5,7,6,11],
    [5,9,12,14,5,7,6,15],
    [5,9,12,14,7,3,4,18],
    [5,12,0,4,15,9,14,0],
    [5,12,0,4,15,9,18,10],
    [5,12,0,4,15,9,18,14],
    [5,12,0,4,15,9,18,15],
    [5,12,0,4,15,12,1,11]]

private theorem longThirteen25Targets5_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets5 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets6 : List (List Nat) := [[5,12,0,4,15,12,1,15],
    [5,12,0,4,15,12,6,1],
    [5,12,0,4,15,12,6,5],
    [5,12,0,4,15,14,8,10],
    [5,12,0,4,15,14,8,11],
    [5,12,0,4,15,14,8,15],
    [5,12,0,4,15,16,11,10],
    [5,12,0,4,15,16,11,15],
    [5,12,0,4,15,16,16,0],
    [5,12,0,4,15,16,16,5],
    [5,12,0,4,17,12,14,8],
    [5,14,10,1,11,2,2,1]]

private theorem longThirteen25Targets6_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets6 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets7 : List (List Nat) := [[5,14,10,1,11,2,2,5],
    [5,14,10,1,11,2,6,11],
    [5,14,10,1,11,2,6,15],
    [5,14,10,1,11,6,12,0],
    [5,14,10,1,11,6,12,5],
    [5,14,10,1,11,6,16,10],
    [5,14,10,1,11,6,16,15],
    [5,14,10,1,15,9,14,0],
    [5,14,10,1,15,9,18,10],
    [5,14,10,1,15,9,18,14],
    [5,14,10,1,15,9,18,15],
    [5,14,10,1,15,12,1,11]]

private theorem longThirteen25Targets7_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets7 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets8 : List (List Nat) := [[5,14,10,1,15,12,1,15],
    [5,14,10,1,15,12,6,1],
    [5,14,10,1,15,12,6,5],
    [5,14,10,1,15,14,8,10],
    [5,14,10,1,15,14,8,11],
    [5,14,10,1,15,14,8,15],
    [5,14,10,1,15,16,11,10],
    [5,14,10,1,15,16,11,15],
    [5,14,10,1,15,16,16,0],
    [5,14,10,1,15,16,16,5],
    [5,14,10,6,1,0,4,10],
    [5,14,10,6,1,0,4,11]]

private theorem longThirteen25Targets8_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets8 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets9 : List (List Nat) := [[5,14,10,6,1,0,9,0],
    [5,14,10,6,1,0,9,1],
    [5,14,10,6,1,0,9,5],
    [5,14,10,6,1,2,12,0],
    [5,14,10,6,1,2,12,5],
    [5,14,10,6,1,2,16,10],
    [5,14,10,6,1,2,16,15],
    [5,14,10,6,1,7,2,1],
    [5,14,10,6,1,7,2,5],
    [5,14,10,6,1,7,6,11],
    [5,14,10,6,1,7,6,15],
    [5,14,10,6,5,10,4,0]]

private theorem longThirteen25Targets9_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets9 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets10 : List (List Nat) := [[5,14,10,6,5,10,4,1],
    [5,14,10,6,5,10,8,10],
    [5,14,10,6,5,10,8,11],
    [5,14,10,6,5,10,8,15],
    [5,14,10,6,5,10,9,0],
    [5,14,10,6,5,12,11,10],
    [5,14,10,6,5,12,11,15],
    [5,14,10,6,5,12,16,0],
    [5,14,10,6,5,12,16,5],
    [5,14,10,6,5,14,18,10],
    [5,14,10,6,5,14,18,14],
    [5,14,10,6,5,14,18,15]]

private theorem longThirteen25Targets10_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets10 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets11 : List (List Nat) := [[5,14,10,6,5,17,1,11],
    [5,14,10,6,5,17,1,15],
    [5,14,10,6,5,17,6,1],
    [5,14,10,6,5,17,6,5],
    [5,14,12,4,5,10,4,0],
    [5,14,12,4,5,10,4,1],
    [5,14,12,4,5,10,8,10],
    [5,14,12,4,5,10,8,11],
    [5,14,12,4,5,10,8,15],
    [5,14,12,4,5,10,9,0],
    [5,14,12,4,5,12,11,10],
    [5,14,12,4,5,12,11,15]]

private theorem longThirteen25Targets11_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets11 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets12 : List (List Nat) := [[5,14,12,4,5,12,16,0],
    [5,14,12,4,5,12,16,5],
    [5,14,12,4,5,14,18,10],
    [5,14,12,4,5,14,18,14],
    [5,14,12,4,5,14,18,15],
    [5,14,12,4,5,17,1,11],
    [5,14,12,4,5,17,1,15],
    [5,14,12,4,5,17,6,1],
    [5,14,12,4,5,17,6,5],
    [5,14,12,4,7,13,4,8],
    [5,14,12,4,7,13,9,8],
    [5,14,12,9,5,0,4,10]]

private theorem longThirteen25Targets12_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets12 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets13 : List (List Nat) := [[5,14,12,9,5,0,4,11],
    [5,14,12,9,5,0,9,0],
    [5,14,12,9,5,0,9,1],
    [5,14,12,9,5,0,9,5],
    [5,14,12,9,5,2,12,0],
    [5,14,12,9,5,2,12,5],
    [5,14,12,9,5,2,16,10],
    [5,14,12,9,5,2,16,15],
    [5,14,12,9,5,7,2,1],
    [5,14,12,9,5,7,2,5],
    [5,14,12,9,5,7,6,11],
    [5,14,12,9,5,7,6,15]]

private theorem longThirteen25Targets13_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets13 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets14 : List (List Nat) := [[5,14,12,9,7,3,4,18],
    [5,16,10,4,5,10,4,0],
    [5,16,10,4,5,10,4,1],
    [5,16,10,4,5,10,8,10],
    [5,16,10,4,5,10,8,11],
    [5,16,10,4,5,10,8,15],
    [5,16,10,4,5,10,9,0],
    [5,16,10,4,5,12,11,10],
    [5,16,10,4,5,12,11,15],
    [5,16,10,4,5,12,16,0],
    [5,16,10,4,5,12,16,5],
    [5,16,10,4,5,14,18,10]]

private theorem longThirteen25Targets14_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets14 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets15 : List (List Nat) := [[5,16,10,4,5,14,18,14],
    [5,16,10,4,5,14,18,15],
    [5,16,10,4,5,17,1,11],
    [5,16,10,4,5,17,1,15],
    [5,16,10,4,5,17,6,1],
    [5,16,10,4,5,17,6,5],
    [5,16,10,4,7,13,4,8],
    [5,16,10,4,7,13,9,8],
    [5,16,10,9,5,0,4,10],
    [5,16,10,9,5,0,4,11],
    [5,16,10,9,5,0,9,0],
    [5,16,10,9,5,0,9,1]]

private theorem longThirteen25Targets15_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets15 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets16 : List (List Nat) := [[5,16,10,9,5,0,9,5],
    [5,16,10,9,5,2,12,0],
    [5,16,10,9,5,2,12,5],
    [5,16,10,9,5,2,16,10],
    [5,16,10,9,5,2,16,15],
    [5,16,10,9,5,7,2,1],
    [5,16,10,9,5,7,2,5],
    [5,16,10,9,5,7,6,11],
    [5,16,10,9,5,7,6,15],
    [5,16,10,9,7,3,4,18],
    [7,12,12,4,5,10,4,0],
    [7,12,12,4,5,10,4,1]]

private theorem longThirteen25Targets16_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets16 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets17 : List (List Nat) := [[7,12,12,4,5,10,8,10],
    [7,12,12,4,5,10,8,11],
    [7,12,12,4,5,10,8,15],
    [7,12,12,4,5,10,9,0],
    [7,12,12,4,5,12,11,10],
    [7,12,12,4,5,12,11,15],
    [7,12,12,4,5,12,16,0],
    [7,12,12,4,5,12,16,5],
    [7,12,12,4,5,14,18,10],
    [7,12,12,4,5,14,18,14],
    [7,12,12,4,5,14,18,15],
    [7,12,12,4,5,17,1,11]]

private theorem longThirteen25Targets17_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets17 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets18 : List (List Nat) := [[7,12,12,4,5,17,1,15],
    [7,12,12,4,5,17,6,1],
    [7,12,12,4,5,17,6,5],
    [7,12,12,4,7,13,4,8],
    [7,12,12,4,7,13,9,8],
    [7,12,12,9,5,0,4,10],
    [7,12,12,9,5,0,4,11],
    [7,12,12,9,5,0,9,0],
    [7,12,12,9,5,0,9,1],
    [7,12,12,9,5,0,9,5],
    [7,12,12,9,5,2,12,0],
    [7,12,12,9,5,2,12,5]]

private theorem longThirteen25Targets18_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets18 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets19 : List (List Nat) := [[7,12,12,9,5,2,16,10],
    [7,12,12,9,5,2,16,15],
    [7,12,12,9,5,7,2,1],
    [7,12,12,9,5,7,2,5],
    [7,12,12,9,5,7,6,11],
    [7,12,12,9,5,7,6,15],
    [7,12,12,9,7,3,4,18],
    [7,12,14,7,0,1,3,11],
    [7,12,14,7,0,1,3,12],
    [7,12,14,7,0,1,3,16],
    [7,12,14,7,0,1,4,18],
    [7,12,14,7,0,1,8,1]]

private theorem longThirteen25Targets19_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets19 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets20 : List (List Nat) := [[7,12,14,7,0,1,8,2],
    [7,12,14,7,0,1,8,6],
    [7,12,14,7,0,3,11,1],
    [7,12,14,7,0,3,11,6],
    [7,12,14,7,0,3,15,11],
    [7,12,14,7,0,3,15,14],
    [7,12,14,7,0,3,15,16],
    [7,12,14,7,0,5,13,11],
    [7,12,14,7,0,5,13,15],
    [7,12,14,7,0,5,13,16],
    [7,12,14,7,0,5,18,1],
    [7,12,14,7,0,5,18,5]]

private theorem longThirteen25Targets20_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets20 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets21 : List (List Nat) := [[7,12,14,7,0,5,18,6],
    [7,12,14,7,0,8,1,2],
    [7,12,14,7,0,8,1,6],
    [7,12,14,7,0,8,4,13],
    [7,12,14,7,0,8,5,9],
    [7,12,14,7,0,8,5,12],
    [7,12,14,7,0,8,5,14],
    [7,12,14,7,0,8,5,16],
    [7,12,14,7,4,15,13,1],
    [7,12,14,7,4,15,13,5],
    [7,12,14,7,4,15,13,6],
    [7,12,14,7,4,15,17,11]]

private theorem longThirteen25Targets21_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets21 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets22 : List (List Nat) := [[7,12,14,7,4,15,17,15],
    [7,12,14,7,4,15,17,16],
    [7,12,14,7,4,18,0,12],
    [7,12,14,7,4,18,0,16],
    [7,12,14,7,4,18,4,3],
    [7,12,14,7,4,18,5,2],
    [7,12,14,7,4,18,5,4],
    [7,12,14,7,4,18,5,6],
    [7,12,14,7,4,18,9,3],
    [7,17,2,4,15,9,14,0],
    [7,17,2,4,15,9,18,10],
    [7,17,2,4,15,9,18,14]]

private theorem longThirteen25Targets22_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets22 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets23 : List (List Nat) := [[7,17,2,4,15,9,18,15],
    [7,17,2,4,15,12,1,11],
    [7,17,2,4,15,12,1,15],
    [7,17,2,4,15,12,6,1],
    [7,17,2,4,15,12,6,5],
    [7,17,2,4,15,14,8,10],
    [7,17,2,4,15,14,8,11],
    [7,17,2,4,15,14,8,15],
    [7,17,2,4,15,16,11,10],
    [7,17,2,4,15,16,11,15],
    [7,17,2,4,15,16,16,0],
    [7,17,2,4,15,16,16,5]]

private theorem longThirteen25Targets23_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets23 longThirteenPhase23Trie=true := by decide

private def longThirteen25Targets24 : List (List Nat) := [[7,17,2,4,17,12,14,8]]

private theorem longThirteen25Targets24_check :
    inverseCheck tenThirteenPhase24Config longThirteen25Targets24 longThirteenPhase23Trie=true := by decide

private def longThirteen25TargetsAll : List (List Nat) := ((((longThirteen25Targets0++(longThirteen25Targets1++longThirteen25Targets2))++(longThirteen25Targets3++(longThirteen25Targets4++longThirteen25Targets5)))++((longThirteen25Targets6++(longThirteen25Targets7++longThirteen25Targets8))++(longThirteen25Targets9++(longThirteen25Targets10++longThirteen25Targets11))))++(((longThirteen25Targets12++(longThirteen25Targets13++longThirteen25Targets14))++(longThirteen25Targets15++(longThirteen25Targets16++longThirteen25Targets17)))++((longThirteen25Targets18++(longThirteen25Targets19++longThirteen25Targets20))++((longThirteen25Targets21++longThirteen25Targets22)++(longThirteen25Targets23++longThirteen25Targets24)))))

private theorem longThirteen25TargetsAll_eq :
    (trieWords 8 longThirteenPhase25Trie)=longThirteen25TargetsAll := by decide

theorem long_thirteen_phase24_certificate :
    inverseCheck tenThirteenPhase24Config (trieWords 8 longThirteenPhase25Trie) longThirteenPhase23Trie=true := by
  rw [longThirteen25TargetsAll_eq]
  change inverseCheck tenThirteenPhase24Config ((((longThirteen25Targets0++(longThirteen25Targets1++longThirteen25Targets2))++(longThirteen25Targets3++(longThirteen25Targets4++longThirteen25Targets5)))++((longThirteen25Targets6++(longThirteen25Targets7++longThirteen25Targets8))++(longThirteen25Targets9++(longThirteen25Targets10++longThirteen25Targets11))))++(((longThirteen25Targets12++(longThirteen25Targets13++longThirteen25Targets14))++(longThirteen25Targets15++(longThirteen25Targets16++longThirteen25Targets17)))++((longThirteen25Targets18++(longThirteen25Targets19++longThirteen25Targets20))++((longThirteen25Targets21++longThirteen25Targets22)++(longThirteen25Targets23++longThirteen25Targets24))))) longThirteenPhase23Trie=true
  exact (inverse_check_append tenThirteenPhase24Config (((longThirteen25Targets0++(longThirteen25Targets1++longThirteen25Targets2))++(longThirteen25Targets3++(longThirteen25Targets4++longThirteen25Targets5)))++((longThirteen25Targets6++(longThirteen25Targets7++longThirteen25Targets8))++(longThirteen25Targets9++(longThirteen25Targets10++longThirteen25Targets11)))) (((longThirteen25Targets12++(longThirteen25Targets13++longThirteen25Targets14))++(longThirteen25Targets15++(longThirteen25Targets16++longThirteen25Targets17)))++((longThirteen25Targets18++(longThirteen25Targets19++longThirteen25Targets20))++((longThirteen25Targets21++longThirteen25Targets22)++(longThirteen25Targets23++longThirteen25Targets24)))) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config ((longThirteen25Targets0++(longThirteen25Targets1++longThirteen25Targets2))++(longThirteen25Targets3++(longThirteen25Targets4++longThirteen25Targets5))) ((longThirteen25Targets6++(longThirteen25Targets7++longThirteen25Targets8))++(longThirteen25Targets9++(longThirteen25Targets10++longThirteen25Targets11))) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config (longThirteen25Targets0++(longThirteen25Targets1++longThirteen25Targets2)) (longThirteen25Targets3++(longThirteen25Targets4++longThirteen25Targets5)) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config longThirteen25Targets0 (longThirteen25Targets1++longThirteen25Targets2) longThirteenPhase23Trie
      longThirteen25Targets0_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets1 longThirteen25Targets2 longThirteenPhase23Trie
      longThirteen25Targets1_check longThirteen25Targets2_check)) (inverse_check_append tenThirteenPhase24Config longThirteen25Targets3 (longThirteen25Targets4++longThirteen25Targets5) longThirteenPhase23Trie
      longThirteen25Targets3_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets4 longThirteen25Targets5 longThirteenPhase23Trie
      longThirteen25Targets4_check longThirteen25Targets5_check))) (inverse_check_append tenThirteenPhase24Config (longThirteen25Targets6++(longThirteen25Targets7++longThirteen25Targets8)) (longThirteen25Targets9++(longThirteen25Targets10++longThirteen25Targets11)) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config longThirteen25Targets6 (longThirteen25Targets7++longThirteen25Targets8) longThirteenPhase23Trie
      longThirteen25Targets6_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets7 longThirteen25Targets8 longThirteenPhase23Trie
      longThirteen25Targets7_check longThirteen25Targets8_check)) (inverse_check_append tenThirteenPhase24Config longThirteen25Targets9 (longThirteen25Targets10++longThirteen25Targets11) longThirteenPhase23Trie
      longThirteen25Targets9_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets10 longThirteen25Targets11 longThirteenPhase23Trie
      longThirteen25Targets10_check longThirteen25Targets11_check)))) (inverse_check_append tenThirteenPhase24Config ((longThirteen25Targets12++(longThirteen25Targets13++longThirteen25Targets14))++(longThirteen25Targets15++(longThirteen25Targets16++longThirteen25Targets17))) ((longThirteen25Targets18++(longThirteen25Targets19++longThirteen25Targets20))++((longThirteen25Targets21++longThirteen25Targets22)++(longThirteen25Targets23++longThirteen25Targets24))) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config (longThirteen25Targets12++(longThirteen25Targets13++longThirteen25Targets14)) (longThirteen25Targets15++(longThirteen25Targets16++longThirteen25Targets17)) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config longThirteen25Targets12 (longThirteen25Targets13++longThirteen25Targets14) longThirteenPhase23Trie
      longThirteen25Targets12_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets13 longThirteen25Targets14 longThirteenPhase23Trie
      longThirteen25Targets13_check longThirteen25Targets14_check)) (inverse_check_append tenThirteenPhase24Config longThirteen25Targets15 (longThirteen25Targets16++longThirteen25Targets17) longThirteenPhase23Trie
      longThirteen25Targets15_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets16 longThirteen25Targets17 longThirteenPhase23Trie
      longThirteen25Targets16_check longThirteen25Targets17_check))) (inverse_check_append tenThirteenPhase24Config (longThirteen25Targets18++(longThirteen25Targets19++longThirteen25Targets20)) ((longThirteen25Targets21++longThirteen25Targets22)++(longThirteen25Targets23++longThirteen25Targets24)) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config longThirteen25Targets18 (longThirteen25Targets19++longThirteen25Targets20) longThirteenPhase23Trie
      longThirteen25Targets18_check (inverse_check_append tenThirteenPhase24Config longThirteen25Targets19 longThirteen25Targets20 longThirteenPhase23Trie
      longThirteen25Targets19_check longThirteen25Targets20_check)) (inverse_check_append tenThirteenPhase24Config (longThirteen25Targets21++longThirteen25Targets22) (longThirteen25Targets23++longThirteen25Targets24) longThirteenPhase23Trie
      (inverse_check_append tenThirteenPhase24Config longThirteen25Targets21 longThirteen25Targets22 longThirteenPhase23Trie
      longThirteen25Targets21_check longThirteen25Targets22_check) (inverse_check_append tenThirteenPhase24Config longThirteen25Targets23 longThirteen25Targets24 longThirteenPhase23Trie
      longThirteen25Targets23_check longThirteen25Targets24_check)))))

private def longThirteen23Targets0 : List (List Nat) := [[1,12,12,2,9,10,3,11],
    [1,12,12,2,9,10,3,13],
    [1,12,12,2,9,10,3,15],
    [1,12,12,2,9,10,3,16],
    [1,12,12,2,9,10,3,18],
    [1,12,12,2,9,10,8,1],
    [1,12,12,2,9,10,8,3],
    [1,12,12,2,9,10,8,5],
    [1,12,12,2,9,10,8,6],
    [1,12,12,2,9,10,8,8],
    [1,12,12,2,14,9,13,10],
    [1,12,12,2,14,9,13,11]]

private theorem longThirteen23Targets0_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets0 emptyTrie=true := by decide

private def longThirteen23Targets1 : List (List Nat) := [[1,12,12,2,14,9,13,13],
    [1,12,12,2,14,9,13,15],
    [1,12,12,2,14,9,13,17],
    [1,12,12,2,14,9,18,0],
    [1,12,12,2,14,9,18,1],
    [1,12,12,2,14,9,18,3],
    [1,12,12,2,14,9,18,5],
    [1,12,12,2,14,9,18,7],
    [1,12,12,7,9,0,4,1],
    [1,12,12,7,9,0,4,3],
    [1,12,12,7,9,0,4,5],
    [1,12,12,7,9,0,4,6]]

private theorem longThirteen23Targets1_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets1 emptyTrie=true := by decide

private def longThirteen23Targets2 : List (List Nat) := [[1,12,12,7,9,0,4,8],
    [1,12,12,7,9,0,8,11],
    [1,12,12,7,9,0,8,13],
    [1,12,12,7,9,0,8,15],
    [1,12,12,7,9,0,8,16],
    [1,12,12,7,9,0,8,18],
    [1,12,12,7,9,4,18,10],
    [1,12,12,7,9,4,18,11],
    [1,12,12,7,9,4,18,13],
    [1,12,12,7,9,4,18,15],
    [1,12,12,7,9,4,18,17],
    [1,12,16,12,18,9,13,10]]

private theorem longThirteen23Targets2_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets2 emptyTrie=true := by decide

private def longThirteen23Targets3 : List (List Nat) := [[1,12,16,12,18,9,13,11],
    [1,12,16,12,18,9,13,13],
    [1,12,16,12,18,9,13,15],
    [1,12,16,12,18,9,13,17],
    [1,12,16,12,18,9,18,0],
    [1,12,16,12,18,9,18,1],
    [1,12,16,12,18,9,18,3],
    [1,12,16,12,18,9,18,5],
    [1,12,16,12,18,9,18,7],
    [1,12,16,12,18,14,8,1],
    [1,12,16,12,18,14,8,3],
    [1,12,16,12,18,14,8,5]]

private theorem longThirteen23Targets3_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets3 emptyTrie=true := by decide

private def longThirteen23Targets4 : List (List Nat) := [[1,12,16,12,18,14,8,6],
    [1,12,16,12,18,14,8,8],
    [1,12,16,17,8,9,18,10],
    [1,12,16,17,8,9,18,11],
    [1,12,16,17,8,9,18,13],
    [1,12,16,17,8,9,18,15],
    [1,12,16,17,8,9,18,17],
    [1,12,16,17,8,10,3,11],
    [1,12,16,17,8,10,3,13],
    [1,12,16,17,8,10,3,15],
    [1,12,16,17,8,10,3,16],
    [1,12,16,17,8,10,3,18]]

private theorem longThirteen23Targets4_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets4 emptyTrie=true := by decide

private def longThirteen23Targets5 : List (List Nat) := [[1,12,16,17,8,10,8,1],
    [1,12,16,17,8,10,8,3],
    [1,12,16,17,8,10,8,5],
    [1,12,16,17,8,10,8,6],
    [1,12,16,17,8,10,8,8],
    [1,12,16,17,8,14,18,0],
    [1,12,16,17,8,14,18,1],
    [1,12,16,17,8,14,18,3],
    [1,12,16,17,8,14,18,5],
    [1,12,16,17,8,14,18,7],
    [1,17,2,3,4,10,3,11],
    [1,17,2,3,4,10,3,13]]

private theorem longThirteen23Targets5_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets5 emptyTrie=true := by decide

private def longThirteen23Targets6 : List (List Nat) := [[1,17,2,3,4,10,3,15],
    [1,17,2,3,4,10,3,16],
    [1,17,2,3,4,10,3,18],
    [1,17,2,3,4,10,8,1],
    [1,17,2,3,4,10,8,3],
    [1,17,2,3,4,10,8,5],
    [1,17,2,3,4,10,8,6],
    [1,17,2,3,4,10,8,8],
    [1,17,2,3,9,0,4,1],
    [1,17,2,3,9,0,4,3],
    [1,17,2,3,9,0,4,5],
    [1,17,2,3,9,0,4,6]]

private theorem longThirteen23Targets6_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets6 emptyTrie=true := by decide

private def longThirteen23Targets7 : List (List Nat) := [[1,17,2,3,9,0,4,8],
    [1,17,2,3,9,0,8,11],
    [1,17,2,3,9,0,8,13],
    [1,17,2,3,9,0,8,15],
    [1,17,2,3,9,0,8,16],
    [1,17,2,3,9,0,8,18],
    [1,17,2,3,9,4,18,10],
    [1,17,2,3,9,4,18,11],
    [1,17,2,3,9,4,18,13],
    [1,17,2,3,9,4,18,15],
    [1,17,2,3,9,4,18,17],
    [1,17,6,13,4,0,4,1]]

private theorem longThirteen23Targets7_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets7 emptyTrie=true := by decide

private def longThirteen23Targets8 : List (List Nat) := [[1,17,6,13,4,0,4,3],
    [1,17,6,13,4,0,4,5],
    [1,17,6,13,4,0,4,6],
    [1,17,6,13,4,0,4,8],
    [1,17,6,13,4,0,8,11],
    [1,17,6,13,4,0,8,13],
    [1,17,6,13,4,0,8,15],
    [1,17,6,13,4,0,8,16],
    [1,17,6,13,4,0,8,18],
    [1,17,6,13,8,9,18,10],
    [1,17,6,13,8,9,18,11],
    [1,17,6,13,8,9,18,13]]

private theorem longThirteen23Targets8_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets8 emptyTrie=true := by decide

private def longThirteen23Targets9 : List (List Nat) := [[1,17,6,13,8,9,18,15],
    [1,17,6,13,8,9,18,17],
    [1,17,6,13,8,10,3,11],
    [1,17,6,13,8,10,3,13],
    [1,17,6,13,8,10,3,15],
    [1,17,6,13,8,10,3,16],
    [1,17,6,13,8,10,3,18],
    [1,17,6,13,8,10,8,1],
    [1,17,6,13,8,10,8,3],
    [1,17,6,13,8,10,8,5],
    [1,17,6,13,8,10,8,6],
    [1,17,6,13,8,10,8,8]]

private theorem longThirteen23Targets9_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets9 emptyTrie=true := by decide

private def longThirteen23Targets10 : List (List Nat) := [[1,17,6,13,8,14,18,0],
    [1,17,6,13,8,14,18,1],
    [1,17,6,13,8,14,18,3],
    [1,17,6,13,8,14,18,5],
    [1,17,6,13,8,14,18,7],
    [1,17,6,17,18,9,13,10],
    [1,17,6,17,18,9,13,11],
    [1,17,6,17,18,9,13,13],
    [1,17,6,17,18,9,13,15],
    [1,17,6,17,18,9,13,17],
    [1,17,6,17,18,9,18,0],
    [1,17,6,17,18,9,18,1]]

private theorem longThirteen23Targets10_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets10 emptyTrie=true := by decide

private def longThirteen23Targets11 : List (List Nat) := [[1,17,6,17,18,9,18,3],
    [1,17,6,17,18,9,18,5],
    [1,17,6,17,18,9,18,7],
    [1,17,6,17,18,14,8,1],
    [1,17,6,17,18,14,8,3],
    [1,17,6,17,18,14,8,5],
    [1,17,6,17,18,14,8,6],
    [1,17,6,17,18,14,8,8],
    [2,13,2,11,10,12,0,4],
    [2,13,2,11,10,16,10,4],
    [2,13,2,11,10,16,10,9],
    [2,13,2,11,15,2,0,9]]

private theorem longThirteen23Targets11_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets11 emptyTrie=true := by decide

private def longThirteen23Targets12 : List (List Nat) := [[2,13,2,11,15,2,0,14],
    [2,13,2,11,15,6,10,14],
    [2,13,2,16,0,12,10,4],
    [2,13,2,16,0,12,10,9],
    [2,13,2,16,0,17,0,4],
    [2,13,2,16,5,2,10,14],
    [2,13,2,16,5,7,0,9],
    [2,13,2,16,5,7,0,14],
    [2,13,7,1,11,2,0,9],
    [2,13,7,1,11,2,0,14],
    [2,13,7,1,11,6,10,14],
    [2,13,7,1,15,12,0,4]]

private theorem longThirteen23Targets12_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets12 emptyTrie=true := by decide

private def longThirteen23Targets13 : List (List Nat) := [[2,13,7,1,15,16,10,4],
    [2,13,7,1,15,16,10,9],
    [2,13,7,6,1,2,10,14],
    [2,13,7,6,1,7,0,9],
    [2,13,7,6,1,7,0,14],
    [2,13,7,6,5,12,10,4],
    [2,13,7,6,5,12,10,9],
    [2,13,7,6,5,17,0,4],
    [2,17,12,11,0,12,10,4],
    [2,17,12,11,0,12,10,9],
    [2,17,12,11,0,17,0,4],
    [2,17,12,11,5,2,10,14]]

private theorem longThirteen23Targets13_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets13 emptyTrie=true := by decide

private def longThirteen23Targets14 : List (List Nat) := [[2,17,12,11,5,7,0,9],
    [2,17,12,11,5,7,0,14],
    [2,17,12,15,10,12,0,4],
    [2,17,12,15,10,16,10,4],
    [2,17,12,15,10,16,10,9],
    [2,17,12,15,15,2,0,9],
    [2,17,12,15,15,2,0,14],
    [2,17,12,15,15,6,10,14],
    [2,17,17,1,1,2,10,14],
    [2,17,17,1,1,7,0,9],
    [2,17,17,1,1,7,0,14],
    [2,17,17,1,5,12,10,4]]

private theorem longThirteen23Targets14_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets14 emptyTrie=true := by decide

private def longThirteen23Targets15 : List (List Nat) := [[2,17,17,1,5,12,10,9],
    [2,17,17,1,5,17,0,4],
    [2,17,17,5,11,2,0,9],
    [2,17,17,5,11,2,0,14],
    [2,17,17,5,11,6,10,14],
    [2,17,17,5,15,12,0,4],
    [2,17,17,5,15,16,10,4],
    [2,17,17,5,15,16,10,9],
    [6,2,12,12,18,9,13,10],
    [6,2,12,12,18,9,13,11],
    [6,2,12,12,18,9,13,13],
    [6,2,12,12,18,9,13,15]]

private theorem longThirteen23Targets15_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets15 emptyTrie=true := by decide

private def longThirteen23Targets16 : List (List Nat) := [[6,2,12,12,18,9,13,17],
    [6,2,12,12,18,9,18,0],
    [6,2,12,12,18,9,18,1],
    [6,2,12,12,18,9,18,3],
    [6,2,12,12,18,9,18,5],
    [6,2,12,12,18,9,18,7],
    [6,2,12,12,18,14,8,1],
    [6,2,12,12,18,14,8,3],
    [6,2,12,12,18,14,8,5],
    [6,2,12,12,18,14,8,6],
    [6,2,12,12,18,14,8,8],
    [6,2,12,17,8,9,18,10]]

private theorem longThirteen23Targets16_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets16 emptyTrie=true := by decide

private def longThirteen23Targets17 : List (List Nat) := [[6,2,12,17,8,9,18,11],
    [6,2,12,17,8,9,18,13],
    [6,2,12,17,8,9,18,15],
    [6,2,12,17,8,9,18,17],
    [6,2,12,17,8,10,3,11],
    [6,2,12,17,8,10,3,13],
    [6,2,12,17,8,10,3,15],
    [6,2,12,17,8,10,3,16],
    [6,2,12,17,8,10,3,18],
    [6,2,12,17,8,10,8,1],
    [6,2,12,17,8,10,8,3],
    [6,2,12,17,8,10,8,5]]

private theorem longThirteen23Targets17_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets17 emptyTrie=true := by decide

private def longThirteen23Targets18 : List (List Nat) := [[6,2,12,17,8,10,8,6],
    [6,2,12,17,8,10,8,8],
    [6,2,12,17,8,14,18,0],
    [6,2,12,17,8,14,18,1],
    [6,2,12,17,8,14,18,3],
    [6,2,12,17,8,14,18,5],
    [6,2,12,17,8,14,18,7],
    [6,2,17,2,9,10,3,11],
    [6,2,17,2,9,10,3,13],
    [6,2,17,2,9,10,3,15],
    [6,2,17,2,9,10,3,16],
    [6,2,17,2,9,10,3,18]]

private theorem longThirteen23Targets18_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets18 emptyTrie=true := by decide

private def longThirteen23Targets19 : List (List Nat) := [[6,2,17,2,9,10,8,1],
    [6,2,17,2,9,10,8,3],
    [6,2,17,2,9,10,8,5],
    [6,2,17,2,9,10,8,6],
    [6,2,17,2,9,10,8,8],
    [6,2,17,2,14,9,13,10],
    [6,2,17,2,14,9,13,11],
    [6,2,17,2,14,9,13,13],
    [6,2,17,2,14,9,13,15],
    [6,2,17,2,14,9,13,17],
    [6,2,17,2,14,9,18,0],
    [6,2,17,2,14,9,18,1]]

private theorem longThirteen23Targets19_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets19 emptyTrie=true := by decide

private def longThirteen23Targets20 : List (List Nat) := [[6,2,17,2,14,9,18,3],
    [6,2,17,2,14,9,18,5],
    [6,2,17,2,14,9,18,7],
    [6,2,17,7,9,0,4,1],
    [6,2,17,7,9,0,4,3],
    [6,2,17,7,9,0,4,5],
    [6,2,17,7,9,0,4,6],
    [6,2,17,7,9,0,4,8],
    [6,2,17,7,9,0,8,11],
    [6,2,17,7,9,0,8,13],
    [6,2,17,7,9,0,8,15],
    [6,2,17,7,9,0,8,16]]

private theorem longThirteen23Targets20_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets20 emptyTrie=true := by decide

private def longThirteen23Targets21 : List (List Nat) := [[6,2,17,7,9,0,8,18],
    [6,2,17,7,9,4,18,10],
    [6,2,17,7,9,4,18,11],
    [6,2,17,7,9,4,18,13],
    [6,2,17,7,9,4,18,15],
    [6,2,17,7,9,4,18,17],
    [6,7,2,13,4,0,4,1],
    [6,7,2,13,4,0,4,3],
    [6,7,2,13,4,0,4,5],
    [6,7,2,13,4,0,4,6],
    [6,7,2,13,4,0,4,8],
    [6,7,2,13,4,0,8,11]]

private theorem longThirteen23Targets21_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets21 emptyTrie=true := by decide

private def longThirteen23Targets22 : List (List Nat) := [[6,7,2,13,4,0,8,13],
    [6,7,2,13,4,0,8,15],
    [6,7,2,13,4,0,8,16],
    [6,7,2,13,4,0,8,18],
    [6,7,2,13,8,9,18,10],
    [6,7,2,13,8,9,18,11],
    [6,7,2,13,8,9,18,13],
    [6,7,2,13,8,9,18,15],
    [6,7,2,13,8,9,18,17],
    [6,7,2,13,8,10,3,11],
    [6,7,2,13,8,10,3,13],
    [6,7,2,13,8,10,3,15]]

private theorem longThirteen23Targets22_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets22 emptyTrie=true := by decide

private def longThirteen23Targets23 : List (List Nat) := [[6,7,2,13,8,10,3,16],
    [6,7,2,13,8,10,3,18],
    [6,7,2,13,8,10,8,1],
    [6,7,2,13,8,10,8,3],
    [6,7,2,13,8,10,8,5],
    [6,7,2,13,8,10,8,6],
    [6,7,2,13,8,10,8,8],
    [6,7,2,13,8,14,18,0],
    [6,7,2,13,8,14,18,1],
    [6,7,2,13,8,14,18,3],
    [6,7,2,13,8,14,18,5],
    [6,7,2,13,8,14,18,7]]

private theorem longThirteen23Targets23_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets23 emptyTrie=true := by decide

private def longThirteen23Targets24 : List (List Nat) := [[6,7,2,17,18,9,13,10],
    [6,7,2,17,18,9,13,11],
    [6,7,2,17,18,9,13,13],
    [6,7,2,17,18,9,13,15],
    [6,7,2,17,18,9,13,17],
    [6,7,2,17,18,9,18,0],
    [6,7,2,17,18,9,18,1],
    [6,7,2,17,18,9,18,3],
    [6,7,2,17,18,9,18,5],
    [6,7,2,17,18,9,18,7],
    [6,7,2,17,18,14,8,1],
    [6,7,2,17,18,14,8,3]]

private theorem longThirteen23Targets24_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets24 emptyTrie=true := by decide

private def longThirteen23Targets25 : List (List Nat) := [[6,7,2,17,18,14,8,5],
    [6,7,2,17,18,14,8,6],
    [6,7,2,17,18,14,8,8],
    [6,7,7,3,4,10,3,11],
    [6,7,7,3,4,10,3,13],
    [6,7,7,3,4,10,3,15],
    [6,7,7,3,4,10,3,16],
    [6,7,7,3,4,10,3,18],
    [6,7,7,3,4,10,8,1],
    [6,7,7,3,4,10,8,3],
    [6,7,7,3,4,10,8,5],
    [6,7,7,3,4,10,8,6]]

private theorem longThirteen23Targets25_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets25 emptyTrie=true := by decide

private def longThirteen23Targets26 : List (List Nat) := [[6,7,7,3,4,10,8,8],
    [6,7,7,3,9,0,4,1],
    [6,7,7,3,9,0,4,3],
    [6,7,7,3,9,0,4,5],
    [6,7,7,3,9,0,4,6],
    [6,7,7,3,9,0,4,8],
    [6,7,7,3,9,0,8,11],
    [6,7,7,3,9,0,8,13],
    [6,7,7,3,9,0,8,15],
    [6,7,7,3,9,0,8,16],
    [6,7,7,3,9,0,8,18],
    [6,7,7,3,9,4,18,10]]

private theorem longThirteen23Targets26_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets26 emptyTrie=true := by decide

private def longThirteen23Targets27 : List (List Nat) := [[6,7,7,3,9,4,18,11],
    [6,7,7,3,9,4,18,13],
    [6,7,7,3,9,4,18,15],
    [6,7,7,3,9,4,18,17],
    [7,3,3,1,11,2,0,9],
    [7,3,3,1,11,2,0,14],
    [7,3,3,1,11,6,10,14],
    [7,3,3,1,15,12,0,4],
    [7,3,3,1,15,16,10,4],
    [7,3,3,1,15,16,10,9],
    [7,3,3,6,1,2,10,14],
    [7,3,3,6,1,7,0,9]]

private theorem longThirteen23Targets27_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets27 emptyTrie=true := by decide

private def longThirteen23Targets28 : List (List Nat) := [[7,3,3,6,1,7,0,14],
    [7,3,3,6,5,12,10,4],
    [7,3,3,6,5,12,10,9],
    [7,3,3,6,5,17,0,4],
    [7,3,7,11,10,12,0,4],
    [7,3,7,11,10,16,10,4],
    [7,3,7,11,10,16,10,9],
    [7,3,7,11,15,2,0,9],
    [7,3,7,11,15,2,0,14],
    [7,3,7,11,15,6,10,14],
    [7,3,7,16,0,12,10,4],
    [7,3,7,16,0,12,10,9]]

private theorem longThirteen23Targets28_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets28 emptyTrie=true := by decide

private def longThirteen23Targets29 : List (List Nat) := [[7,3,7,16,0,17,0,4],
    [7,3,7,16,5,2,10,14],
    [7,3,7,16,5,7,0,9],
    [7,3,7,16,5,7,0,14],
    [7,7,13,1,1,2,10,14],
    [7,7,13,1,1,7,0,9],
    [7,7,13,1,1,7,0,14],
    [7,7,13,1,5,12,10,4],
    [7,7,13,1,5,12,10,9],
    [7,7,13,1,5,17,0,4],
    [7,7,13,5,11,2,0,9],
    [7,7,13,5,11,2,0,14]]

private theorem longThirteen23Targets29_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets29 emptyTrie=true := by decide

private def longThirteen23Targets30 : List (List Nat) := [[7,7,13,5,11,6,10,14],
    [7,7,13,5,15,12,0,4],
    [7,7,13,5,15,16,10,4],
    [7,7,13,5,15,16,10,9],
    [7,7,17,11,0,12,10,4],
    [7,7,17,11,0,12,10,9],
    [7,7,17,11,0,17,0,4],
    [7,7,17,11,5,2,10,14],
    [7,7,17,11,5,7,0,9],
    [7,7,17,11,5,7,0,14],
    [7,7,17,15,10,12,0,4],
    [7,7,17,15,10,16,10,4]]

private theorem longThirteen23Targets30_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets30 emptyTrie=true := by decide

private def longThirteen23Targets31 : List (List Nat) := [[7,7,17,15,10,16,10,9],
    [7,7,17,15,15,2,0,9],
    [7,7,17,15,15,2,0,14],
    [7,7,17,15,15,6,10,14]]

private theorem longThirteen23Targets31_check :
    inverseCheck tenThirteenPhase22Config longThirteen23Targets31 emptyTrie=true := by decide

private def longThirteen23TargetsAll : List (List Nat) := (((((longThirteen23Targets0++longThirteen23Targets1)++(longThirteen23Targets2++longThirteen23Targets3))++((longThirteen23Targets4++longThirteen23Targets5)++(longThirteen23Targets6++longThirteen23Targets7)))++(((longThirteen23Targets8++longThirteen23Targets9)++(longThirteen23Targets10++longThirteen23Targets11))++((longThirteen23Targets12++longThirteen23Targets13)++(longThirteen23Targets14++longThirteen23Targets15))))++((((longThirteen23Targets16++longThirteen23Targets17)++(longThirteen23Targets18++longThirteen23Targets19))++((longThirteen23Targets20++longThirteen23Targets21)++(longThirteen23Targets22++longThirteen23Targets23)))++(((longThirteen23Targets24++longThirteen23Targets25)++(longThirteen23Targets26++longThirteen23Targets27))++((longThirteen23Targets28++longThirteen23Targets29)++(longThirteen23Targets30++longThirteen23Targets31)))))

private theorem longThirteen23TargetsAll_eq :
    (trieWords 8 longThirteenPhase23Trie)=longThirteen23TargetsAll := by decide

theorem long_thirteen_phase22_empty_certificate :
    inverseCheck tenThirteenPhase22Config (trieWords 8 longThirteenPhase23Trie) emptyTrie=true := by
  rw [longThirteen23TargetsAll_eq]
  change inverseCheck tenThirteenPhase22Config (((((longThirteen23Targets0++longThirteen23Targets1)++(longThirteen23Targets2++longThirteen23Targets3))++((longThirteen23Targets4++longThirteen23Targets5)++(longThirteen23Targets6++longThirteen23Targets7)))++(((longThirteen23Targets8++longThirteen23Targets9)++(longThirteen23Targets10++longThirteen23Targets11))++((longThirteen23Targets12++longThirteen23Targets13)++(longThirteen23Targets14++longThirteen23Targets15))))++((((longThirteen23Targets16++longThirteen23Targets17)++(longThirteen23Targets18++longThirteen23Targets19))++((longThirteen23Targets20++longThirteen23Targets21)++(longThirteen23Targets22++longThirteen23Targets23)))++(((longThirteen23Targets24++longThirteen23Targets25)++(longThirteen23Targets26++longThirteen23Targets27))++((longThirteen23Targets28++longThirteen23Targets29)++(longThirteen23Targets30++longThirteen23Targets31))))) emptyTrie=true
  exact (inverse_check_append tenThirteenPhase22Config ((((longThirteen23Targets0++longThirteen23Targets1)++(longThirteen23Targets2++longThirteen23Targets3))++((longThirteen23Targets4++longThirteen23Targets5)++(longThirteen23Targets6++longThirteen23Targets7)))++(((longThirteen23Targets8++longThirteen23Targets9)++(longThirteen23Targets10++longThirteen23Targets11))++((longThirteen23Targets12++longThirteen23Targets13)++(longThirteen23Targets14++longThirteen23Targets15)))) ((((longThirteen23Targets16++longThirteen23Targets17)++(longThirteen23Targets18++longThirteen23Targets19))++((longThirteen23Targets20++longThirteen23Targets21)++(longThirteen23Targets22++longThirteen23Targets23)))++(((longThirteen23Targets24++longThirteen23Targets25)++(longThirteen23Targets26++longThirteen23Targets27))++((longThirteen23Targets28++longThirteen23Targets29)++(longThirteen23Targets30++longThirteen23Targets31)))) emptyTrie
      (inverse_check_append tenThirteenPhase22Config (((longThirteen23Targets0++longThirteen23Targets1)++(longThirteen23Targets2++longThirteen23Targets3))++((longThirteen23Targets4++longThirteen23Targets5)++(longThirteen23Targets6++longThirteen23Targets7))) (((longThirteen23Targets8++longThirteen23Targets9)++(longThirteen23Targets10++longThirteen23Targets11))++((longThirteen23Targets12++longThirteen23Targets13)++(longThirteen23Targets14++longThirteen23Targets15))) emptyTrie
      (inverse_check_append tenThirteenPhase22Config ((longThirteen23Targets0++longThirteen23Targets1)++(longThirteen23Targets2++longThirteen23Targets3)) ((longThirteen23Targets4++longThirteen23Targets5)++(longThirteen23Targets6++longThirteen23Targets7)) emptyTrie
      (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets0++longThirteen23Targets1) (longThirteen23Targets2++longThirteen23Targets3) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets0 longThirteen23Targets1 emptyTrie
      longThirteen23Targets0_check longThirteen23Targets1_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets2 longThirteen23Targets3 emptyTrie
      longThirteen23Targets2_check longThirteen23Targets3_check)) (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets4++longThirteen23Targets5) (longThirteen23Targets6++longThirteen23Targets7) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets4 longThirteen23Targets5 emptyTrie
      longThirteen23Targets4_check longThirteen23Targets5_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets6 longThirteen23Targets7 emptyTrie
      longThirteen23Targets6_check longThirteen23Targets7_check))) (inverse_check_append tenThirteenPhase22Config ((longThirteen23Targets8++longThirteen23Targets9)++(longThirteen23Targets10++longThirteen23Targets11)) ((longThirteen23Targets12++longThirteen23Targets13)++(longThirteen23Targets14++longThirteen23Targets15)) emptyTrie
      (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets8++longThirteen23Targets9) (longThirteen23Targets10++longThirteen23Targets11) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets8 longThirteen23Targets9 emptyTrie
      longThirteen23Targets8_check longThirteen23Targets9_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets10 longThirteen23Targets11 emptyTrie
      longThirteen23Targets10_check longThirteen23Targets11_check)) (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets12++longThirteen23Targets13) (longThirteen23Targets14++longThirteen23Targets15) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets12 longThirteen23Targets13 emptyTrie
      longThirteen23Targets12_check longThirteen23Targets13_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets14 longThirteen23Targets15 emptyTrie
      longThirteen23Targets14_check longThirteen23Targets15_check)))) (inverse_check_append tenThirteenPhase22Config (((longThirteen23Targets16++longThirteen23Targets17)++(longThirteen23Targets18++longThirteen23Targets19))++((longThirteen23Targets20++longThirteen23Targets21)++(longThirteen23Targets22++longThirteen23Targets23))) (((longThirteen23Targets24++longThirteen23Targets25)++(longThirteen23Targets26++longThirteen23Targets27))++((longThirteen23Targets28++longThirteen23Targets29)++(longThirteen23Targets30++longThirteen23Targets31))) emptyTrie
      (inverse_check_append tenThirteenPhase22Config ((longThirteen23Targets16++longThirteen23Targets17)++(longThirteen23Targets18++longThirteen23Targets19)) ((longThirteen23Targets20++longThirteen23Targets21)++(longThirteen23Targets22++longThirteen23Targets23)) emptyTrie
      (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets16++longThirteen23Targets17) (longThirteen23Targets18++longThirteen23Targets19) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets16 longThirteen23Targets17 emptyTrie
      longThirteen23Targets16_check longThirteen23Targets17_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets18 longThirteen23Targets19 emptyTrie
      longThirteen23Targets18_check longThirteen23Targets19_check)) (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets20++longThirteen23Targets21) (longThirteen23Targets22++longThirteen23Targets23) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets20 longThirteen23Targets21 emptyTrie
      longThirteen23Targets20_check longThirteen23Targets21_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets22 longThirteen23Targets23 emptyTrie
      longThirteen23Targets22_check longThirteen23Targets23_check))) (inverse_check_append tenThirteenPhase22Config ((longThirteen23Targets24++longThirteen23Targets25)++(longThirteen23Targets26++longThirteen23Targets27)) ((longThirteen23Targets28++longThirteen23Targets29)++(longThirteen23Targets30++longThirteen23Targets31)) emptyTrie
      (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets24++longThirteen23Targets25) (longThirteen23Targets26++longThirteen23Targets27) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets24 longThirteen23Targets25 emptyTrie
      longThirteen23Targets24_check longThirteen23Targets25_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets26 longThirteen23Targets27 emptyTrie
      longThirteen23Targets26_check longThirteen23Targets27_check)) (inverse_check_append tenThirteenPhase22Config (longThirteen23Targets28++longThirteen23Targets29) (longThirteen23Targets30++longThirteen23Targets31) emptyTrie
      (inverse_check_append tenThirteenPhase22Config longThirteen23Targets28 longThirteen23Targets29 emptyTrie
      longThirteen23Targets28_check longThirteen23Targets29_check) (inverse_check_append tenThirteenPhase22Config longThirteen23Targets30 longThirteen23Targets31 emptyTrie
      longThirteen23Targets30_check longThirteen23Targets31_check)))))

#print axioms long_thirteen_phase26_certificate
#print axioms long_thirteen_phase24_certificate
#print axioms long_thirteen_phase22_empty_certificate


end UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenTables
