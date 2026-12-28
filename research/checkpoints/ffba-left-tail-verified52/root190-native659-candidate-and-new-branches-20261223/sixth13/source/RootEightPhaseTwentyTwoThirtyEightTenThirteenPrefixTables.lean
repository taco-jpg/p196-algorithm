import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenThirteenBadEightTables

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


def longThirteenPhase39Targets : List (List Nat) := [[11,6,11,13,10,13,9,9,9],
    [11,6,11,13,10,13,9,9,10],
    [11,6,11,13,10,13,9,9,11],
    [11,6,11,13,10,13,9,9,12],
    [11,6,11,13,10,13,9,9,13],
    [11,6,11,13,10,13,9,9,14],
    [11,6,11,13,10,13,9,9,15],
    [11,6,11,13,10,13,9,9,16],
    [11,6,11,13,10,13,9,9,17],
    [11,6,11,13,10,13,9,9,18]]

def longThirteenPhase37Trie : DigitTrie := .node false [(6, .node false [(6, .node false [(8, .node false [(12, .node false [(12, .node false [(3, .node false [(10, .node false [(13, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(15, .node false [(3, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(8, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])])]),(8, .node false [(0, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(18, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(5, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])])])]),(16, .node false [(13, .node false [(10, .node false [(3, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(8, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(14, .node false [(13, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])]),(18, .node false [(0, .node false [(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(8, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(4, .node false [(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(18, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])])])])])])])])]

def longThirteenPhase35Trie : DigitTrie := .node false [(7, .node false [(5, .node false [(2, .node false [(11, .node false [(18, .node false [(11, .node false [(2, .node false [(0, .node false [(2, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(4, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(8, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])])]),(6, .node false [(9, .node false [(16, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(18, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(10, .node false [(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(3, .node false [(9, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(14, .node false [(16, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])]),(13, .node false [(2, .node false [(12, .node false [(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])])]),(14, .node false [(2, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(6, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(9, .node false [(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(16, .node false [(11, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(14, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])]),(16, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(18, .node false [(12, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(16, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])])]),(7, .node false [(2, .node false [(2, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])])]),(4, .node false [(2, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])]),(6, .node false [(9, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(12, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(14, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(16, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(8, .node false [(12, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(17, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])]),(15, .node false [(16, .node false [(9, .node false [(11, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(13, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(16, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(14, .node false [(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])])])]),(17, .node false [(12, .node false [(11, .node false [(11, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(16, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(9, .node true [])])]),(13, .node false [(12, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(16, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(16, .node false [(1, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(4, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true [])]),(6, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(9, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(9, .node true [])])]),(18, .node false [(2, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(6, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])])])]),(17, .node false [(1, .node false [(12, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(16, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(3, .node false [(9, .node false [(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(12, .node false [(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(14, .node false [(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(17, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(6, .node false [(2, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(4, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])])]),(8, .node false [(2, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])])])])])])])])])])]

def longThirteenPhase35Targets : List (List Nat) := [[7,5,2,11,18,11,2,0,2],
    [7,5,2,11,18,11,2,0,4],
    [7,5,2,11,18,11,2,0,6],
    [7,5,2,11,18,11,2,0,8],
    [7,5,2,11,18,11,6,9,16],
    [7,5,2,11,18,11,6,9,18],
    [7,5,2,11,18,11,6,10,1],
    [7,5,2,11,18,11,6,10,3],
    [7,5,2,11,18,11,6,10,6],
    [7,5,2,11,18,11,6,10,8],
    [7,5,2,11,18,11,6,14,16],
    [7,5,2,11,18,11,6,14,18],
    [7,5,2,11,18,13,2,12,1],
    [7,5,2,11,18,13,2,12,6],
    [7,5,2,11,18,13,2,14,2],
    [7,5,2,11,18,13,2,14,4],
    [7,5,2,11,18,13,2,14,6],
    [7,5,2,11,18,13,2,14,9],
    [7,5,2,11,18,13,2,16,11],
    [7,5,2,11,18,13,2,16,14],
    [7,5,2,11,18,13,2,16,16],
    [7,5,2,11,18,13,2,18,12],
    [7,5,2,11,18,13,2,18,16],
    [7,5,2,11,18,13,7,2,2],
    [7,5,2,11,18,13,7,2,6],
    [7,5,2,11,18,13,7,4,2],
    [7,5,2,11,18,13,7,4,4],
    [7,5,2,11,18,13,7,4,7],
    [7,5,2,11,18,13,7,6,9],
    [7,5,2,11,18,13,7,6,12],
    [7,5,2,11,18,13,7,6,14],
    [7,5,2,11,18,13,7,6,16],
    [7,5,2,11,18,13,7,8,12],
    [7,5,2,11,18,13,7,8,17],
    [7,5,2,11,18,15,16,9,11],
    [7,5,2,11,18,15,16,9,13],
    [7,5,2,11,18,15,16,9,16],
    [7,5,2,11,18,15,16,9,18],
    [7,5,2,11,18,15,16,14,6],
    [7,5,2,11,18,15,16,14,8],
    [7,5,2,11,18,17,12,11,11],
    [7,5,2,11,18,17,12,11,16],
    [7,5,2,11,18,17,12,13,12],
    [7,5,2,11,18,17,12,13,14],
    [7,5,2,11,18,17,12,13,16],
    [7,5,2,11,18,17,12,16,1],
    [7,5,2,11,18,17,12,16,4],
    [7,5,2,11,18,17,12,16,6],
    [7,5,2,11,18,17,12,16,9],
    [7,5,2,11,18,17,12,18,2],
    [7,5,2,11,18,17,12,18,6],
    [7,5,2,11,18,17,17,1,12],
    [7,5,2,11,18,17,17,1,16],
    [7,5,2,11,18,17,17,3,9],
    [7,5,2,11,18,17,17,3,12],
    [7,5,2,11,18,17,17,3,14],
    [7,5,2,11,18,17,17,3,17],
    [7,5,2,11,18,17,17,6,2],
    [7,5,2,11,18,17,17,6,4],
    [7,5,2,11,18,17,17,6,6],
    [7,5,2,11,18,17,17,8,2],
    [7,5,2,11,18,17,17,8,7]]

def longThirteenPhase33Trie : DigitTrie := .node false [(12, .node false [(9, .node false [(10, .node false [(14, .node false [(4, .node false [(1, .node false [(0, .node false [(0, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(2, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(6, .node false [(13, .node false [(0, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])])]),(2, .node false [(1, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(17, .node true [])]),(11, .node false [(12, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(7, .node true [])]),(16, .node false [(2, .node true []),(7, .node true []),(8, .node true [])]),(17, .node false [(3, .node true []),(7, .node true [])])]),(6, .node false [(0, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(1, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(6, .node false [(3, .node true []),(7, .node true []),(9, .node true [])]),(7, .node false [(3, .node true []),(8, .node true [])])])]),(4, .node false [(2, .node false [(3, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(4, .node false [(11, .node true []),(12, .node true []),(13, .node true [])]),(8, .node false [(2, .node true []),(6, .node true []),(9, .node true [])]),(9, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(6, .node false [(13, .node false [(11, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(18, .node false [(1, .node true []),(6, .node true []),(8, .node true [])])])])]),(9, .node false [(0, .node false [(12, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])]),(16, .node false [(12, .node false [(9, .node true []),(10, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])]),(1, .node false [(11, .node false [(10, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(7, .node true [])]),(11, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(12, .node false [(3, .node true []),(7, .node true [])]),(14, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(17, .node true [])]),(15, .node false [(12, .node true []),(17, .node true []),(18, .node true [])]),(16, .node false [(13, .node true []),(17, .node true [])])]),(16, .node false [(0, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(1, .node false [(3, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(2, .node false [(3, .node true []),(8, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(5, .node false [(13, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])])])]),(3, .node false [(12, .node false [(3, .node false [(2, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(4, .node false [(1, .node true []),(2, .node true []),(3, .node true [])]),(7, .node false [(12, .node true []),(16, .node true [])]),(8, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(9, .node false [(1, .node true []),(2, .node true []),(3, .node true [])])]),(16, .node false [(13, .node false [(1, .node true []),(4, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(17, .node false [(11, .node true []),(16, .node true []),(18, .node true [])]),(18, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])])])])])]),(18, .node false [(18, .node false [(10, .node false [(9, .node false [(9, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(11, .node false [(12, .node false [(9, .node true []),(10, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(16, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])]),(11, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(1, .node false [(3, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(2, .node false [(3, .node true []),(8, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(5, .node false [(13, .node true []),(17, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])])]),(15, .node false [(10, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(7, .node true [])]),(11, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(12, .node false [(3, .node true []),(7, .node true [])]),(14, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(17, .node true [])]),(15, .node false [(12, .node true []),(17, .node true []),(18, .node true [])]),(16, .node false [(13, .node true []),(17, .node true [])])])]),(13, .node false [(11, .node false [(13, .node false [(1, .node true []),(4, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(1, .node true []),(2, .node true []),(3, .node true [])]),(17, .node false [(11, .node true []),(16, .node true []),(18, .node true [])]),(18, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])])]),(16, .node false [(3, .node false [(2, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(7, .node false [(12, .node true []),(16, .node true [])]),(8, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])])]),(15, .node false [(1, .node false [(13, .node false [(0, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])]),(4, .node false [(4, .node false [(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(6, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(9, .node false [(4, .node false [(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(9, .node false [(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])]),(16, .node false [(1, .node false [(0, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true [])]),(1, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true [])]),(6, .node false [(3, .node true []),(7, .node true []),(9, .node true [])]),(7, .node false [(3, .node true []),(8, .node true [])])]),(5, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(17, .node true [])]),(11, .node false [(12, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(7, .node true [])]),(16, .node false [(2, .node true []),(7, .node true []),(8, .node true [])]),(17, .node false [(3, .node true []),(7, .node true [])])])]),(18, .node false [(1, .node false [(9, .node false [(11, .node true []),(12, .node true []),(13, .node true [])]),(13, .node false [(11, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true [])]),(18, .node false [(1, .node true []),(6, .node true []),(8, .node true [])])]),(6, .node false [(3, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(8, .node false [(2, .node true []),(6, .node true []),(9, .node true [])]),(9, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])])])])])])]

def longThirteenPhase31Trie : DigitTrie := .node false [(4, .node false [(0, .node false [(9, .node false [(9, .node false [(9, .node false [(10, .node false [(13, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])]),(18, .node false [(0, .node false [(4, .node true []),(9, .node true [])])])]),(12, .node false [(3, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(7, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(13, .node false [(1, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(5, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])])])]),(14, .node false [(10, .node false [(3, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])]),(8, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])])]),(11, .node false [(13, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])]),(17, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])]),(12, .node false [(9, .node false [(11, .node false [(0, .node true []),(5, .node true [])]),(13, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(15, .node false [(10, .node true []),(15, .node true [])]),(17, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(11, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])]),(15, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])])])]),(12, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(1, .node false [(0, .node true []),(5, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(7, .node false [(3, .node true []),(8, .node true []),(12, .node true []),(13, .node true []),(17, .node true []),(18, .node true [])])]),(3, .node false [(3, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(8, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])]),(9, .node false [(0, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(11, .node false [(0, .node true []),(4, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(13, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(9, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(17, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])])]),(2, .node false [(13, .node false [(10, .node true []),(14, .node true []),(15, .node true [])]),(18, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])])])]),(14, .node false [(14, .node false [(0, .node false [(4, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])]),(8, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])])]),(1, .node false [(13, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(18, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])])]),(2, .node false [(10, .node false [(1, .node false [(1, .node true []),(5, .node true [])]),(3, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(5, .node false [(11, .node true []),(15, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(11, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(16, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])])])])]),(14, .node false [(12, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(10, .node true []),(15, .node true [])]),(2, .node false [(3, .node true []),(8, .node true []),(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(7, .node true []),(8, .node true [])])]),(13, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])])])]),(14, .node false [(4, .node false [(0, .node false [(14, .node false [(0, .node false [(4, .node true []),(9, .node true [])])]),(18, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])])]),(2, .node false [(3, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(8, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])])]),(3, .node false [(0, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(3, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(1, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])]),(6, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])])]),(9, .node false [(0, .node false [(4, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])]),(8, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])])]),(1, .node false [(13, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(18, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])])]),(2, .node false [(10, .node false [(1, .node false [(1, .node true []),(5, .node true [])]),(3, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(5, .node false [(11, .node true []),(15, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(11, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(16, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])])])])])]),(5, .node false [(9, .node false [(2, .node false [(16, .node false [(14, .node false [(0, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(11, .node false [(0, .node true []),(4, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(13, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(9, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(17, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])])]),(2, .node false [(13, .node false [(10, .node true []),(14, .node true []),(15, .node true [])]),(18, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])])])]),(7, .node false [(6, .node false [(9, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(10, .node true []),(15, .node true [])]),(2, .node false [(3, .node true []),(8, .node true []),(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(7, .node true []),(8, .node true [])])]),(13, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(14, .node false [(10, .node false [(10, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(12, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true [])]),(14, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(15, .node false [(0, .node true []),(4, .node true []),(9, .node true [])]),(16, .node false [(13, .node true []),(17, .node true [])]),(17, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])])]),(12, .node false [(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(17, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])])])])]),(9, .node false [(9, .node false [(0, .node false [(14, .node false [(0, .node false [(4, .node true []),(9, .node true [])])]),(18, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])])]),(2, .node false [(3, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(8, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])])]),(3, .node false [(0, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(3, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(1, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])]),(6, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(5, .node false [(4, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])]),(8, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])])]),(6, .node false [(13, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(18, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])])]),(7, .node false [(9, .node false [(16, .node false [(0, .node true []),(5, .node true [])]),(18, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])]),(10, .node false [(1, .node false [(1, .node true []),(5, .node true [])]),(3, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(5, .node false [(11, .node true []),(15, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(11, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(14, .node false [(15, .node false [(10, .node true []),(15, .node true [])]),(17, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(16, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])])])])])])]),(8, .node false [(10, .node false [(14, .node false [(2, .node false [(6, .node false [(9, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(10, .node true []),(15, .node true [])]),(2, .node false [(3, .node true []),(8, .node true []),(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(7, .node true []),(8, .node true [])])]),(13, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(14, .node false [(10, .node false [(10, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(12, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true [])]),(14, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(15, .node false [(0, .node true []),(4, .node true []),(9, .node true [])]),(16, .node false [(13, .node true []),(17, .node true [])]),(17, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])])]),(12, .node false [(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(17, .node false [(10, .node true []),(14, .node true []),(15, .node true [])])])])])]),(4, .node false [(4, .node false [(10, .node false [(13, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])]),(18, .node false [(0, .node false [(4, .node true []),(9, .node true [])])])]),(12, .node false [(3, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(7, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(13, .node false [(1, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(5, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])])])])]),(9, .node false [(4, .node false [(0, .node false [(14, .node false [(0, .node false [(4, .node true []),(9, .node true [])])]),(18, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])])]),(2, .node false [(3, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(8, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])])]),(3, .node false [(0, .node false [(1, .node false [(11, .node true []),(15, .node true [])]),(3, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(6, .node false [(1, .node true []),(5, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(1, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])]),(6, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])])]),(9, .node false [(0, .node false [(4, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])]),(8, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])])]),(1, .node false [(13, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(18, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])])]),(2, .node false [(10, .node false [(1, .node false [(1, .node true []),(5, .node true [])]),(3, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(5, .node false [(11, .node true []),(15, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])]),(11, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(16, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])])])])]),(18, .node false [(12, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(10, .node true []),(15, .node true [])]),(2, .node false [(3, .node true []),(8, .node true []),(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(7, .node true []),(8, .node true [])])]),(13, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])])])]),(16, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(1, .node false [(0, .node true []),(5, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(7, .node false [(3, .node true []),(8, .node true []),(12, .node true []),(13, .node true []),(17, .node true []),(18, .node true [])])]),(3, .node false [(3, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(8, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])]),(9, .node false [(0, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(11, .node false [(0, .node true []),(4, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(13, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(9, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(17, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])])]),(2, .node false [(13, .node false [(10, .node true []),(14, .node true []),(15, .node true [])]),(18, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])])])]),(18, .node false [(18, .node false [(10, .node false [(3, .node false [(10, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(8, .node true [])])]),(8, .node false [(0, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(9, .node true [])])])]),(11, .node false [(13, .node false [(2, .node false [(10, .node true []),(11, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])])]),(17, .node false [(12, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(15, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])]),(12, .node false [(9, .node false [(11, .node false [(0, .node true []),(5, .node true [])]),(13, .node false [(0, .node true []),(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(15, .node false [(10, .node true []),(15, .node true [])]),(17, .node false [(10, .node true []),(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])])]),(11, .node false [(0, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(2, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(4, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(7, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])]),(15, .node false [(10, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(12, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(14, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(17, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])]),(14, .node false [(13, .node false [(10, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(18, .node true [])])]),(18, .node false [(0, .node false [(4, .node true []),(9, .node true [])])])]),(16, .node false [(3, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true []),(6, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])])]),(7, .node false [(13, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])]),(17, .node false [(1, .node false [(0, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(5, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])]),(4, .node false [(6, .node false [(1, .node true []),(5, .node true [])]),(8, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])]),(5, .node false [(10, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])]),(13, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(15, .node false [(1, .node true []),(2, .node true []),(3, .node true []),(6, .node true []),(7, .node true [])]),(17, .node false [(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])])]),(9, .node false [(5, .node false [(11, .node true []),(15, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])])])])])])]),(15, .node false [(8, .node false [(12, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(1, .node false [(0, .node true []),(5, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(7, .node true []),(8, .node true [])]),(5, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true []),(15, .node true [])]),(7, .node false [(3, .node true []),(8, .node true []),(12, .node true []),(13, .node true []),(17, .node true []),(18, .node true [])])]),(3, .node false [(3, .node false [(10, .node true []),(11, .node true []),(15, .node true [])]),(8, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(5, .node true [])])])]),(9, .node false [(0, .node false [(10, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(11, .node false [(0, .node true []),(4, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])]),(13, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(9, .node true [])]),(15, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(3, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(8, .node true []),(9, .node true []),(10, .node true []),(14, .node true [])]),(17, .node false [(3, .node true []),(7, .node true []),(12, .node true []),(13, .node true []),(16, .node true []),(17, .node true [])])]),(2, .node false [(13, .node false [(10, .node true []),(14, .node true []),(15, .node true [])]),(18, .node false [(0, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])])])])]),(17, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node false [(0, .node true []),(1, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(10, .node true []),(15, .node true [])]),(2, .node false [(3, .node true []),(8, .node true []),(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(17, .node true []),(18, .node true [])]),(4, .node false [(10, .node true []),(11, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(5, .node false [(0, .node true []),(4, .node true []),(5, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])]),(7, .node false [(2, .node true []),(3, .node true []),(7, .node true []),(8, .node true [])])]),(13, .node false [(3, .node false [(0, .node true []),(1, .node true []),(5, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(11, .node true []),(14, .node true []),(15, .node true [])])])])])])])])])]

theorem long_thirteen_phase38_certificate :
    inverseCheck tenThirteenPhase38Config (longThirteenPhase39Targets) longThirteenPhase37Trie=true := by decide

private def longThirteen37Targets0 : List (List Nat) := [[8,6,6,8,12,12,3,10,13,10],
    [8,6,6,8,12,12,3,10,13,11],
    [8,6,6,8,12,12,3,10,13,12],
    [8,6,6,8,12,12,3,10,13,13],
    [8,6,6,8,12,12,3,10,13,14],
    [8,6,6,8,12,12,3,10,13,15],
    [8,6,6,8,12,12,3,10,13,16],
    [8,6,6,8,12,12,3,10,13,17],
    [8,6,6,8,12,12,3,10,13,18],
    [8,6,6,8,12,12,3,10,18,0],
    [8,6,6,8,12,12,3,10,18,1],
    [8,6,6,8,12,12,3,10,18,2]]

private theorem longThirteen37Targets0_check :
    inverseCheck phase36Config longThirteen37Targets0 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets1 : List (List Nat) := [[8,6,6,8,12,12,3,10,18,3],
    [8,6,6,8,12,12,3,10,18,4],
    [8,6,6,8,12,12,3,10,18,5],
    [8,6,6,8,12,12,3,10,18,6],
    [8,6,6,8,12,12,3,10,18,7],
    [8,6,6,8,12,12,3,10,18,8],
    [8,6,6,8,12,12,3,15,3,9],
    [8,6,6,8,12,12,3,15,3,10],
    [8,6,6,8,12,12,3,15,3,11],
    [8,6,6,8,12,12,3,15,3,12],
    [8,6,6,8,12,12,3,15,3,13],
    [8,6,6,8,12,12,3,15,3,14]]

private theorem longThirteen37Targets1_check :
    inverseCheck phase36Config longThirteen37Targets1 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets2 : List (List Nat) := [[8,6,6,8,12,12,3,15,3,15],
    [8,6,6,8,12,12,3,15,3,16],
    [8,6,6,8,12,12,3,15,3,17],
    [8,6,6,8,12,12,3,15,3,18],
    [8,6,6,8,12,12,3,15,8,0],
    [8,6,6,8,12,12,3,15,8,1],
    [8,6,6,8,12,12,3,15,8,2],
    [8,6,6,8,12,12,3,15,8,3],
    [8,6,6,8,12,12,3,15,8,4],
    [8,6,6,8,12,12,3,15,8,5],
    [8,6,6,8,12,12,3,15,8,6],
    [8,6,6,8,12,12,3,15,8,7]]

private theorem longThirteen37Targets2_check :
    inverseCheck phase36Config longThirteen37Targets2 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets3 : List (List Nat) := [[8,6,6,8,12,12,3,15,8,8],
    [8,6,6,8,12,12,3,15,8,9],
    [8,6,6,8,12,12,8,0,14,0],
    [8,6,6,8,12,12,8,0,14,1],
    [8,6,6,8,12,12,8,0,14,2],
    [8,6,6,8,12,12,8,0,14,3],
    [8,6,6,8,12,12,8,0,14,4],
    [8,6,6,8,12,12,8,0,14,5],
    [8,6,6,8,12,12,8,0,14,6],
    [8,6,6,8,12,12,8,0,14,7],
    [8,6,6,8,12,12,8,0,14,8],
    [8,6,6,8,12,12,8,0,14,9]]

private theorem longThirteen37Targets3_check :
    inverseCheck phase36Config longThirteen37Targets3 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets4 : List (List Nat) := [[8,6,6,8,12,12,8,0,18,10],
    [8,6,6,8,12,12,8,0,18,11],
    [8,6,6,8,12,12,8,0,18,12],
    [8,6,6,8,12,12,8,0,18,13],
    [8,6,6,8,12,12,8,0,18,14],
    [8,6,6,8,12,12,8,0,18,15],
    [8,6,6,8,12,12,8,0,18,16],
    [8,6,6,8,12,12,8,0,18,17],
    [8,6,6,8,12,12,8,0,18,18],
    [8,6,6,8,12,12,8,5,4,0],
    [8,6,6,8,12,12,8,5,4,1],
    [8,6,6,8,12,12,8,5,4,2]]

private theorem longThirteen37Targets4_check :
    inverseCheck phase36Config longThirteen37Targets4 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets5 : List (List Nat) := [[8,6,6,8,12,12,8,5,4,3],
    [8,6,6,8,12,12,8,5,4,4],
    [8,6,6,8,12,12,8,5,4,5],
    [8,6,6,8,12,12,8,5,4,6],
    [8,6,6,8,12,12,8,5,4,7],
    [8,6,6,8,12,12,8,5,4,8],
    [8,6,6,8,12,12,8,5,4,9],
    [8,6,6,8,12,12,8,5,8,10],
    [8,6,6,8,12,12,8,5,8,11],
    [8,6,6,8,12,12,8,5,8,12],
    [8,6,6,8,12,12,8,5,8,13],
    [8,6,6,8,12,12,8,5,8,14]]

private theorem longThirteen37Targets5_check :
    inverseCheck phase36Config longThirteen37Targets5 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets6 : List (List Nat) := [[8,6,6,8,12,12,8,5,8,15],
    [8,6,6,8,12,12,8,5,8,16],
    [8,6,6,8,12,12,8,5,8,17],
    [8,6,6,8,12,12,8,5,8,18],
    [8,6,6,8,12,16,13,10,3,9],
    [8,6,6,8,12,16,13,10,3,10],
    [8,6,6,8,12,16,13,10,3,11],
    [8,6,6,8,12,16,13,10,3,12],
    [8,6,6,8,12,16,13,10,3,13],
    [8,6,6,8,12,16,13,10,3,14],
    [8,6,6,8,12,16,13,10,3,15],
    [8,6,6,8,12,16,13,10,3,16]]

private theorem longThirteen37Targets6_check :
    inverseCheck phase36Config longThirteen37Targets6 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets7 : List (List Nat) := [[8,6,6,8,12,16,13,10,3,17],
    [8,6,6,8,12,16,13,10,3,18],
    [8,6,6,8,12,16,13,10,8,0],
    [8,6,6,8,12,16,13,10,8,1],
    [8,6,6,8,12,16,13,10,8,2],
    [8,6,6,8,12,16,13,10,8,3],
    [8,6,6,8,12,16,13,10,8,4],
    [8,6,6,8,12,16,13,10,8,5],
    [8,6,6,8,12,16,13,10,8,6],
    [8,6,6,8,12,16,13,10,8,7],
    [8,6,6,8,12,16,13,10,8,8],
    [8,6,6,8,12,16,13,10,8,9]]

private theorem longThirteen37Targets7_check :
    inverseCheck phase36Config longThirteen37Targets7 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets8 : List (List Nat) := [[8,6,6,8,12,16,13,14,13,10],
    [8,6,6,8,12,16,13,14,13,11],
    [8,6,6,8,12,16,13,14,13,12],
    [8,6,6,8,12,16,13,14,13,13],
    [8,6,6,8,12,16,13,14,13,14],
    [8,6,6,8,12,16,13,14,13,15],
    [8,6,6,8,12,16,13,14,13,16],
    [8,6,6,8,12,16,13,14,13,17],
    [8,6,6,8,12,16,13,14,13,18],
    [8,6,6,8,12,16,13,14,18,0],
    [8,6,6,8,12,16,13,14,18,1],
    [8,6,6,8,12,16,13,14,18,2]]

private theorem longThirteen37Targets8_check :
    inverseCheck phase36Config longThirteen37Targets8 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets9 : List (List Nat) := [[8,6,6,8,12,16,13,14,18,3],
    [8,6,6,8,12,16,13,14,18,4],
    [8,6,6,8,12,16,13,14,18,5],
    [8,6,6,8,12,16,13,14,18,6],
    [8,6,6,8,12,16,13,14,18,7],
    [8,6,6,8,12,16,13,14,18,8],
    [8,6,6,8,12,16,18,0,4,0],
    [8,6,6,8,12,16,18,0,4,1],
    [8,6,6,8,12,16,18,0,4,2],
    [8,6,6,8,12,16,18,0,4,3],
    [8,6,6,8,12,16,18,0,4,4],
    [8,6,6,8,12,16,18,0,4,5]]

private theorem longThirteen37Targets9_check :
    inverseCheck phase36Config longThirteen37Targets9 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets10 : List (List Nat) := [[8,6,6,8,12,16,18,0,4,6],
    [8,6,6,8,12,16,18,0,4,7],
    [8,6,6,8,12,16,18,0,4,8],
    [8,6,6,8,12,16,18,0,4,9],
    [8,6,6,8,12,16,18,0,8,10],
    [8,6,6,8,12,16,18,0,8,11],
    [8,6,6,8,12,16,18,0,8,12],
    [8,6,6,8,12,16,18,0,8,13],
    [8,6,6,8,12,16,18,0,8,14],
    [8,6,6,8,12,16,18,0,8,15],
    [8,6,6,8,12,16,18,0,8,16],
    [8,6,6,8,12,16,18,0,8,17]]

private theorem longThirteen37Targets10_check :
    inverseCheck phase36Config longThirteen37Targets10 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets11 : List (List Nat) := [[8,6,6,8,12,16,18,0,8,18],
    [8,6,6,8,12,16,18,4,14,0],
    [8,6,6,8,12,16,18,4,14,1],
    [8,6,6,8,12,16,18,4,14,2],
    [8,6,6,8,12,16,18,4,14,3],
    [8,6,6,8,12,16,18,4,14,4],
    [8,6,6,8,12,16,18,4,14,5],
    [8,6,6,8,12,16,18,4,14,6],
    [8,6,6,8,12,16,18,4,14,7],
    [8,6,6,8,12,16,18,4,14,8],
    [8,6,6,8,12,16,18,4,14,9],
    [8,6,6,8,12,16,18,4,18,10]]

private theorem longThirteen37Targets11_check :
    inverseCheck phase36Config longThirteen37Targets11 longThirteenPhase35Trie=true := by decide

private def longThirteen37Targets12 : List (List Nat) := [[8,6,6,8,12,16,18,4,18,11],
    [8,6,6,8,12,16,18,4,18,12],
    [8,6,6,8,12,16,18,4,18,13],
    [8,6,6,8,12,16,18,4,18,14],
    [8,6,6,8,12,16,18,4,18,15],
    [8,6,6,8,12,16,18,4,18,16],
    [8,6,6,8,12,16,18,4,18,17],
    [8,6,6,8,12,16,18,4,18,18]]

private theorem longThirteen37Targets12_check :
    inverseCheck phase36Config longThirteen37Targets12 longThirteenPhase35Trie=true := by decide

private def longThirteen37TargetsAll : List (List Nat) := (((longThirteen37Targets0++(longThirteen37Targets1++longThirteen37Targets2))++(longThirteen37Targets3++(longThirteen37Targets4++longThirteen37Targets5)))++((longThirteen37Targets6++(longThirteen37Targets7++longThirteen37Targets8))++((longThirteen37Targets9++longThirteen37Targets10)++(longThirteen37Targets11++longThirteen37Targets12))))

private theorem longThirteen37TargetsAll_eq :
    ((trieWords 9 longThirteenPhase37Trie).map (8::·))=longThirteen37TargetsAll := by decide

theorem long_thirteen_phase36_certificate :
    inverseCheck phase36Config ((trieWords 9 longThirteenPhase37Trie).map (8::·)) longThirteenPhase35Trie=true := by
  rw [longThirteen37TargetsAll_eq]
  change inverseCheck phase36Config (((longThirteen37Targets0++(longThirteen37Targets1++longThirteen37Targets2))++(longThirteen37Targets3++(longThirteen37Targets4++longThirteen37Targets5)))++((longThirteen37Targets6++(longThirteen37Targets7++longThirteen37Targets8))++((longThirteen37Targets9++longThirteen37Targets10)++(longThirteen37Targets11++longThirteen37Targets12)))) longThirteenPhase35Trie=true
  exact (inverse_check_append phase36Config ((longThirteen37Targets0++(longThirteen37Targets1++longThirteen37Targets2))++(longThirteen37Targets3++(longThirteen37Targets4++longThirteen37Targets5))) ((longThirteen37Targets6++(longThirteen37Targets7++longThirteen37Targets8))++((longThirteen37Targets9++longThirteen37Targets10)++(longThirteen37Targets11++longThirteen37Targets12))) longThirteenPhase35Trie
      (inverse_check_append phase36Config (longThirteen37Targets0++(longThirteen37Targets1++longThirteen37Targets2)) (longThirteen37Targets3++(longThirteen37Targets4++longThirteen37Targets5)) longThirteenPhase35Trie
      (inverse_check_append phase36Config longThirteen37Targets0 (longThirteen37Targets1++longThirteen37Targets2) longThirteenPhase35Trie
      longThirteen37Targets0_check (inverse_check_append phase36Config longThirteen37Targets1 longThirteen37Targets2 longThirteenPhase35Trie
      longThirteen37Targets1_check longThirteen37Targets2_check)) (inverse_check_append phase36Config longThirteen37Targets3 (longThirteen37Targets4++longThirteen37Targets5) longThirteenPhase35Trie
      longThirteen37Targets3_check (inverse_check_append phase36Config longThirteen37Targets4 longThirteen37Targets5 longThirteenPhase35Trie
      longThirteen37Targets4_check longThirteen37Targets5_check))) (inverse_check_append phase36Config (longThirteen37Targets6++(longThirteen37Targets7++longThirteen37Targets8)) ((longThirteen37Targets9++longThirteen37Targets10)++(longThirteen37Targets11++longThirteen37Targets12)) longThirteenPhase35Trie
      (inverse_check_append phase36Config longThirteen37Targets6 (longThirteen37Targets7++longThirteen37Targets8) longThirteenPhase35Trie
      longThirteen37Targets6_check (inverse_check_append phase36Config longThirteen37Targets7 longThirteen37Targets8 longThirteenPhase35Trie
      longThirteen37Targets7_check longThirteen37Targets8_check)) (inverse_check_append phase36Config (longThirteen37Targets9++longThirteen37Targets10) (longThirteen37Targets11++longThirteen37Targets12) longThirteenPhase35Trie
      (inverse_check_append phase36Config longThirteen37Targets9 longThirteen37Targets10 longThirteenPhase35Trie
      longThirteen37Targets9_check longThirteen37Targets10_check) (inverse_check_append phase36Config longThirteen37Targets11 longThirteen37Targets12 longThirteenPhase35Trie
      longThirteen37Targets11_check longThirteen37Targets12_check))))

private def longThirteen35Targets0 : List (List Nat) := [[7,5,2,11,18,11,2,0,2],
    [7,5,2,11,18,11,2,0,4],
    [7,5,2,11,18,11,2,0,6],
    [7,5,2,11,18,11,2,0,8],
    [7,5,2,11,18,11,6,9,16],
    [7,5,2,11,18,11,6,9,18],
    [7,5,2,11,18,11,6,10,1],
    [7,5,2,11,18,11,6,10,3],
    [7,5,2,11,18,11,6,10,6],
    [7,5,2,11,18,11,6,10,8],
    [7,5,2,11,18,11,6,14,16],
    [7,5,2,11,18,11,6,14,18]]

private theorem longThirteen35Targets0_check :
    inverseCheck phase34Config longThirteen35Targets0 longThirteenPhase33Trie=true := by decide

private def longThirteen35Targets1 : List (List Nat) := [[7,5,2,11,18,13,2,12,1],
    [7,5,2,11,18,13,2,12,6],
    [7,5,2,11,18,13,2,14,2],
    [7,5,2,11,18,13,2,14,4],
    [7,5,2,11,18,13,2,14,6],
    [7,5,2,11,18,13,2,14,9],
    [7,5,2,11,18,13,2,16,11],
    [7,5,2,11,18,13,2,16,14],
    [7,5,2,11,18,13,2,16,16],
    [7,5,2,11,18,13,2,18,12],
    [7,5,2,11,18,13,2,18,16],
    [7,5,2,11,18,13,7,2,2]]

private theorem longThirteen35Targets1_check :
    inverseCheck phase34Config longThirteen35Targets1 longThirteenPhase33Trie=true := by decide

private def longThirteen35Targets2 : List (List Nat) := [[7,5,2,11,18,13,7,2,6],
    [7,5,2,11,18,13,7,4,2],
    [7,5,2,11,18,13,7,4,4],
    [7,5,2,11,18,13,7,4,7],
    [7,5,2,11,18,13,7,6,9],
    [7,5,2,11,18,13,7,6,12],
    [7,5,2,11,18,13,7,6,14],
    [7,5,2,11,18,13,7,6,16],
    [7,5,2,11,18,13,7,8,12],
    [7,5,2,11,18,13,7,8,17],
    [7,5,2,11,18,15,16,9,11],
    [7,5,2,11,18,15,16,9,13]]

private theorem longThirteen35Targets2_check :
    inverseCheck phase34Config longThirteen35Targets2 longThirteenPhase33Trie=true := by decide

private def longThirteen35Targets3 : List (List Nat) := [[7,5,2,11,18,15,16,9,16],
    [7,5,2,11,18,15,16,9,18],
    [7,5,2,11,18,15,16,14,6],
    [7,5,2,11,18,15,16,14,8],
    [7,5,2,11,18,17,12,11,11],
    [7,5,2,11,18,17,12,11,16],
    [7,5,2,11,18,17,12,13,12],
    [7,5,2,11,18,17,12,13,14],
    [7,5,2,11,18,17,12,13,16],
    [7,5,2,11,18,17,12,16,1],
    [7,5,2,11,18,17,12,16,4],
    [7,5,2,11,18,17,12,16,6]]

private theorem longThirteen35Targets3_check :
    inverseCheck phase34Config longThirteen35Targets3 longThirteenPhase33Trie=true := by decide

private def longThirteen35Targets4 : List (List Nat) := [[7,5,2,11,18,17,12,16,9],
    [7,5,2,11,18,17,12,18,2],
    [7,5,2,11,18,17,12,18,6],
    [7,5,2,11,18,17,17,1,12],
    [7,5,2,11,18,17,17,1,16],
    [7,5,2,11,18,17,17,3,9],
    [7,5,2,11,18,17,17,3,12],
    [7,5,2,11,18,17,17,3,14],
    [7,5,2,11,18,17,17,3,17],
    [7,5,2,11,18,17,17,6,2],
    [7,5,2,11,18,17,17,6,4],
    [7,5,2,11,18,17,17,6,6]]

private theorem longThirteen35Targets4_check :
    inverseCheck phase34Config longThirteen35Targets4 longThirteenPhase33Trie=true := by decide

private def longThirteen35Targets5 : List (List Nat) := [[7,5,2,11,18,17,17,8,2],
    [7,5,2,11,18,17,17,8,7]]

private theorem longThirteen35Targets5_check :
    inverseCheck phase34Config longThirteen35Targets5 longThirteenPhase33Trie=true := by decide

private def longThirteen35TargetsAll : List (List Nat) := ((longThirteen35Targets0++(longThirteen35Targets1++longThirteen35Targets2))++(longThirteen35Targets3++(longThirteen35Targets4++longThirteen35Targets5)))

private theorem longThirteen35TargetsAll_eq :
    (longThirteenPhase35Targets)=longThirteen35TargetsAll := by decide

theorem long_thirteen_phase34_certificate :
    inverseCheck phase34Config (longThirteenPhase35Targets) longThirteenPhase33Trie=true := by
  rw [longThirteen35TargetsAll_eq]
  change inverseCheck phase34Config ((longThirteen35Targets0++(longThirteen35Targets1++longThirteen35Targets2))++(longThirteen35Targets3++(longThirteen35Targets4++longThirteen35Targets5))) longThirteenPhase33Trie=true
  exact (inverse_check_append phase34Config (longThirteen35Targets0++(longThirteen35Targets1++longThirteen35Targets2)) (longThirteen35Targets3++(longThirteen35Targets4++longThirteen35Targets5)) longThirteenPhase33Trie
      (inverse_check_append phase34Config longThirteen35Targets0 (longThirteen35Targets1++longThirteen35Targets2) longThirteenPhase33Trie
      longThirteen35Targets0_check (inverse_check_append phase34Config longThirteen35Targets1 longThirteen35Targets2 longThirteenPhase33Trie
      longThirteen35Targets1_check longThirteen35Targets2_check)) (inverse_check_append phase34Config longThirteen35Targets3 (longThirteen35Targets4++longThirteen35Targets5) longThirteenPhase33Trie
      longThirteen35Targets3_check (inverse_check_append phase34Config longThirteen35Targets4 longThirteen35Targets5 longThirteenPhase33Trie
      longThirteen35Targets4_check longThirteen35Targets5_check)))

private def longThirteen33Targets0 : List (List Nat) := [[12,9,10,14,4,1,0,0,1],
    [12,9,10,14,4,1,0,0,2],
    [12,9,10,14,4,1,0,0,3],
    [12,9,10,14,4,1,0,0,4],
    [12,9,10,14,4,1,0,0,5],
    [12,9,10,14,4,1,0,0,6],
    [12,9,10,14,4,1,0,0,7],
    [12,9,10,14,4,1,0,0,8],
    [12,9,10,14,4,1,2,3,0],
    [12,9,10,14,4,1,2,3,1],
    [12,9,10,14,4,1,2,3,5],
    [12,9,10,14,4,1,2,7,9]]

private theorem longThirteen33Targets0_check :
    inverseCheck phase32Config longThirteen33Targets0 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets1 : List (List Nat) := [[12,9,10,14,4,1,2,7,10],
    [12,9,10,14,4,1,2,7,11],
    [12,9,10,14,4,1,2,7,14],
    [12,9,10,14,4,1,2,7,15],
    [12,9,10,14,4,1,6,13,0],
    [12,9,10,14,4,1,6,13,5],
    [12,9,10,14,4,1,6,17,9],
    [12,9,10,14,4,1,6,17,10],
    [12,9,10,14,4,1,6,17,14],
    [12,9,10,14,4,1,6,17,15],
    [12,9,10,14,4,2,1,10,10],
    [12,9,10,14,4,2,1,10,11]]

private theorem longThirteen33Targets1_check :
    inverseCheck phase32Config longThirteen33Targets1 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets2 : List (List Nat) := [[12,9,10,14,4,2,1,10,12],
    [12,9,10,14,4,2,1,10,14],
    [12,9,10,14,4,2,1,10,15],
    [12,9,10,14,4,2,1,10,17],
    [12,9,10,14,4,2,1,11,12],
    [12,9,10,14,4,2,1,11,14],
    [12,9,10,14,4,2,1,11,17],
    [12,9,10,14,4,2,1,11,18],
    [12,9,10,14,4,2,1,12,13],
    [12,9,10,14,4,2,1,12,17],
    [12,9,10,14,4,2,1,15,0],
    [12,9,10,14,4,2,1,15,1]]

private theorem longThirteen33Targets2_check :
    inverseCheck phase32Config longThirteen33Targets2 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets3 : List (List Nat) := [[12,9,10,14,4,2,1,15,2],
    [12,9,10,14,4,2,1,15,4],
    [12,9,10,14,4,2,1,15,5],
    [12,9,10,14,4,2,1,15,7],
    [12,9,10,14,4,2,1,16,2],
    [12,9,10,14,4,2,1,16,7],
    [12,9,10,14,4,2,1,16,8],
    [12,9,10,14,4,2,1,17,3],
    [12,9,10,14,4,2,1,17,7],
    [12,9,10,14,4,2,6,0,10],
    [12,9,10,14,4,2,6,0,11],
    [12,9,10,14,4,2,6,0,13]]

private theorem longThirteen33Targets3_check :
    inverseCheck phase32Config longThirteen33Targets3 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets4 : List (List Nat) := [[12,9,10,14,4,2,6,0,15],
    [12,9,10,14,4,2,6,0,16],
    [12,9,10,14,4,2,6,0,17],
    [12,9,10,14,4,2,6,1,9],
    [12,9,10,14,4,2,6,1,13],
    [12,9,10,14,4,2,6,1,14],
    [12,9,10,14,4,2,6,1,17],
    [12,9,10,14,4,2,6,2,13],
    [12,9,10,14,4,2,6,2,18],
    [12,9,10,14,4,2,6,5,0],
    [12,9,10,14,4,2,6,5,1],
    [12,9,10,14,4,2,6,5,3]]

private theorem longThirteen33Targets4_check :
    inverseCheck phase32Config longThirteen33Targets4 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets5 : List (List Nat) := [[12,9,10,14,4,2,6,5,5],
    [12,9,10,14,4,2,6,5,6],
    [12,9,10,14,4,2,6,5,7],
    [12,9,10,14,4,2,6,6,3],
    [12,9,10,14,4,2,6,6,7],
    [12,9,10,14,4,2,6,6,9],
    [12,9,10,14,4,2,6,7,3],
    [12,9,10,14,4,2,6,7,8],
    [12,9,10,14,4,4,2,3,9],
    [12,9,10,14,4,4,2,3,12],
    [12,9,10,14,4,4,2,3,14],
    [12,9,10,14,4,4,2,3,16]]

private theorem longThirteen33Targets5_check :
    inverseCheck phase32Config longThirteen33Targets5 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets6 : List (List Nat) := [[12,9,10,14,4,4,2,4,11],
    [12,9,10,14,4,4,2,4,12],
    [12,9,10,14,4,4,2,4,13],
    [12,9,10,14,4,4,2,8,2],
    [12,9,10,14,4,4,2,8,6],
    [12,9,10,14,4,4,2,8,9],
    [12,9,10,14,4,4,2,9,1],
    [12,9,10,14,4,4,2,9,2],
    [12,9,10,14,4,4,2,9,3],
    [12,9,10,14,4,4,2,9,6],
    [12,9,10,14,4,4,2,9,7],
    [12,9,10,14,4,4,2,9,8]]

private theorem longThirteen33Targets6_check :
    inverseCheck phase32Config longThirteen33Targets6 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets7 : List (List Nat) := [[12,9,10,14,4,4,6,13,11],
    [12,9,10,14,4,4,6,13,14],
    [12,9,10,14,4,4,6,13,16],
    [12,9,10,14,4,4,6,13,18],
    [12,9,10,14,4,4,6,18,1],
    [12,9,10,14,4,4,6,18,6],
    [12,9,10,14,4,4,6,18,8],
    [12,9,10,14,9,0,12,2,10],
    [12,9,10,14,9,0,12,2,11],
    [12,9,10,14,9,0,12,2,15],
    [12,9,10,14,9,0,12,7,0],
    [12,9,10,14,9,0,12,7,1]]

private theorem longThirteen33Targets7_check :
    inverseCheck phase32Config longThirteen33Targets7 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets8 : List (List Nat) := [[12,9,10,14,9,0,12,7,4],
    [12,9,10,14,9,0,12,7,5],
    [12,9,10,14,9,0,16,12,9],
    [12,9,10,14,9,0,16,12,10],
    [12,9,10,14,9,0,16,12,15],
    [12,9,10,14,9,0,16,17,0],
    [12,9,10,14,9,0,16,17,4],
    [12,9,10,14,9,0,16,17,5],
    [12,9,10,14,9,0,16,17,9],
    [12,9,10,14,9,1,11,10,0],
    [12,9,10,14,9,1,11,10,1],
    [12,9,10,14,9,1,11,10,2]]

private theorem longThirteen33Targets8_check :
    inverseCheck phase32Config longThirteen33Targets8 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets9 : List (List Nat) := [[12,9,10,14,9,1,11,10,4],
    [12,9,10,14,9,1,11,10,5],
    [12,9,10,14,9,1,11,10,7],
    [12,9,10,14,9,1,11,11,2],
    [12,9,10,14,9,1,11,11,4],
    [12,9,10,14,9,1,11,11,7],
    [12,9,10,14,9,1,11,11,8],
    [12,9,10,14,9,1,11,11,9],
    [12,9,10,14,9,1,11,12,3],
    [12,9,10,14,9,1,11,12,7],
    [12,9,10,14,9,1,11,14,10],
    [12,9,10,14,9,1,11,14,11]]

private theorem longThirteen33Targets9_check :
    inverseCheck phase32Config longThirteen33Targets9 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets10 : List (List Nat) := [[12,9,10,14,9,1,11,14,12],
    [12,9,10,14,9,1,11,14,14],
    [12,9,10,14,9,1,11,14,15],
    [12,9,10,14,9,1,11,14,17],
    [12,9,10,14,9,1,11,15,12],
    [12,9,10,14,9,1,11,15,17],
    [12,9,10,14,9,1,11,15,18],
    [12,9,10,14,9,1,11,16,13],
    [12,9,10,14,9,1,11,16,17],
    [12,9,10,14,9,1,16,0,0],
    [12,9,10,14,9,1,16,0,1],
    [12,9,10,14,9,1,16,0,3]]

private theorem longThirteen33Targets10_check :
    inverseCheck phase32Config longThirteen33Targets10 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets11 : List (List Nat) := [[12,9,10,14,9,1,16,0,5],
    [12,9,10,14,9,1,16,0,6],
    [12,9,10,14,9,1,16,0,7],
    [12,9,10,14,9,1,16,1,3],
    [12,9,10,14,9,1,16,1,4],
    [12,9,10,14,9,1,16,1,7],
    [12,9,10,14,9,1,16,1,9],
    [12,9,10,14,9,1,16,2,3],
    [12,9,10,14,9,1,16,2,8],
    [12,9,10,14,9,1,16,4,10],
    [12,9,10,14,9,1,16,4,11],
    [12,9,10,14,9,1,16,4,13]]

private theorem longThirteen33Targets11_check :
    inverseCheck phase32Config longThirteen33Targets11 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets12 : List (List Nat) := [[12,9,10,14,9,1,16,4,15],
    [12,9,10,14,9,1,16,4,16],
    [12,9,10,14,9,1,16,4,17],
    [12,9,10,14,9,1,16,5,13],
    [12,9,10,14,9,1,16,5,17],
    [12,9,10,14,9,1,16,6,13],
    [12,9,10,14,9,1,16,6,18],
    [12,9,10,14,9,3,12,3,2],
    [12,9,10,14,9,3,12,3,4],
    [12,9,10,14,9,3,12,3,6],
    [12,9,10,14,9,3,12,3,9],
    [12,9,10,14,9,3,12,4,1]]

private theorem longThirteen33Targets12_check :
    inverseCheck phase32Config longThirteen33Targets12 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets13 : List (List Nat) := [[12,9,10,14,9,3,12,4,2],
    [12,9,10,14,9,3,12,4,3],
    [12,9,10,14,9,3,12,7,12],
    [12,9,10,14,9,3,12,7,16],
    [12,9,10,14,9,3,12,8,11],
    [12,9,10,14,9,3,12,8,12],
    [12,9,10,14,9,3,12,8,13],
    [12,9,10,14,9,3,12,8,16],
    [12,9,10,14,9,3,12,8,17],
    [12,9,10,14,9,3,12,8,18],
    [12,9,10,14,9,3,12,9,1],
    [12,9,10,14,9,3,12,9,2]]

private theorem longThirteen33Targets13_check :
    inverseCheck phase32Config longThirteen33Targets13 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets14 : List (List Nat) := [[12,9,10,14,9,3,12,9,3],
    [12,9,10,14,9,3,16,13,1],
    [12,9,10,14,9,3,16,13,4],
    [12,9,10,14,9,3,16,13,6],
    [12,9,10,14,9,3,16,13,8],
    [12,9,10,14,9,3,16,13,9],
    [12,9,10,14,9,3,16,17,11],
    [12,9,10,14,9,3,16,17,16],
    [12,9,10,14,9,3,16,17,18],
    [12,9,10,14,9,3,16,18,11],
    [12,9,10,14,9,3,16,18,12],
    [12,9,10,14,9,3,16,18,13]]

private theorem longThirteen33Targets14_check :
    inverseCheck phase32Config longThirteen33Targets14 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets15 : List (List Nat) := [[12,9,10,14,9,3,16,18,15],
    [12,9,10,14,9,3,16,18,16],
    [12,9,10,14,9,3,16,18,17],
    [12,9,10,18,18,10,9,9,10],
    [12,9,10,18,18,10,9,9,11],
    [12,9,10,18,18,10,9,9,12],
    [12,9,10,18,18,10,9,9,13],
    [12,9,10,18,18,10,9,9,15],
    [12,9,10,18,18,10,9,9,16],
    [12,9,10,18,18,10,9,9,17],
    [12,9,10,18,18,10,9,9,18],
    [12,9,10,18,18,10,11,12,9]]

private theorem longThirteen33Targets15_check :
    inverseCheck phase32Config longThirteen33Targets15 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets16 : List (List Nat) := [[12,9,10,18,18,10,11,12,10],
    [12,9,10,18,18,10,11,12,15],
    [12,9,10,18,18,10,11,17,0],
    [12,9,10,18,18,10,11,17,4],
    [12,9,10,18,18,10,11,17,5],
    [12,9,10,18,18,10,11,17,9],
    [12,9,10,18,18,10,16,2,10],
    [12,9,10,18,18,10,16,2,11],
    [12,9,10,18,18,10,16,2,15],
    [12,9,10,18,18,10,16,7,0],
    [12,9,10,18,18,10,16,7,1],
    [12,9,10,18,18,10,16,7,4]]

private theorem longThirteen33Targets16_check :
    inverseCheck phase32Config longThirteen33Targets16 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets17 : List (List Nat) := [[12,9,10,18,18,10,16,7,5],
    [12,9,10,18,18,11,11,0,0],
    [12,9,10,18,18,11,11,0,1],
    [12,9,10,18,18,11,11,0,3],
    [12,9,10,18,18,11,11,0,5],
    [12,9,10,18,18,11,11,0,6],
    [12,9,10,18,18,11,11,0,7],
    [12,9,10,18,18,11,11,1,3],
    [12,9,10,18,18,11,11,1,4],
    [12,9,10,18,18,11,11,1,7],
    [12,9,10,18,18,11,11,1,9],
    [12,9,10,18,18,11,11,2,3]]

private theorem longThirteen33Targets17_check :
    inverseCheck phase32Config longThirteen33Targets17 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets18 : List (List Nat) := [[12,9,10,18,18,11,11,2,8],
    [12,9,10,18,18,11,11,4,10],
    [12,9,10,18,18,11,11,4,11],
    [12,9,10,18,18,11,11,4,13],
    [12,9,10,18,18,11,11,4,15],
    [12,9,10,18,18,11,11,4,16],
    [12,9,10,18,18,11,11,4,17],
    [12,9,10,18,18,11,11,5,13],
    [12,9,10,18,18,11,11,5,17],
    [12,9,10,18,18,11,11,6,13],
    [12,9,10,18,18,11,11,6,18],
    [12,9,10,18,18,11,15,10,0]]

private theorem longThirteen33Targets18_check :
    inverseCheck phase32Config longThirteen33Targets18 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets19 : List (List Nat) := [[12,9,10,18,18,11,15,10,1],
    [12,9,10,18,18,11,15,10,2],
    [12,9,10,18,18,11,15,10,4],
    [12,9,10,18,18,11,15,10,5],
    [12,9,10,18,18,11,15,10,7],
    [12,9,10,18,18,11,15,11,2],
    [12,9,10,18,18,11,15,11,4],
    [12,9,10,18,18,11,15,11,7],
    [12,9,10,18,18,11,15,11,8],
    [12,9,10,18,18,11,15,11,9],
    [12,9,10,18,18,11,15,12,3],
    [12,9,10,18,18,11,15,12,7]]

private theorem longThirteen33Targets19_check :
    inverseCheck phase32Config longThirteen33Targets19 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets20 : List (List Nat) := [[12,9,10,18,18,11,15,14,10],
    [12,9,10,18,18,11,15,14,11],
    [12,9,10,18,18,11,15,14,12],
    [12,9,10,18,18,11,15,14,14],
    [12,9,10,18,18,11,15,14,15],
    [12,9,10,18,18,11,15,14,17],
    [12,9,10,18,18,11,15,15,12],
    [12,9,10,18,18,11,15,15,17],
    [12,9,10,18,18,11,15,15,18],
    [12,9,10,18,18,11,15,16,13],
    [12,9,10,18,18,11,15,16,17],
    [12,9,10,18,18,13,11,13,1]]

private theorem longThirteen33Targets20_check :
    inverseCheck phase32Config longThirteen33Targets20 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets21 : List (List Nat) := [[12,9,10,18,18,13,11,13,4],
    [12,9,10,18,18,13,11,13,6],
    [12,9,10,18,18,13,11,13,8],
    [12,9,10,18,18,13,11,13,9],
    [12,9,10,18,18,13,11,14,1],
    [12,9,10,18,18,13,11,14,2],
    [12,9,10,18,18,13,11,14,3],
    [12,9,10,18,18,13,11,17,11],
    [12,9,10,18,18,13,11,17,16],
    [12,9,10,18,18,13,11,17,18],
    [12,9,10,18,18,13,11,18,11],
    [12,9,10,18,18,13,11,18,12]]

private theorem longThirteen33Targets21_check :
    inverseCheck phase32Config longThirteen33Targets21 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets22 : List (List Nat) := [[12,9,10,18,18,13,11,18,13],
    [12,9,10,18,18,13,11,18,15],
    [12,9,10,18,18,13,11,18,16],
    [12,9,10,18,18,13,11,18,17],
    [12,9,10,18,18,13,16,3,2],
    [12,9,10,18,18,13,16,3,4],
    [12,9,10,18,18,13,16,3,6],
    [12,9,10,18,18,13,16,3,9],
    [12,9,10,18,18,13,16,7,12],
    [12,9,10,18,18,13,16,7,16],
    [12,9,10,18,18,13,16,8,11],
    [12,9,10,18,18,13,16,8,12]]

private theorem longThirteen33Targets22_check :
    inverseCheck phase32Config longThirteen33Targets22 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets23 : List (List Nat) := [[12,9,10,18,18,13,16,8,13],
    [12,9,10,18,18,13,16,8,16],
    [12,9,10,18,18,13,16,8,17],
    [12,9,10,18,18,13,16,8,18],
    [12,9,10,18,18,15,1,13,0],
    [12,9,10,18,18,15,1,13,5],
    [12,9,10,18,18,15,1,17,9],
    [12,9,10,18,18,15,1,17,10],
    [12,9,10,18,18,15,1,17,14],
    [12,9,10,18,18,15,1,17,15],
    [12,9,10,18,18,15,4,4,15],
    [12,9,10,18,18,15,4,4,16]]

private theorem longThirteen33Targets23_check :
    inverseCheck phase32Config longThirteen33Targets23 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets24 : List (List Nat) := [[12,9,10,18,18,15,4,4,17],
    [12,9,10,18,18,15,4,4,18],
    [12,9,10,18,18,15,6,3,0],
    [12,9,10,18,18,15,6,3,1],
    [12,9,10,18,18,15,6,3,5],
    [12,9,10,18,18,15,6,7,9],
    [12,9,10,18,18,15,6,7,10],
    [12,9,10,18,18,15,6,7,11],
    [12,9,10,18,18,15,6,7,14],
    [12,9,10,18,18,15,6,7,15],
    [12,9,10,18,18,15,9,4,5],
    [12,9,10,18,18,15,9,4,6]]

private theorem longThirteen33Targets24_check :
    inverseCheck phase32Config longThirteen33Targets24 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets25 : List (List Nat) := [[12,9,10,18,18,15,9,4,7],
    [12,9,10,18,18,15,9,4,8],
    [12,9,10,18,18,15,9,9,5],
    [12,9,10,18,18,15,9,9,6],
    [12,9,10,18,18,15,9,9,7],
    [12,9,10,18,18,15,9,9,8],
    [12,9,10,18,18,16,1,0,10],
    [12,9,10,18,18,16,1,0,11],
    [12,9,10,18,18,16,1,0,13],
    [12,9,10,18,18,16,1,0,15],
    [12,9,10,18,18,16,1,0,16],
    [12,9,10,18,18,16,1,0,17]]

private theorem longThirteen33Targets25_check :
    inverseCheck phase32Config longThirteen33Targets25 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets26 : List (List Nat) := [[12,9,10,18,18,16,1,1,9],
    [12,9,10,18,18,16,1,1,13],
    [12,9,10,18,18,16,1,1,14],
    [12,9,10,18,18,16,1,1,17],
    [12,9,10,18,18,16,1,2,13],
    [12,9,10,18,18,16,1,2,18],
    [12,9,10,18,18,16,1,5,0],
    [12,9,10,18,18,16,1,5,1],
    [12,9,10,18,18,16,1,5,3],
    [12,9,10,18,18,16,1,5,5],
    [12,9,10,18,18,16,1,5,6],
    [12,9,10,18,18,16,1,5,7]]

private theorem longThirteen33Targets26_check :
    inverseCheck phase32Config longThirteen33Targets26 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets27 : List (List Nat) := [[12,9,10,18,18,16,1,6,3],
    [12,9,10,18,18,16,1,6,7],
    [12,9,10,18,18,16,1,6,9],
    [12,9,10,18,18,16,1,7,3],
    [12,9,10,18,18,16,1,7,8],
    [12,9,10,18,18,16,5,10,10],
    [12,9,10,18,18,16,5,10,11],
    [12,9,10,18,18,16,5,10,12],
    [12,9,10,18,18,16,5,10,14],
    [12,9,10,18,18,16,5,10,15],
    [12,9,10,18,18,16,5,10,17],
    [12,9,10,18,18,16,5,11,12]]

private theorem longThirteen33Targets27_check :
    inverseCheck phase32Config longThirteen33Targets27 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets28 : List (List Nat) := [[12,9,10,18,18,16,5,11,14],
    [12,9,10,18,18,16,5,11,17],
    [12,9,10,18,18,16,5,11,18],
    [12,9,10,18,18,16,5,12,13],
    [12,9,10,18,18,16,5,12,17],
    [12,9,10,18,18,16,5,15,0],
    [12,9,10,18,18,16,5,15,1],
    [12,9,10,18,18,16,5,15,2],
    [12,9,10,18,18,16,5,15,4],
    [12,9,10,18,18,16,5,15,5],
    [12,9,10,18,18,16,5,15,7],
    [12,9,10,18,18,16,5,16,2]]

private theorem longThirteen33Targets28_check :
    inverseCheck phase32Config longThirteen33Targets28 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets29 : List (List Nat) := [[12,9,10,18,18,16,5,16,7],
    [12,9,10,18,18,16,5,16,8],
    [12,9,10,18,18,16,5,17,3],
    [12,9,10,18,18,16,5,17,7],
    [12,9,10,18,18,18,1,9,11],
    [12,9,10,18,18,18,1,9,12],
    [12,9,10,18,18,18,1,9,13],
    [12,9,10,18,18,18,1,13,11],
    [12,9,10,18,18,18,1,13,14],
    [12,9,10,18,18,18,1,13,16],
    [12,9,10,18,18,18,1,13,18],
    [12,9,10,18,18,18,1,14,11]]

private theorem longThirteen33Targets29_check :
    inverseCheck phase32Config longThirteen33Targets29 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets30 : List (List Nat) := [[12,9,10,18,18,18,1,14,12],
    [12,9,10,18,18,18,1,14,13],
    [12,9,10,18,18,18,1,18,1],
    [12,9,10,18,18,18,1,18,6],
    [12,9,10,18,18,18,1,18,8],
    [12,9,10,18,18,18,6,3,9],
    [12,9,10,18,18,18,6,3,12],
    [12,9,10,18,18,18,6,3,14],
    [12,9,10,18,18,18,6,3,16],
    [12,9,10,18,18,18,6,8,2],
    [12,9,10,18,18,18,6,8,6],
    [12,9,10,18,18,18,6,8,9]]

private theorem longThirteen33Targets30_check :
    inverseCheck phase32Config longThirteen33Targets30 longThirteenPhase31Trie=true := by decide

private def longThirteen33Targets31 : List (List Nat) := [[12,9,10,18,18,18,6,9,1],
    [12,9,10,18,18,18,6,9,2],
    [12,9,10,18,18,18,6,9,3],
    [12,9,10,18,18,18,6,9,6],
    [12,9,10,18,18,18,6,9,7],
    [12,9,10,18,18,18,6,9,8]]

private theorem longThirteen33Targets31_check :
    inverseCheck phase32Config longThirteen33Targets31 longThirteenPhase31Trie=true := by decide

private def longThirteen33TargetsAll : List (List Nat) := (((((longThirteen33Targets0++longThirteen33Targets1)++(longThirteen33Targets2++longThirteen33Targets3))++((longThirteen33Targets4++longThirteen33Targets5)++(longThirteen33Targets6++longThirteen33Targets7)))++(((longThirteen33Targets8++longThirteen33Targets9)++(longThirteen33Targets10++longThirteen33Targets11))++((longThirteen33Targets12++longThirteen33Targets13)++(longThirteen33Targets14++longThirteen33Targets15))))++((((longThirteen33Targets16++longThirteen33Targets17)++(longThirteen33Targets18++longThirteen33Targets19))++((longThirteen33Targets20++longThirteen33Targets21)++(longThirteen33Targets22++longThirteen33Targets23)))++(((longThirteen33Targets24++longThirteen33Targets25)++(longThirteen33Targets26++longThirteen33Targets27))++((longThirteen33Targets28++longThirteen33Targets29)++(longThirteen33Targets30++longThirteen33Targets31)))))

private theorem longThirteen33TargetsAll_eq :
    (trieWords 9 longThirteenPhase33Trie)=longThirteen33TargetsAll := by decide

theorem long_thirteen_phase32_certificate :
    inverseCheck phase32Config (trieWords 9 longThirteenPhase33Trie) longThirteenPhase31Trie=true := by
  rw [longThirteen33TargetsAll_eq]
  change inverseCheck phase32Config (((((longThirteen33Targets0++longThirteen33Targets1)++(longThirteen33Targets2++longThirteen33Targets3))++((longThirteen33Targets4++longThirteen33Targets5)++(longThirteen33Targets6++longThirteen33Targets7)))++(((longThirteen33Targets8++longThirteen33Targets9)++(longThirteen33Targets10++longThirteen33Targets11))++((longThirteen33Targets12++longThirteen33Targets13)++(longThirteen33Targets14++longThirteen33Targets15))))++((((longThirteen33Targets16++longThirteen33Targets17)++(longThirteen33Targets18++longThirteen33Targets19))++((longThirteen33Targets20++longThirteen33Targets21)++(longThirteen33Targets22++longThirteen33Targets23)))++(((longThirteen33Targets24++longThirteen33Targets25)++(longThirteen33Targets26++longThirteen33Targets27))++((longThirteen33Targets28++longThirteen33Targets29)++(longThirteen33Targets30++longThirteen33Targets31))))) longThirteenPhase31Trie=true
  exact (inverse_check_append phase32Config ((((longThirteen33Targets0++longThirteen33Targets1)++(longThirteen33Targets2++longThirteen33Targets3))++((longThirteen33Targets4++longThirteen33Targets5)++(longThirteen33Targets6++longThirteen33Targets7)))++(((longThirteen33Targets8++longThirteen33Targets9)++(longThirteen33Targets10++longThirteen33Targets11))++((longThirteen33Targets12++longThirteen33Targets13)++(longThirteen33Targets14++longThirteen33Targets15)))) ((((longThirteen33Targets16++longThirteen33Targets17)++(longThirteen33Targets18++longThirteen33Targets19))++((longThirteen33Targets20++longThirteen33Targets21)++(longThirteen33Targets22++longThirteen33Targets23)))++(((longThirteen33Targets24++longThirteen33Targets25)++(longThirteen33Targets26++longThirteen33Targets27))++((longThirteen33Targets28++longThirteen33Targets29)++(longThirteen33Targets30++longThirteen33Targets31)))) longThirteenPhase31Trie
      (inverse_check_append phase32Config (((longThirteen33Targets0++longThirteen33Targets1)++(longThirteen33Targets2++longThirteen33Targets3))++((longThirteen33Targets4++longThirteen33Targets5)++(longThirteen33Targets6++longThirteen33Targets7))) (((longThirteen33Targets8++longThirteen33Targets9)++(longThirteen33Targets10++longThirteen33Targets11))++((longThirteen33Targets12++longThirteen33Targets13)++(longThirteen33Targets14++longThirteen33Targets15))) longThirteenPhase31Trie
      (inverse_check_append phase32Config ((longThirteen33Targets0++longThirteen33Targets1)++(longThirteen33Targets2++longThirteen33Targets3)) ((longThirteen33Targets4++longThirteen33Targets5)++(longThirteen33Targets6++longThirteen33Targets7)) longThirteenPhase31Trie
      (inverse_check_append phase32Config (longThirteen33Targets0++longThirteen33Targets1) (longThirteen33Targets2++longThirteen33Targets3) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets0 longThirteen33Targets1 longThirteenPhase31Trie
      longThirteen33Targets0_check longThirteen33Targets1_check) (inverse_check_append phase32Config longThirteen33Targets2 longThirteen33Targets3 longThirteenPhase31Trie
      longThirteen33Targets2_check longThirteen33Targets3_check)) (inverse_check_append phase32Config (longThirteen33Targets4++longThirteen33Targets5) (longThirteen33Targets6++longThirteen33Targets7) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets4 longThirteen33Targets5 longThirteenPhase31Trie
      longThirteen33Targets4_check longThirteen33Targets5_check) (inverse_check_append phase32Config longThirteen33Targets6 longThirteen33Targets7 longThirteenPhase31Trie
      longThirteen33Targets6_check longThirteen33Targets7_check))) (inverse_check_append phase32Config ((longThirteen33Targets8++longThirteen33Targets9)++(longThirteen33Targets10++longThirteen33Targets11)) ((longThirteen33Targets12++longThirteen33Targets13)++(longThirteen33Targets14++longThirteen33Targets15)) longThirteenPhase31Trie
      (inverse_check_append phase32Config (longThirteen33Targets8++longThirteen33Targets9) (longThirteen33Targets10++longThirteen33Targets11) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets8 longThirteen33Targets9 longThirteenPhase31Trie
      longThirteen33Targets8_check longThirteen33Targets9_check) (inverse_check_append phase32Config longThirteen33Targets10 longThirteen33Targets11 longThirteenPhase31Trie
      longThirteen33Targets10_check longThirteen33Targets11_check)) (inverse_check_append phase32Config (longThirteen33Targets12++longThirteen33Targets13) (longThirteen33Targets14++longThirteen33Targets15) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets12 longThirteen33Targets13 longThirteenPhase31Trie
      longThirteen33Targets12_check longThirteen33Targets13_check) (inverse_check_append phase32Config longThirteen33Targets14 longThirteen33Targets15 longThirteenPhase31Trie
      longThirteen33Targets14_check longThirteen33Targets15_check)))) (inverse_check_append phase32Config (((longThirteen33Targets16++longThirteen33Targets17)++(longThirteen33Targets18++longThirteen33Targets19))++((longThirteen33Targets20++longThirteen33Targets21)++(longThirteen33Targets22++longThirteen33Targets23))) (((longThirteen33Targets24++longThirteen33Targets25)++(longThirteen33Targets26++longThirteen33Targets27))++((longThirteen33Targets28++longThirteen33Targets29)++(longThirteen33Targets30++longThirteen33Targets31))) longThirteenPhase31Trie
      (inverse_check_append phase32Config ((longThirteen33Targets16++longThirteen33Targets17)++(longThirteen33Targets18++longThirteen33Targets19)) ((longThirteen33Targets20++longThirteen33Targets21)++(longThirteen33Targets22++longThirteen33Targets23)) longThirteenPhase31Trie
      (inverse_check_append phase32Config (longThirteen33Targets16++longThirteen33Targets17) (longThirteen33Targets18++longThirteen33Targets19) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets16 longThirteen33Targets17 longThirteenPhase31Trie
      longThirteen33Targets16_check longThirteen33Targets17_check) (inverse_check_append phase32Config longThirteen33Targets18 longThirteen33Targets19 longThirteenPhase31Trie
      longThirteen33Targets18_check longThirteen33Targets19_check)) (inverse_check_append phase32Config (longThirteen33Targets20++longThirteen33Targets21) (longThirteen33Targets22++longThirteen33Targets23) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets20 longThirteen33Targets21 longThirteenPhase31Trie
      longThirteen33Targets20_check longThirteen33Targets21_check) (inverse_check_append phase32Config longThirteen33Targets22 longThirteen33Targets23 longThirteenPhase31Trie
      longThirteen33Targets22_check longThirteen33Targets23_check))) (inverse_check_append phase32Config ((longThirteen33Targets24++longThirteen33Targets25)++(longThirteen33Targets26++longThirteen33Targets27)) ((longThirteen33Targets28++longThirteen33Targets29)++(longThirteen33Targets30++longThirteen33Targets31)) longThirteenPhase31Trie
      (inverse_check_append phase32Config (longThirteen33Targets24++longThirteen33Targets25) (longThirteen33Targets26++longThirteen33Targets27) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets24 longThirteen33Targets25 longThirteenPhase31Trie
      longThirteen33Targets24_check longThirteen33Targets25_check) (inverse_check_append phase32Config longThirteen33Targets26 longThirteen33Targets27 longThirteenPhase31Trie
      longThirteen33Targets26_check longThirteen33Targets27_check)) (inverse_check_append phase32Config (longThirteen33Targets28++longThirteen33Targets29) (longThirteen33Targets30++longThirteen33Targets31) longThirteenPhase31Trie
      (inverse_check_append phase32Config longThirteen33Targets28 longThirteen33Targets29 longThirteenPhase31Trie
      longThirteen33Targets28_check longThirteen33Targets29_check) (inverse_check_append phase32Config longThirteen33Targets30 longThirteen33Targets31 longThirteenPhase31Trie
      longThirteen33Targets30_check longThirteen33Targets31_check)))))

theorem long_thirteen_phase35_prefix_certificate :
    (trieWords 10 longThirteenPhase35Trie).all (fun xs => decide (xs.take 9∈longThirteenPhase35Targets))=true := by decide

#print axioms long_thirteen_phase38_certificate
#print axioms long_thirteen_phase36_certificate
#print axioms long_thirteen_phase34_certificate
#print axioms long_thirteen_phase32_certificate
#print axioms long_thirteen_phase35_prefix_certificate

end UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenTables
