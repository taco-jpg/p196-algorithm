import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenEightTables

/-! Exact necessary-prefix certificates for the late fifth15/sixth3 residual.
The finite checks are consumed only through the full-terminal prefix cover. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenThreeTables
open PhaseFourteenThirtySmallOnePrefixInverse PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseThirtyThirtyEightFifteenEightTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def threePhase39Targets : List (List Nat) := [[11,6,11,13,15,3,10,1],
    [11,6,11,13,15,3,10,2],
    [11,6,11,13,15,3,10,6]]

def threePhase37Trie : DigitTrie := .node false [(6, .node false [(6, .node false [(8, .node false [(12, .node false [(14, .node false [(6, .node false [(3, .node false [(0, .node true [])]),(7, .node false [(9, .node true []),(10, .node true []),(14, .node true [])])])])])])])])]

def threePhase35Trie : DigitTrie := .node false [(7, .node false [(5, .node false [(2, .node false [(11, .node false [(18, .node false [(12, .node false [(0, .node false [(3, .node false [(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true []),(8, .node true [])]),(7, .node false [(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])])]),(4, .node false [(13, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])]),(17, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])])])]),(16, .node false [(10, .node false [(2, .node false [(11, .node true []),(12, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(7, .node false [(1, .node true []),(2, .node true []),(4, .node true []),(6, .node true []),(8, .node true [])])]),(14, .node false [(12, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(16, .node true []),(18, .node true [])]),(17, .node false [(1, .node true []),(3, .node true []),(5, .node true []),(6, .node true []),(8, .node true [])])])])])])])])])]

def threePhase35Targets : List (List Nat) := [[7,5,2,11,18,12,0,3],
    [7,5,2,11,18,12,0,7],
    [7,5,2,11,18,12,4,13],
    [7,5,2,11,18,12,4,17],
    [7,5,2,11,18,16,10,2],
    [7,5,2,11,18,16,10,7],
    [7,5,2,11,18,16,14,12],
    [7,5,2,11,18,16,14,17]]

def threePhase33Trie : DigitTrie := .node false [(12, .node false [(9, .node false [(10, .node false [(14, .node false [(4, .node false [(3, .node false [(11, .node false [(11, .node true []),(16, .node true [])]),(13, .node false [(12, .node true []),(14, .node true []),(16, .node true [])]),(16, .node false [(1, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(2, .node true []),(6, .node true [])])])]),(9, .node false [(3, .node false [(1, .node false [(12, .node true []),(16, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(17, .node true [])]),(6, .node false [(2, .node true []),(4, .node true []),(6, .node true [])]),(8, .node false [(2, .node true []),(7, .node true [])])])])]),(18, .node false [(18, .node false [(13, .node false [(1, .node false [(2, .node true []),(6, .node true [])]),(3, .node false [(2, .node true []),(4, .node true []),(7, .node true [])]),(5, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(7, .node false [(12, .node true []),(17, .node true [])])]),(17, .node false [(11, .node false [(1, .node true []),(6, .node true [])]),(13, .node false [(2, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(15, .node false [(11, .node true []),(14, .node true []),(16, .node true [])]),(17, .node false [(12, .node true []),(16, .node true [])])])])])])])])]

def threePhase31Trie : DigitTrie := .node false [(4, .node false [(0, .node false [(9, .node false [(9, .node false [(9, .node false [(12, .node false [(0, .node false [(4, .node true []),(8, .node true [])]),(1, .node false [(4, .node true []),(9, .node true [])]),(4, .node false [(14, .node true []),(18, .node true [])])]),(14, .node false [(1, .node false [(1, .node true []),(6, .node true [])]),(2, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(6, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(1, .node true []),(3, .node true [])]),(5, .node false [(11, .node true []),(16, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])]),(9, .node false [(1, .node true []),(3, .node true [])])])]),(14, .node false [(11, .node false [(10, .node false [(3, .node true []),(8, .node true [])]),(11, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(13, .node true []),(18, .node true [])]),(15, .node false [(18, .node true [])])]),(13, .node false [(11, .node false [(1, .node true []),(5, .node true [])]),(12, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(1, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(1, .node true []),(3, .node true [])]),(15, .node false [(11, .node true []),(15, .node true [])]),(16, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(17, .node false [(11, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(18, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])])])]),(14, .node false [(14, .node false [(1, .node false [(10, .node false [(13, .node true []),(18, .node true [])]),(11, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(3, .node true []),(8, .node true [])]),(16, .node false [(8, .node true [])])]),(3, .node false [(9, .node false [(11, .node true []),(13, .node true [])]),(11, .node false [(11, .node true []),(15, .node true [])]),(12, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(13, .node false [(11, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(14, .node false [(11, .node true []),(13, .node true [])]),(16, .node false [(1, .node true []),(5, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])])]),(14, .node false [(14, .node false [(4, .node false [(2, .node false [(0, .node false [(14, .node true []),(18, .node true [])]),(1, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(4, .node true []),(8, .node true [])]),(6, .node false [(9, .node true [])])]),(4, .node false [(1, .node false [(11, .node true []),(16, .node true [])]),(2, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(16, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(4, .node false [(11, .node true []),(13, .node true [])]),(6, .node false [(1, .node true []),(6, .node true [])]),(7, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(9, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(8, .node true [])])])]),(9, .node false [(1, .node false [(10, .node false [(13, .node true []),(18, .node true [])]),(11, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(3, .node true []),(8, .node true [])]),(16, .node false [(8, .node true [])])]),(3, .node false [(9, .node false [(11, .node true []),(13, .node true [])]),(11, .node false [(11, .node true []),(15, .node true [])]),(12, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(13, .node false [(11, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(14, .node false [(11, .node true []),(13, .node true [])]),(16, .node false [(1, .node true []),(5, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])])])]),(5, .node false [(9, .node false [(9, .node false [(9, .node false [(2, .node false [(0, .node false [(14, .node true []),(18, .node true [])]),(1, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(4, .node true []),(8, .node true [])]),(6, .node false [(9, .node true [])])]),(4, .node false [(1, .node false [(11, .node true []),(16, .node true [])]),(2, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(16, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(4, .node false [(11, .node true []),(13, .node true [])]),(6, .node false [(1, .node true []),(6, .node true [])]),(7, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(9, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(8, .node true [])])]),(6, .node false [(10, .node false [(13, .node true []),(18, .node true [])]),(11, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(3, .node true []),(8, .node true [])]),(16, .node false [(8, .node true [])])]),(8, .node false [(11, .node false [(11, .node true []),(15, .node true [])]),(12, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(13, .node false [(11, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(16, .node false [(1, .node true []),(5, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])])])])]),(8, .node false [(10, .node false [(14, .node false [(4, .node false [(4, .node false [(12, .node false [(0, .node false [(4, .node true []),(8, .node true [])]),(1, .node false [(4, .node true []),(9, .node true [])]),(4, .node false [(14, .node true []),(18, .node true [])])]),(14, .node false [(1, .node false [(1, .node true []),(6, .node true [])]),(2, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(6, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(4, .node false [(1, .node true []),(3, .node true [])]),(5, .node false [(11, .node true []),(16, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])]),(9, .node false [(1, .node true []),(3, .node true [])])])])]),(9, .node false [(4, .node false [(2, .node false [(0, .node false [(14, .node true []),(18, .node true [])]),(1, .node false [(9, .node true []),(14, .node true [])]),(5, .node false [(4, .node true []),(8, .node true [])]),(6, .node false [(9, .node true [])])]),(4, .node false [(1, .node false [(11, .node true []),(16, .node true [])]),(2, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(16, .node true [])]),(3, .node false [(9, .node true []),(12, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(18, .node true [])]),(4, .node false [(11, .node true []),(13, .node true [])]),(6, .node false [(1, .node true []),(6, .node true [])]),(7, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(5, .node true []),(6, .node true [])]),(8, .node false [(2, .node true []),(3, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(9, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(8, .node true [])])])]),(9, .node false [(1, .node false [(10, .node false [(13, .node true []),(18, .node true [])]),(11, .node false [(14, .node true []),(18, .node true [])]),(15, .node false [(3, .node true []),(8, .node true [])]),(16, .node false [(8, .node true [])])]),(3, .node false [(9, .node false [(11, .node true []),(13, .node true [])]),(11, .node false [(11, .node true []),(15, .node true [])]),(12, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(13, .node false [(11, .node true []),(13, .node true []),(14, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(14, .node false [(11, .node true []),(13, .node true [])]),(16, .node false [(1, .node true []),(5, .node true [])]),(17, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])]),(18, .node false [(1, .node true []),(3, .node true []),(6, .node true []),(7, .node true []),(8, .node true [])])])])])]),(18, .node false [(18, .node false [(18, .node false [(11, .node false [(10, .node false [(3, .node true []),(8, .node true [])]),(11, .node false [(4, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(13, .node true []),(18, .node true [])]),(15, .node false [(18, .node true [])])]),(13, .node false [(11, .node false [(1, .node true []),(5, .node true [])]),(12, .node false [(0, .node true []),(1, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(1, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(7, .node true []),(8, .node true []),(9, .node true [])]),(14, .node false [(1, .node true []),(3, .node true [])]),(15, .node false [(11, .node true []),(15, .node true [])]),(16, .node false [(10, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])]),(17, .node false [(11, .node true []),(13, .node true []),(16, .node true []),(17, .node true []),(18, .node true [])]),(18, .node false [(11, .node true []),(13, .node true []),(15, .node true []),(17, .node true [])])]),(16, .node false [(0, .node false [(4, .node true []),(8, .node true [])]),(1, .node false [(4, .node true []),(9, .node true [])]),(4, .node false [(14, .node true []),(18, .node true [])])]),(18, .node false [(1, .node false [(1, .node true []),(6, .node true [])]),(2, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(6, .node true [])]),(3, .node false [(2, .node true []),(3, .node true []),(4, .node true []),(6, .node true []),(8, .node true []),(9, .node true [])]),(5, .node false [(11, .node true []),(16, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(15, .node true []),(16, .node true [])]),(7, .node false [(12, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])]),(8, .node false [(11, .node true []),(13, .node true []),(16, .node true []),(18, .node true [])])])])])])])])]

theorem three_phase38_certificate :
    inverseCheck phase38Config threePhase39Targets threePhase37Trie=true := by
  decide

theorem three_phase36_certificate :
    inverseCheck phase36Config ((trieWords 8 threePhase37Trie).map (8::·))
      threePhase35Trie=true := by
  decide

theorem three_phase35_prefix_certificate :
    (trieWords 9 threePhase35Trie).all
      (fun xs => decide (xs.take 8∈threePhase35Targets))=true := by
  decide

theorem three_phase34_certificate :
    inverseCheck phase34Config threePhase35Targets threePhase33Trie=true := by
  decide

private def three33Targets0 : List (List Nat) := [[12,9,10,14,4,3,11,11],
    [12,9,10,14,4,3,11,16],
    [12,9,10,14,4,3,13,12],
    [12,9,10,14,4,3,13,14],
    [12,9,10,14,4,3,13,16],
    [12,9,10,14,4,3,16,1],
    [12,9,10,14,4,3,16,4],
    [12,9,10,14,4,3,16,6],
    [12,9,10,14,4,3,16,9],
    [12,9,10,14,4,3,18,2],
    [12,9,10,14,4,3,18,6],
    [12,9,10,14,9,3,1,12]]

private def three33Targets1 : List (List Nat) := [[12,9,10,14,9,3,1,16],
    [12,9,10,14,9,3,3,9],
    [12,9,10,14,9,3,3,12],
    [12,9,10,14,9,3,3,14],
    [12,9,10,14,9,3,3,17],
    [12,9,10,14,9,3,6,2],
    [12,9,10,14,9,3,6,4],
    [12,9,10,14,9,3,6,6],
    [12,9,10,14,9,3,8,2],
    [12,9,10,14,9,3,8,7],
    [12,9,10,18,18,13,1,2],
    [12,9,10,18,18,13,1,6]]

private def three33Targets2 : List (List Nat) := [[12,9,10,18,18,13,3,2],
    [12,9,10,18,18,13,3,4],
    [12,9,10,18,18,13,3,7],
    [12,9,10,18,18,13,5,9],
    [12,9,10,18,18,13,5,12],
    [12,9,10,18,18,13,5,14],
    [12,9,10,18,18,13,5,16],
    [12,9,10,18,18,13,7,12],
    [12,9,10,18,18,13,7,17],
    [12,9,10,18,18,17,11,1],
    [12,9,10,18,18,17,11,6],
    [12,9,10,18,18,17,13,2]]

private def three33Targets3 : List (List Nat) := [[12,9,10,18,18,17,13,4],
    [12,9,10,18,18,17,13,6],
    [12,9,10,18,18,17,13,9],
    [12,9,10,18,18,17,15,11],
    [12,9,10,18,18,17,15,14],
    [12,9,10,18,18,17,15,16],
    [12,9,10,18,18,17,17,12],
    [12,9,10,18,18,17,17,16]]

private def three33Targets : List (List Nat) := three33Targets0++three33Targets1++three33Targets2++three33Targets3

private theorem three33Targets_words : trieWords 8 threePhase33Trie=three33Targets := by
  decide

private theorem three33Targets0_check : inverseCheck phase32Config three33Targets0 threePhase31Trie=true := by
  decide

private theorem three33Targets1_check : inverseCheck phase32Config three33Targets1 threePhase31Trie=true := by
  decide

private theorem three33Targets2_check : inverseCheck phase32Config three33Targets2 threePhase31Trie=true := by
  decide

private theorem three33Targets3_check : inverseCheck phase32Config three33Targets3 threePhase31Trie=true := by
  decide

theorem three_phase32_certificate :
    inverseCheck phase32Config (trieWords 8 threePhase33Trie) threePhase31Trie=true := by
  rw [three33Targets_words]
  change inverseCheck phase32Config (three33Targets0++three33Targets1++three33Targets2++three33Targets3) threePhase31Trie=true
  exact (inverse_check_append phase32Config three33Targets0 (three33Targets1++three33Targets2++three33Targets3) threePhase31Trie
      three33Targets0_check (inverse_check_append phase32Config three33Targets1 (three33Targets2++three33Targets3) threePhase31Trie
      three33Targets1_check (inverse_check_append phase32Config three33Targets2 (three33Targets3) threePhase31Trie
      three33Targets2_check three33Targets3_check)))

private def three31Targets0 : List (List Nat) := [[4,0,9,9,9,12,0,4],
    [4,0,9,9,9,12,0,8],
    [4,0,9,9,9,12,1,4],
    [4,0,9,9,9,12,1,9],
    [4,0,9,9,9,12,4,14],
    [4,0,9,9,9,12,4,18],
    [4,0,9,9,9,14,1,1],
    [4,0,9,9,9,14,1,6],
    [4,0,9,9,9,14,2,0],
    [4,0,9,9,9,14,2,2],
    [4,0,9,9,9,14,2,5],
    [4,0,9,9,9,14,2,6]]

private def three31Targets1 : List (List Nat) := [[4,0,9,9,9,14,3,2],
    [4,0,9,9,9,14,3,3],
    [4,0,9,9,9,14,3,4],
    [4,0,9,9,9,14,3,6],
    [4,0,9,9,9,14,3,8],
    [4,0,9,9,9,14,3,9],
    [4,0,9,9,9,14,4,1],
    [4,0,9,9,9,14,4,3],
    [4,0,9,9,9,14,5,11],
    [4,0,9,9,9,14,5,16],
    [4,0,9,9,9,14,6,9],
    [4,0,9,9,9,14,6,10]]

private def three31Targets2 : List (List Nat) := [[4,0,9,9,9,14,6,12],
    [4,0,9,9,9,14,6,14],
    [4,0,9,9,9,14,6,15],
    [4,0,9,9,9,14,6,16],
    [4,0,9,9,9,14,7,12],
    [4,0,9,9,9,14,7,13],
    [4,0,9,9,9,14,7,16],
    [4,0,9,9,9,14,7,18],
    [4,0,9,9,9,14,8,11],
    [4,0,9,9,9,14,8,13],
    [4,0,9,9,9,14,8,16],
    [4,0,9,9,9,14,8,18]]

private def three31Targets3 : List (List Nat) := [[4,0,9,9,9,14,9,1],
    [4,0,9,9,9,14,9,3],
    [4,0,9,9,14,11,10,3],
    [4,0,9,9,14,11,10,8],
    [4,0,9,9,14,11,11,4],
    [4,0,9,9,14,11,11,8],
    [4,0,9,9,14,11,11,9],
    [4,0,9,9,14,11,14,13],
    [4,0,9,9,14,11,14,18],
    [4,0,9,9,14,11,15,18],
    [4,0,9,9,14,13,11,1],
    [4,0,9,9,14,13,11,5]]

private def three31Targets4 : List (List Nat) := [[4,0,9,9,14,13,12,0],
    [4,0,9,9,14,13,12,1],
    [4,0,9,9,14,13,12,4],
    [4,0,9,9,14,13,12,6],
    [4,0,9,9,14,13,13,1],
    [4,0,9,9,14,13,13,3],
    [4,0,9,9,14,13,13,4],
    [4,0,9,9,14,13,13,6],
    [4,0,9,9,14,13,13,7],
    [4,0,9,9,14,13,13,8],
    [4,0,9,9,14,13,13,9],
    [4,0,9,9,14,13,14,1]]

private def three31Targets5 : List (List Nat) := [[4,0,9,9,14,13,14,3],
    [4,0,9,9,14,13,15,11],
    [4,0,9,9,14,13,15,15],
    [4,0,9,9,14,13,16,10],
    [4,0,9,9,14,13,16,11],
    [4,0,9,9,14,13,16,14],
    [4,0,9,9,14,13,16,16],
    [4,0,9,9,14,13,17,11],
    [4,0,9,9,14,13,17,13],
    [4,0,9,9,14,13,17,16],
    [4,0,9,9,14,13,17,17],
    [4,0,9,9,14,13,17,18]]

private def three31Targets6 : List (List Nat) := [[4,0,9,9,14,13,18,11],
    [4,0,9,9,14,13,18,13],
    [4,0,9,9,14,13,18,15],
    [4,0,9,9,14,13,18,17],
    [4,0,9,14,14,1,10,13],
    [4,0,9,14,14,1,10,18],
    [4,0,9,14,14,1,11,14],
    [4,0,9,14,14,1,11,18],
    [4,0,9,14,14,1,15,3],
    [4,0,9,14,14,1,15,8],
    [4,0,9,14,14,1,16,8],
    [4,0,9,14,14,3,9,11]]

private def three31Targets7 : List (List Nat) := [[4,0,9,14,14,3,9,13],
    [4,0,9,14,14,3,11,11],
    [4,0,9,14,14,3,11,15],
    [4,0,9,14,14,3,12,10],
    [4,0,9,14,14,3,12,11],
    [4,0,9,14,14,3,12,14],
    [4,0,9,14,14,3,12,16],
    [4,0,9,14,14,3,13,11],
    [4,0,9,14,14,3,13,13],
    [4,0,9,14,14,3,13,14],
    [4,0,9,14,14,3,13,16],
    [4,0,9,14,14,3,13,17]]

private def three31Targets8 : List (List Nat) := [[4,0,9,14,14,3,13,18],
    [4,0,9,14,14,3,14,11],
    [4,0,9,14,14,3,14,13],
    [4,0,9,14,14,3,16,1],
    [4,0,9,14,14,3,16,5],
    [4,0,9,14,14,3,17,0],
    [4,0,9,14,14,3,17,1],
    [4,0,9,14,14,3,17,4],
    [4,0,9,14,14,3,17,6],
    [4,0,9,14,14,3,17,9],
    [4,0,9,14,14,3,18,1],
    [4,0,9,14,14,3,18,3]]

private def three31Targets9 : List (List Nat) := [[4,0,9,14,14,3,18,6],
    [4,0,9,14,14,3,18,7],
    [4,0,9,14,14,3,18,8],
    [4,0,14,14,4,2,0,14],
    [4,0,14,14,4,2,0,18],
    [4,0,14,14,4,2,1,9],
    [4,0,14,14,4,2,1,14],
    [4,0,14,14,4,2,5,4],
    [4,0,14,14,4,2,5,8],
    [4,0,14,14,4,2,6,9],
    [4,0,14,14,4,4,1,11],
    [4,0,14,14,4,4,1,16]]

private def three31Targets10 : List (List Nat) := [[4,0,14,14,4,4,2,10],
    [4,0,14,14,4,4,2,12],
    [4,0,14,14,4,4,2,15],
    [4,0,14,14,4,4,2,16],
    [4,0,14,14,4,4,3,9],
    [4,0,14,14,4,4,3,12],
    [4,0,14,14,4,4,3,13],
    [4,0,14,14,4,4,3,14],
    [4,0,14,14,4,4,3,16],
    [4,0,14,14,4,4,3,18],
    [4,0,14,14,4,4,4,11],
    [4,0,14,14,4,4,4,13]]

private def three31Targets11 : List (List Nat) := [[4,0,14,14,4,4,6,1],
    [4,0,14,14,4,4,6,6],
    [4,0,14,14,4,4,7,0],
    [4,0,14,14,4,4,7,2],
    [4,0,14,14,4,4,7,4],
    [4,0,14,14,4,4,7,5],
    [4,0,14,14,4,4,7,6],
    [4,0,14,14,4,4,8,2],
    [4,0,14,14,4,4,8,3],
    [4,0,14,14,4,4,8,6],
    [4,0,14,14,4,4,8,8],
    [4,0,14,14,4,4,8,9]]

private def three31Targets12 : List (List Nat) := [[4,0,14,14,4,4,9,1],
    [4,0,14,14,4,4,9,3],
    [4,0,14,14,4,4,9,6],
    [4,0,14,14,4,4,9,8],
    [4,0,14,14,9,1,10,13],
    [4,0,14,14,9,1,10,18],
    [4,0,14,14,9,1,11,14],
    [4,0,14,14,9,1,11,18],
    [4,0,14,14,9,1,15,3],
    [4,0,14,14,9,1,15,8],
    [4,0,14,14,9,1,16,8],
    [4,0,14,14,9,3,9,11]]

private def three31Targets13 : List (List Nat) := [[4,0,14,14,9,3,9,13],
    [4,0,14,14,9,3,11,11],
    [4,0,14,14,9,3,11,15],
    [4,0,14,14,9,3,12,10],
    [4,0,14,14,9,3,12,11],
    [4,0,14,14,9,3,12,14],
    [4,0,14,14,9,3,12,16],
    [4,0,14,14,9,3,13,11],
    [4,0,14,14,9,3,13,13],
    [4,0,14,14,9,3,13,14],
    [4,0,14,14,9,3,13,16],
    [4,0,14,14,9,3,13,17]]

private def three31Targets14 : List (List Nat) := [[4,0,14,14,9,3,13,18],
    [4,0,14,14,9,3,14,11],
    [4,0,14,14,9,3,14,13],
    [4,0,14,14,9,3,16,1],
    [4,0,14,14,9,3,16,5],
    [4,0,14,14,9,3,17,0],
    [4,0,14,14,9,3,17,1],
    [4,0,14,14,9,3,17,4],
    [4,0,14,14,9,3,17,6],
    [4,0,14,14,9,3,17,9],
    [4,0,14,14,9,3,18,1],
    [4,0,14,14,9,3,18,3]]

private def three31Targets15 : List (List Nat) := [[4,0,14,14,9,3,18,6],
    [4,0,14,14,9,3,18,7],
    [4,0,14,14,9,3,18,8],
    [4,5,9,9,9,2,0,14],
    [4,5,9,9,9,2,0,18],
    [4,5,9,9,9,2,1,9],
    [4,5,9,9,9,2,1,14],
    [4,5,9,9,9,2,5,4],
    [4,5,9,9,9,2,5,8],
    [4,5,9,9,9,2,6,9],
    [4,5,9,9,9,4,1,11],
    [4,5,9,9,9,4,1,16]]

private def three31Targets16 : List (List Nat) := [[4,5,9,9,9,4,2,10],
    [4,5,9,9,9,4,2,12],
    [4,5,9,9,9,4,2,15],
    [4,5,9,9,9,4,2,16],
    [4,5,9,9,9,4,3,9],
    [4,5,9,9,9,4,3,12],
    [4,5,9,9,9,4,3,13],
    [4,5,9,9,9,4,3,14],
    [4,5,9,9,9,4,3,16],
    [4,5,9,9,9,4,3,18],
    [4,5,9,9,9,4,4,11],
    [4,5,9,9,9,4,4,13]]

private def three31Targets17 : List (List Nat) := [[4,5,9,9,9,4,6,1],
    [4,5,9,9,9,4,6,6],
    [4,5,9,9,9,4,7,0],
    [4,5,9,9,9,4,7,2],
    [4,5,9,9,9,4,7,4],
    [4,5,9,9,9,4,7,5],
    [4,5,9,9,9,4,7,6],
    [4,5,9,9,9,4,8,2],
    [4,5,9,9,9,4,8,3],
    [4,5,9,9,9,4,8,6],
    [4,5,9,9,9,4,8,8],
    [4,5,9,9,9,4,8,9]]

private def three31Targets18 : List (List Nat) := [[4,5,9,9,9,4,9,1],
    [4,5,9,9,9,4,9,3],
    [4,5,9,9,9,4,9,6],
    [4,5,9,9,9,4,9,8],
    [4,5,9,9,9,6,10,13],
    [4,5,9,9,9,6,10,18],
    [4,5,9,9,9,6,11,14],
    [4,5,9,9,9,6,11,18],
    [4,5,9,9,9,6,15,3],
    [4,5,9,9,9,6,15,8],
    [4,5,9,9,9,6,16,8],
    [4,5,9,9,9,8,11,11]]

private def three31Targets19 : List (List Nat) := [[4,5,9,9,9,8,11,15],
    [4,5,9,9,9,8,12,10],
    [4,5,9,9,9,8,12,11],
    [4,5,9,9,9,8,12,14],
    [4,5,9,9,9,8,12,16],
    [4,5,9,9,9,8,13,11],
    [4,5,9,9,9,8,13,13],
    [4,5,9,9,9,8,13,14],
    [4,5,9,9,9,8,13,16],
    [4,5,9,9,9,8,13,17],
    [4,5,9,9,9,8,13,18],
    [4,5,9,9,9,8,16,1]]

private def three31Targets20 : List (List Nat) := [[4,5,9,9,9,8,16,5],
    [4,5,9,9,9,8,17,0],
    [4,5,9,9,9,8,17,1],
    [4,5,9,9,9,8,17,4],
    [4,5,9,9,9,8,17,6],
    [4,5,9,9,9,8,17,9],
    [4,5,9,9,9,8,18,1],
    [4,5,9,9,9,8,18,3],
    [4,5,9,9,9,8,18,6],
    [4,5,9,9,9,8,18,7],
    [4,5,9,9,9,8,18,8],
    [8,10,14,4,4,12,0,4]]

private def three31Targets21 : List (List Nat) := [[8,10,14,4,4,12,0,8],
    [8,10,14,4,4,12,1,4],
    [8,10,14,4,4,12,1,9],
    [8,10,14,4,4,12,4,14],
    [8,10,14,4,4,12,4,18],
    [8,10,14,4,4,14,1,1],
    [8,10,14,4,4,14,1,6],
    [8,10,14,4,4,14,2,0],
    [8,10,14,4,4,14,2,2],
    [8,10,14,4,4,14,2,5],
    [8,10,14,4,4,14,2,6],
    [8,10,14,4,4,14,3,2]]

private def three31Targets22 : List (List Nat) := [[8,10,14,4,4,14,3,3],
    [8,10,14,4,4,14,3,4],
    [8,10,14,4,4,14,3,6],
    [8,10,14,4,4,14,3,8],
    [8,10,14,4,4,14,3,9],
    [8,10,14,4,4,14,4,1],
    [8,10,14,4,4,14,4,3],
    [8,10,14,4,4,14,5,11],
    [8,10,14,4,4,14,5,16],
    [8,10,14,4,4,14,6,9],
    [8,10,14,4,4,14,6,10],
    [8,10,14,4,4,14,6,12]]

private def three31Targets23 : List (List Nat) := [[8,10,14,4,4,14,6,14],
    [8,10,14,4,4,14,6,15],
    [8,10,14,4,4,14,6,16],
    [8,10,14,4,4,14,7,12],
    [8,10,14,4,4,14,7,13],
    [8,10,14,4,4,14,7,16],
    [8,10,14,4,4,14,7,18],
    [8,10,14,4,4,14,8,11],
    [8,10,14,4,4,14,8,13],
    [8,10,14,4,4,14,8,16],
    [8,10,14,4,4,14,8,18],
    [8,10,14,4,4,14,9,1]]

private def three31Targets24 : List (List Nat) := [[8,10,14,4,4,14,9,3],
    [8,10,14,9,4,2,0,14],
    [8,10,14,9,4,2,0,18],
    [8,10,14,9,4,2,1,9],
    [8,10,14,9,4,2,1,14],
    [8,10,14,9,4,2,5,4],
    [8,10,14,9,4,2,5,8],
    [8,10,14,9,4,2,6,9],
    [8,10,14,9,4,4,1,11],
    [8,10,14,9,4,4,1,16],
    [8,10,14,9,4,4,2,10],
    [8,10,14,9,4,4,2,12]]

private def three31Targets25 : List (List Nat) := [[8,10,14,9,4,4,2,15],
    [8,10,14,9,4,4,2,16],
    [8,10,14,9,4,4,3,9],
    [8,10,14,9,4,4,3,12],
    [8,10,14,9,4,4,3,13],
    [8,10,14,9,4,4,3,14],
    [8,10,14,9,4,4,3,16],
    [8,10,14,9,4,4,3,18],
    [8,10,14,9,4,4,4,11],
    [8,10,14,9,4,4,4,13],
    [8,10,14,9,4,4,6,1],
    [8,10,14,9,4,4,6,6]]

private def three31Targets26 : List (List Nat) := [[8,10,14,9,4,4,7,0],
    [8,10,14,9,4,4,7,2],
    [8,10,14,9,4,4,7,4],
    [8,10,14,9,4,4,7,5],
    [8,10,14,9,4,4,7,6],
    [8,10,14,9,4,4,8,2],
    [8,10,14,9,4,4,8,3],
    [8,10,14,9,4,4,8,6],
    [8,10,14,9,4,4,8,8],
    [8,10,14,9,4,4,8,9],
    [8,10,14,9,4,4,9,1],
    [8,10,14,9,4,4,9,3]]

private def three31Targets27 : List (List Nat) := [[8,10,14,9,4,4,9,6],
    [8,10,14,9,4,4,9,8],
    [8,10,14,9,9,1,10,13],
    [8,10,14,9,9,1,10,18],
    [8,10,14,9,9,1,11,14],
    [8,10,14,9,9,1,11,18],
    [8,10,14,9,9,1,15,3],
    [8,10,14,9,9,1,15,8],
    [8,10,14,9,9,1,16,8],
    [8,10,14,9,9,3,9,11],
    [8,10,14,9,9,3,9,13],
    [8,10,14,9,9,3,11,11]]

private def three31Targets28 : List (List Nat) := [[8,10,14,9,9,3,11,15],
    [8,10,14,9,9,3,12,10],
    [8,10,14,9,9,3,12,11],
    [8,10,14,9,9,3,12,14],
    [8,10,14,9,9,3,12,16],
    [8,10,14,9,9,3,13,11],
    [8,10,14,9,9,3,13,13],
    [8,10,14,9,9,3,13,14],
    [8,10,14,9,9,3,13,16],
    [8,10,14,9,9,3,13,17],
    [8,10,14,9,9,3,13,18],
    [8,10,14,9,9,3,14,11]]

private def three31Targets29 : List (List Nat) := [[8,10,14,9,9,3,14,13],
    [8,10,14,9,9,3,16,1],
    [8,10,14,9,9,3,16,5],
    [8,10,14,9,9,3,17,0],
    [8,10,14,9,9,3,17,1],
    [8,10,14,9,9,3,17,4],
    [8,10,14,9,9,3,17,6],
    [8,10,14,9,9,3,17,9],
    [8,10,14,9,9,3,18,1],
    [8,10,14,9,9,3,18,3],
    [8,10,14,9,9,3,18,6],
    [8,10,14,9,9,3,18,7]]

private def three31Targets30 : List (List Nat) := [[8,10,14,9,9,3,18,8],
    [8,10,18,18,18,11,10,3],
    [8,10,18,18,18,11,10,8],
    [8,10,18,18,18,11,11,4],
    [8,10,18,18,18,11,11,8],
    [8,10,18,18,18,11,11,9],
    [8,10,18,18,18,11,14,13],
    [8,10,18,18,18,11,14,18],
    [8,10,18,18,18,11,15,18],
    [8,10,18,18,18,13,11,1],
    [8,10,18,18,18,13,11,5],
    [8,10,18,18,18,13,12,0]]

private def three31Targets31 : List (List Nat) := [[8,10,18,18,18,13,12,1],
    [8,10,18,18,18,13,12,4],
    [8,10,18,18,18,13,12,6],
    [8,10,18,18,18,13,13,1],
    [8,10,18,18,18,13,13,3],
    [8,10,18,18,18,13,13,4],
    [8,10,18,18,18,13,13,6],
    [8,10,18,18,18,13,13,7],
    [8,10,18,18,18,13,13,8],
    [8,10,18,18,18,13,13,9],
    [8,10,18,18,18,13,14,1],
    [8,10,18,18,18,13,14,3]]

private def three31Targets32 : List (List Nat) := [[8,10,18,18,18,13,15,11],
    [8,10,18,18,18,13,15,15],
    [8,10,18,18,18,13,16,10],
    [8,10,18,18,18,13,16,11],
    [8,10,18,18,18,13,16,14],
    [8,10,18,18,18,13,16,16],
    [8,10,18,18,18,13,17,11],
    [8,10,18,18,18,13,17,13],
    [8,10,18,18,18,13,17,16],
    [8,10,18,18,18,13,17,17],
    [8,10,18,18,18,13,17,18],
    [8,10,18,18,18,13,18,11]]

private def three31Targets33 : List (List Nat) := [[8,10,18,18,18,13,18,13],
    [8,10,18,18,18,13,18,15],
    [8,10,18,18,18,13,18,17],
    [8,10,18,18,18,16,0,4],
    [8,10,18,18,18,16,0,8],
    [8,10,18,18,18,16,1,4],
    [8,10,18,18,18,16,1,9],
    [8,10,18,18,18,16,4,14],
    [8,10,18,18,18,16,4,18],
    [8,10,18,18,18,18,1,1],
    [8,10,18,18,18,18,1,6],
    [8,10,18,18,18,18,2,0]]

private def three31Targets34 : List (List Nat) := [[8,10,18,18,18,18,2,2],
    [8,10,18,18,18,18,2,5],
    [8,10,18,18,18,18,2,6],
    [8,10,18,18,18,18,3,2],
    [8,10,18,18,18,18,3,3],
    [8,10,18,18,18,18,3,4],
    [8,10,18,18,18,18,3,6],
    [8,10,18,18,18,18,3,8],
    [8,10,18,18,18,18,3,9],
    [8,10,18,18,18,18,5,11],
    [8,10,18,18,18,18,5,16],
    [8,10,18,18,18,18,6,9]]

private def three31Targets35 : List (List Nat) := [[8,10,18,18,18,18,6,10],
    [8,10,18,18,18,18,6,12],
    [8,10,18,18,18,18,6,14],
    [8,10,18,18,18,18,6,15],
    [8,10,18,18,18,18,6,16],
    [8,10,18,18,18,18,7,12],
    [8,10,18,18,18,18,7,13],
    [8,10,18,18,18,18,7,16],
    [8,10,18,18,18,18,7,18],
    [8,10,18,18,18,18,8,11],
    [8,10,18,18,18,18,8,13],
    [8,10,18,18,18,18,8,16]]

private def three31Targets36 : List (List Nat) := [[8,10,18,18,18,18,8,18]]

private def three31Targets : List (List Nat) := three31Targets0++three31Targets1++three31Targets2++three31Targets3++three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36

private theorem three31Targets_words : trieWords 8 threePhase31Trie=three31Targets := by
  decide

private theorem three31Targets0_check : inverseCheck phase30Config three31Targets0 emptyTrie=true := by
  decide

private theorem three31Targets1_check : inverseCheck phase30Config three31Targets1 emptyTrie=true := by
  decide

private theorem three31Targets2_check : inverseCheck phase30Config three31Targets2 emptyTrie=true := by
  decide

private theorem three31Targets3_check : inverseCheck phase30Config three31Targets3 emptyTrie=true := by
  decide

private theorem three31Targets4_check : inverseCheck phase30Config three31Targets4 emptyTrie=true := by
  decide

private theorem three31Targets5_check : inverseCheck phase30Config three31Targets5 emptyTrie=true := by
  decide

private theorem three31Targets6_check : inverseCheck phase30Config three31Targets6 emptyTrie=true := by
  decide

private theorem three31Targets7_check : inverseCheck phase30Config three31Targets7 emptyTrie=true := by
  decide

private theorem three31Targets8_check : inverseCheck phase30Config three31Targets8 emptyTrie=true := by
  decide

private theorem three31Targets9_check : inverseCheck phase30Config three31Targets9 emptyTrie=true := by
  decide

private theorem three31Targets10_check : inverseCheck phase30Config three31Targets10 emptyTrie=true := by
  decide

private theorem three31Targets11_check : inverseCheck phase30Config three31Targets11 emptyTrie=true := by
  decide

private theorem three31Targets12_check : inverseCheck phase30Config three31Targets12 emptyTrie=true := by
  decide

private theorem three31Targets13_check : inverseCheck phase30Config three31Targets13 emptyTrie=true := by
  decide

private theorem three31Targets14_check : inverseCheck phase30Config three31Targets14 emptyTrie=true := by
  decide

private theorem three31Targets15_check : inverseCheck phase30Config three31Targets15 emptyTrie=true := by
  decide

private theorem three31Targets16_check : inverseCheck phase30Config three31Targets16 emptyTrie=true := by
  decide

private theorem three31Targets17_check : inverseCheck phase30Config three31Targets17 emptyTrie=true := by
  decide

private theorem three31Targets18_check : inverseCheck phase30Config three31Targets18 emptyTrie=true := by
  decide

private theorem three31Targets19_check : inverseCheck phase30Config three31Targets19 emptyTrie=true := by
  decide

private theorem three31Targets20_check : inverseCheck phase30Config three31Targets20 emptyTrie=true := by
  decide

private theorem three31Targets21_check : inverseCheck phase30Config three31Targets21 emptyTrie=true := by
  decide

private theorem three31Targets22_check : inverseCheck phase30Config three31Targets22 emptyTrie=true := by
  decide

private theorem three31Targets23_check : inverseCheck phase30Config three31Targets23 emptyTrie=true := by
  decide

private theorem three31Targets24_check : inverseCheck phase30Config three31Targets24 emptyTrie=true := by
  decide

private theorem three31Targets25_check : inverseCheck phase30Config three31Targets25 emptyTrie=true := by
  decide

private theorem three31Targets26_check : inverseCheck phase30Config three31Targets26 emptyTrie=true := by
  decide

private theorem three31Targets27_check : inverseCheck phase30Config three31Targets27 emptyTrie=true := by
  decide

private theorem three31Targets28_check : inverseCheck phase30Config three31Targets28 emptyTrie=true := by
  decide

private theorem three31Targets29_check : inverseCheck phase30Config three31Targets29 emptyTrie=true := by
  decide

private theorem three31Targets30_check : inverseCheck phase30Config three31Targets30 emptyTrie=true := by
  decide

private theorem three31Targets31_check : inverseCheck phase30Config three31Targets31 emptyTrie=true := by
  decide

private theorem three31Targets32_check : inverseCheck phase30Config three31Targets32 emptyTrie=true := by
  decide

private theorem three31Targets33_check : inverseCheck phase30Config three31Targets33 emptyTrie=true := by
  decide

private theorem three31Targets34_check : inverseCheck phase30Config three31Targets34 emptyTrie=true := by
  decide

private theorem three31Targets35_check : inverseCheck phase30Config three31Targets35 emptyTrie=true := by
  decide

private theorem three31Targets36_check : inverseCheck phase30Config three31Targets36 emptyTrie=true := by
  decide

theorem three_phase30_empty_certificate :
    inverseCheck phase30Config (trieWords 8 threePhase31Trie) emptyTrie=true := by
  rw [three31Targets_words]
  change inverseCheck phase30Config (three31Targets0++three31Targets1++three31Targets2++three31Targets3++three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie=true
  exact (inverse_check_append phase30Config three31Targets0 (three31Targets1++three31Targets2++three31Targets3++three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets0_check (inverse_check_append phase30Config three31Targets1 (three31Targets2++three31Targets3++three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets1_check (inverse_check_append phase30Config three31Targets2 (three31Targets3++three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets2_check (inverse_check_append phase30Config three31Targets3 (three31Targets4++three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets3_check (inverse_check_append phase30Config three31Targets4 (three31Targets5++three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets4_check (inverse_check_append phase30Config three31Targets5 (three31Targets6++three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets5_check (inverse_check_append phase30Config three31Targets6 (three31Targets7++three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets6_check (inverse_check_append phase30Config three31Targets7 (three31Targets8++three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets7_check (inverse_check_append phase30Config three31Targets8 (three31Targets9++three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets8_check (inverse_check_append phase30Config three31Targets9 (three31Targets10++three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets9_check (inverse_check_append phase30Config three31Targets10 (three31Targets11++three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets10_check (inverse_check_append phase30Config three31Targets11 (three31Targets12++three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets11_check (inverse_check_append phase30Config three31Targets12 (three31Targets13++three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets12_check (inverse_check_append phase30Config three31Targets13 (three31Targets14++three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets13_check (inverse_check_append phase30Config three31Targets14 (three31Targets15++three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets14_check (inverse_check_append phase30Config three31Targets15 (three31Targets16++three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets15_check (inverse_check_append phase30Config three31Targets16 (three31Targets17++three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets16_check (inverse_check_append phase30Config three31Targets17 (three31Targets18++three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets17_check (inverse_check_append phase30Config three31Targets18 (three31Targets19++three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets18_check (inverse_check_append phase30Config three31Targets19 (three31Targets20++three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets19_check (inverse_check_append phase30Config three31Targets20 (three31Targets21++three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets20_check (inverse_check_append phase30Config three31Targets21 (three31Targets22++three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets21_check (inverse_check_append phase30Config three31Targets22 (three31Targets23++three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets22_check (inverse_check_append phase30Config three31Targets23 (three31Targets24++three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets23_check (inverse_check_append phase30Config three31Targets24 (three31Targets25++three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets24_check (inverse_check_append phase30Config three31Targets25 (three31Targets26++three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets25_check (inverse_check_append phase30Config three31Targets26 (three31Targets27++three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets26_check (inverse_check_append phase30Config three31Targets27 (three31Targets28++three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets27_check (inverse_check_append phase30Config three31Targets28 (three31Targets29++three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets28_check (inverse_check_append phase30Config three31Targets29 (three31Targets30++three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets29_check (inverse_check_append phase30Config three31Targets30 (three31Targets31++three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets30_check (inverse_check_append phase30Config three31Targets31 (three31Targets32++three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets31_check (inverse_check_append phase30Config three31Targets32 (three31Targets33++three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets32_check (inverse_check_append phase30Config three31Targets33 (three31Targets34++three31Targets35++three31Targets36) emptyTrie
      three31Targets33_check (inverse_check_append phase30Config three31Targets34 (three31Targets35++three31Targets36) emptyTrie
      three31Targets34_check (inverse_check_append phase30Config three31Targets35 (three31Targets36) emptyTrie
      three31Targets35_check three31Targets36_check))))))))))))))))))))))))))))))))))))

#print axioms three_phase38_certificate
#print axioms three_phase36_certificate
#print axioms three_phase35_prefix_certificate
#print axioms three_phase34_certificate
#print axioms three_phase32_certificate
#print axioms three_phase30_empty_certificate

end UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenThreeTables
