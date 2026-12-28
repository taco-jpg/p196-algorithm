import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenThreeTables

/-! Exact necessary-prefix certificates, consumed only through full terminal maps. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyThirtyEightTenThirteenBadEightTables
open PhaseFourteenThirtySmallOnePrefixInverse PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseThirtyThirtyEightFifteenEightTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


def tenThirteenPhase38Config : PrefixConfig :=
  ⟨0,1,0,7,false,[[6,6,8,12]],[0,1],[]⟩

def badEightPhase39Targets : List (List Nat) := [[11,6,11,13,10,13,9,11],
    [11,6,11,13,10,13,9,12],
    [11,6,11,13,10,13,9,16]]

def badEightPhase37Trie : DigitTrie := .node false [(6, .node false [(6, .node false [(8, .node false [(12, .node false [(12, .node false [(3, .node false [(10, .node false [(14, .node true [])])]),(8, .node false [(0, .node false [(9, .node true []),(14, .node true [])])])]),(16, .node false [(13, .node false [(10, .node false [(4, .node true []),(9, .node true [])])]),(18, .node false [(0, .node false [(4, .node true [])])])])])])])])]

def badEightPhase35Trie : DigitTrie := .node false [(7, .node false [(5, .node false [(2, .node false [(11, .node false [(18, .node false [(13, .node false [(2, .node false [(12, .node false [(2, .node true []),(6, .node true [])]),(16, .node false [(9, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])])]),(7, .node false [(2, .node false [(0, .node true []),(2, .node true []),(7, .node true [])]),(6, .node false [(9, .node true []),(10, .node true []),(12, .node true []),(14, .node true []),(17, .node true [])])])]),(17, .node false [(12, .node false [(11, .node false [(9, .node true []),(12, .node true []),(16, .node true [])]),(16, .node false [(2, .node true []),(4, .node true []),(6, .node true []),(9, .node true [])])]),(17, .node false [(1, .node false [(10, .node true []),(12, .node true []),(17, .node true [])]),(6, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(7, .node true [])])])])])])])])])]

def badEightPhase35Targets : List (List Nat) := [[7,5,2,11,18,13,2,12],
    [7,5,2,11,18,13,2,16],
    [7,5,2,11,18,13,7,2],
    [7,5,2,11,18,13,7,6],
    [7,5,2,11,18,17,12,11],
    [7,5,2,11,18,17,12,16],
    [7,5,2,11,18,17,17,1],
    [7,5,2,11,18,17,17,6]]

def badEightPhase33Trie : DigitTrie := .node false [(12, .node false [(9, .node false [(10, .node false [(14, .node false [(4, .node false [(2, .node false [(1, .node false [(11, .node true []),(16, .node true [])]),(6, .node false [(1, .node true []),(4, .node true []),(6, .node true [])])]),(4, .node false [(2, .node false [(3, .node true []),(8, .node true [])]),(6, .node false [(13, .node true []),(18, .node true [])])])]),(9, .node false [(1, .node false [(11, .node false [(11, .node true []),(15, .node true [])]),(16, .node false [(1, .node true []),(4, .node true []),(5, .node true []),(9, .node true [])])]),(3, .node false [(12, .node false [(3, .node true []),(7, .node true [])]),(16, .node false [(13, .node true []),(17, .node true [])])])])]),(18, .node false [(18, .node false [(11, .node false [(11, .node false [(1, .node true []),(5, .node true [])]),(15, .node false [(11, .node true []),(14, .node true []),(15, .node true [])])]),(13, .node false [(11, .node false [(13, .node true []),(17, .node true [])]),(16, .node false [(3, .node true []),(7, .node true [])])]),(16, .node false [(1, .node false [(1, .node true []),(6, .node true [])]),(5, .node false [(9, .node true []),(11, .node true []),(14, .node true []),(16, .node true [])])]),(18, .node false [(1, .node false [(13, .node true []),(18, .node true [])]),(6, .node false [(3, .node true []),(8, .node true [])])])])])])])])]

def badEightPhase31Trie : DigitTrie := .node false [(4, .node false [(0, .node false [(9, .node false [(9, .node false [(9, .node false [(12, .node false [(3, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(7, .node false [(13, .node true []),(17, .node true [])])])]),(14, .node false [(11, .node false [(13, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(17, .node false [(12, .node true []),(17, .node true [])])])])]),(12, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(7, .node true [])]),(3, .node false [(3, .node true []),(8, .node true [])])]),(9, .node false [(0, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])])])])]),(14, .node false [(14, .node false [(1, .node false [(13, .node false [(12, .node true []),(14, .node true []),(17, .node true [])]),(18, .node false [(2, .node true []),(7, .node true [])])])])])]),(14, .node false [(12, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(3, .node true []),(7, .node true [])])])])]),(14, .node false [(4, .node false [(2, .node false [(3, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(8, .node false [(3, .node true []),(7, .node true [])])])]),(9, .node false [(1, .node false [(13, .node false [(12, .node true []),(14, .node true []),(17, .node true [])]),(18, .node false [(2, .node true []),(7, .node true [])])])])])])]),(5, .node false [(9, .node false [(2, .node false [(16, .node false [(14, .node false [(0, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])])])])]),(7, .node false [(6, .node false [(9, .node false [(11, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(3, .node true []),(7, .node true [])])]),(14, .node false [(10, .node false [(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])])])])]),(9, .node false [(9, .node false [(2, .node false [(3, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(8, .node false [(3, .node true []),(7, .node true [])])]),(6, .node false [(13, .node false [(12, .node true []),(14, .node true []),(17, .node true [])]),(18, .node false [(2, .node true []),(7, .node true [])])])])])])])]),(8, .node false [(10, .node false [(14, .node false [(2, .node false [(6, .node false [(9, .node false [(11, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(3, .node true []),(7, .node true [])])]),(14, .node false [(10, .node false [(10, .node true []),(12, .node true []),(14, .node true []),(16, .node true [])]),(12, .node false [(13, .node true []),(17, .node true [])])])])]),(4, .node false [(4, .node false [(12, .node false [(3, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(7, .node false [(13, .node true []),(17, .node true [])])])])]),(9, .node false [(4, .node false [(2, .node false [(3, .node false [(9, .node true []),(13, .node true []),(14, .node true []),(17, .node true [])]),(8, .node false [(3, .node true []),(7, .node true [])])])]),(9, .node false [(1, .node false [(13, .node false [(12, .node true []),(14, .node true []),(17, .node true [])]),(18, .node false [(2, .node true []),(7, .node true [])])])])])]),(18, .node false [(12, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(3, .node true []),(7, .node true [])])])])]),(16, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(7, .node true [])]),(3, .node false [(3, .node true []),(8, .node true [])])]),(9, .node false [(0, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])])])])]),(18, .node false [(18, .node false [(11, .node false [(13, .node false [(2, .node true []),(4, .node true []),(7, .node true []),(9, .node true [])]),(17, .node false [(12, .node true []),(17, .node true [])])]),(16, .node false [(3, .node false [(3, .node true []),(4, .node true []),(7, .node true [])]),(7, .node false [(13, .node true []),(17, .node true [])])])])])])]),(15, .node false [(8, .node false [(12, .node false [(16, .node false [(4, .node false [(1, .node false [(0, .node true []),(2, .node true []),(5, .node true []),(7, .node true [])]),(3, .node false [(3, .node true []),(8, .node true [])])]),(9, .node false [(0, .node false [(10, .node true []),(12, .node true []),(15, .node true []),(17, .node true [])]),(2, .node false [(13, .node true []),(18, .node true [])])])])]),(17, .node false [(6, .node false [(4, .node false [(11, .node false [(0, .node true []),(2, .node true []),(4, .node true []),(6, .node true [])]),(13, .node false [(3, .node true []),(7, .node true [])])])])])])])])]

theorem bad_eight_phase38_certificate :
    inverseCheck tenThirteenPhase38Config (badEightPhase39Targets) badEightPhase37Trie=true := by decide

theorem bad_eight_phase36_certificate :
    inverseCheck phase36Config ((trieWords 8 badEightPhase37Trie).map (8::·)) badEightPhase35Trie=true := by decide

theorem bad_eight_phase34_certificate :
    inverseCheck phase34Config (badEightPhase35Targets) badEightPhase33Trie=true := by decide

private def badEight33Targets0 : List (List Nat) := [[12,9,10,14,4,2,1,11],
    [12,9,10,14,4,2,1,16],
    [12,9,10,14,4,2,6,1],
    [12,9,10,14,4,2,6,4],
    [12,9,10,14,4,2,6,6],
    [12,9,10,14,4,4,2,3],
    [12,9,10,14,4,4,2,8],
    [12,9,10,14,4,4,6,13],
    [12,9,10,14,4,4,6,18],
    [12,9,10,14,9,1,11,11],
    [12,9,10,14,9,1,11,15],
    [12,9,10,14,9,1,16,1]]

private theorem badEight33Targets0_check :
    inverseCheck phase32Config badEight33Targets0 badEightPhase31Trie=true := by decide

private def badEight33Targets1 : List (List Nat) := [[12,9,10,14,9,1,16,4],
    [12,9,10,14,9,1,16,5],
    [12,9,10,14,9,1,16,9],
    [12,9,10,14,9,3,12,3],
    [12,9,10,14,9,3,12,7],
    [12,9,10,14,9,3,16,13],
    [12,9,10,14,9,3,16,17],
    [12,9,10,18,18,11,11,1],
    [12,9,10,18,18,11,11,5],
    [12,9,10,18,18,11,15,11],
    [12,9,10,18,18,11,15,14],
    [12,9,10,18,18,11,15,15]]

private theorem badEight33Targets1_check :
    inverseCheck phase32Config badEight33Targets1 badEightPhase31Trie=true := by decide

private def badEight33Targets2 : List (List Nat) := [[12,9,10,18,18,13,11,13],
    [12,9,10,18,18,13,11,17],
    [12,9,10,18,18,13,16,3],
    [12,9,10,18,18,13,16,7],
    [12,9,10,18,18,16,1,1],
    [12,9,10,18,18,16,1,6],
    [12,9,10,18,18,16,5,9],
    [12,9,10,18,18,16,5,11],
    [12,9,10,18,18,16,5,14],
    [12,9,10,18,18,16,5,16],
    [12,9,10,18,18,18,1,13],
    [12,9,10,18,18,18,1,18]]

private theorem badEight33Targets2_check :
    inverseCheck phase32Config badEight33Targets2 badEightPhase31Trie=true := by decide

private def badEight33Targets3 : List (List Nat) := [[12,9,10,18,18,18,6,3],
    [12,9,10,18,18,18,6,8]]

private theorem badEight33Targets3_check :
    inverseCheck phase32Config badEight33Targets3 badEightPhase31Trie=true := by decide

private def badEight33TargetsAll : List (List Nat) := ((badEight33Targets0++badEight33Targets1)++(badEight33Targets2++badEight33Targets3))

private theorem badEight33TargetsAll_eq :
    (trieWords 8 badEightPhase33Trie)=badEight33TargetsAll := by decide

theorem bad_eight_phase32_certificate :
    inverseCheck phase32Config (trieWords 8 badEightPhase33Trie) badEightPhase31Trie=true := by
  rw [badEight33TargetsAll_eq]
  change inverseCheck phase32Config ((badEight33Targets0++badEight33Targets1)++(badEight33Targets2++badEight33Targets3)) badEightPhase31Trie=true
  exact (inverse_check_append phase32Config (badEight33Targets0++badEight33Targets1) (badEight33Targets2++badEight33Targets3) badEightPhase31Trie
      (inverse_check_append phase32Config badEight33Targets0 badEight33Targets1 badEightPhase31Trie
      badEight33Targets0_check badEight33Targets1_check) (inverse_check_append phase32Config badEight33Targets2 badEight33Targets3 badEightPhase31Trie
      badEight33Targets2_check badEight33Targets3_check))

private def badEight31Targets0 : List (List Nat) := [[4,0,9,9,9,12,3,3],
    [4,0,9,9,9,12,3,4],
    [4,0,9,9,9,12,3,7],
    [4,0,9,9,9,12,7,13],
    [4,0,9,9,9,12,7,17],
    [4,0,9,9,14,11,13,2],
    [4,0,9,9,14,11,13,4],
    [4,0,9,9,14,11,13,7],
    [4,0,9,9,14,11,13,9],
    [4,0,9,9,14,11,17,12],
    [4,0,9,9,14,11,17,17],
    [4,0,9,12,16,4,1,0]]

private theorem badEight31Targets0_check :
    inverseCheck phase30Config badEight31Targets0 emptyTrie=true := by decide

private def badEight31Targets1 : List (List Nat) := [[4,0,9,12,16,4,1,2],
    [4,0,9,12,16,4,1,5],
    [4,0,9,12,16,4,1,7],
    [4,0,9,12,16,4,3,3],
    [4,0,9,12,16,4,3,8],
    [4,0,9,12,16,9,0,10],
    [4,0,9,12,16,9,0,12],
    [4,0,9,12,16,9,0,15],
    [4,0,9,12,16,9,0,17],
    [4,0,9,12,16,9,2,13],
    [4,0,9,12,16,9,2,18],
    [4,0,9,14,14,1,13,12]]

private theorem badEight31Targets1_check :
    inverseCheck phase30Config badEight31Targets1 emptyTrie=true := by decide

private def badEight31Targets2 : List (List Nat) := [[4,0,9,14,14,1,13,14],
    [4,0,9,14,14,1,13,17],
    [4,0,9,14,14,1,18,2],
    [4,0,9,14,14,1,18,7],
    [4,0,14,12,6,4,11,0],
    [4,0,14,12,6,4,11,2],
    [4,0,14,12,6,4,11,4],
    [4,0,14,12,6,4,11,6],
    [4,0,14,12,6,4,13,3],
    [4,0,14,12,6,4,13,7],
    [4,0,14,14,4,2,3,9],
    [4,0,14,14,4,2,3,13]]

private theorem badEight31Targets2_check :
    inverseCheck phase30Config badEight31Targets2 emptyTrie=true := by decide

private def badEight31Targets3 : List (List Nat) := [[4,0,14,14,4,2,3,14],
    [4,0,14,14,4,2,3,17],
    [4,0,14,14,4,2,8,3],
    [4,0,14,14,4,2,8,7],
    [4,0,14,14,9,1,13,12],
    [4,0,14,14,9,1,13,14],
    [4,0,14,14,9,1,13,17],
    [4,0,14,14,9,1,18,2],
    [4,0,14,14,9,1,18,7],
    [4,5,9,2,16,14,0,10],
    [4,5,9,2,16,14,0,12],
    [4,5,9,2,16,14,0,15]]

private theorem badEight31Targets3_check :
    inverseCheck phase30Config badEight31Targets3 emptyTrie=true := by decide

private def badEight31Targets4 : List (List Nat) := [[4,5,9,2,16,14,0,17],
    [4,5,9,2,16,14,2,13],
    [4,5,9,2,16,14,2,18],
    [4,5,9,7,6,9,11,0],
    [4,5,9,7,6,9,11,2],
    [4,5,9,7,6,9,11,4],
    [4,5,9,7,6,9,11,6],
    [4,5,9,7,6,9,13,3],
    [4,5,9,7,6,9,13,7],
    [4,5,9,7,6,14,10,10],
    [4,5,9,7,6,14,10,12],
    [4,5,9,7,6,14,10,14]]

private theorem badEight31Targets4_check :
    inverseCheck phase30Config badEight31Targets4 emptyTrie=true := by decide

private def badEight31Targets5 : List (List Nat) := [[4,5,9,7,6,14,10,16],
    [4,5,9,7,6,14,12,13],
    [4,5,9,7,6,14,12,17],
    [4,5,9,9,9,2,3,9],
    [4,5,9,9,9,2,3,13],
    [4,5,9,9,9,2,3,14],
    [4,5,9,9,9,2,3,17],
    [4,5,9,9,9,2,8,3],
    [4,5,9,9,9,2,8,7],
    [4,5,9,9,9,6,13,12],
    [4,5,9,9,9,6,13,14],
    [4,5,9,9,9,6,13,17]]

private theorem badEight31Targets5_check :
    inverseCheck phase30Config badEight31Targets5 emptyTrie=true := by decide

private def badEight31Targets6 : List (List Nat) := [[4,5,9,9,9,6,18,2],
    [4,5,9,9,9,6,18,7],
    [8,10,14,2,6,9,11,0],
    [8,10,14,2,6,9,11,2],
    [8,10,14,2,6,9,11,4],
    [8,10,14,2,6,9,11,6],
    [8,10,14,2,6,9,13,3],
    [8,10,14,2,6,9,13,7],
    [8,10,14,2,6,14,10,10],
    [8,10,14,2,6,14,10,12],
    [8,10,14,2,6,14,10,14],
    [8,10,14,2,6,14,10,16]]

private theorem badEight31Targets6_check :
    inverseCheck phase30Config badEight31Targets6 emptyTrie=true := by decide

private def badEight31Targets7 : List (List Nat) := [[8,10,14,2,6,14,12,13],
    [8,10,14,2,6,14,12,17],
    [8,10,14,4,4,12,3,3],
    [8,10,14,4,4,12,3,4],
    [8,10,14,4,4,12,3,7],
    [8,10,14,4,4,12,7,13],
    [8,10,14,4,4,12,7,17],
    [8,10,14,9,4,2,3,9],
    [8,10,14,9,4,2,3,13],
    [8,10,14,9,4,2,3,14],
    [8,10,14,9,4,2,3,17],
    [8,10,14,9,4,2,8,3]]

private theorem badEight31Targets7_check :
    inverseCheck phase30Config badEight31Targets7 emptyTrie=true := by decide

private def badEight31Targets8 : List (List Nat) := [[8,10,14,9,4,2,8,7],
    [8,10,14,9,9,1,13,12],
    [8,10,14,9,9,1,13,14],
    [8,10,14,9,9,1,13,17],
    [8,10,14,9,9,1,18,2],
    [8,10,14,9,9,1,18,7],
    [8,10,18,12,6,4,11,0],
    [8,10,18,12,6,4,11,2],
    [8,10,18,12,6,4,11,4],
    [8,10,18,12,6,4,11,6],
    [8,10,18,12,6,4,13,3],
    [8,10,18,12,6,4,13,7]]

private theorem badEight31Targets8_check :
    inverseCheck phase30Config badEight31Targets8 emptyTrie=true := by decide

private def badEight31Targets9 : List (List Nat) := [[8,10,18,16,16,4,1,0],
    [8,10,18,16,16,4,1,2],
    [8,10,18,16,16,4,1,5],
    [8,10,18,16,16,4,1,7],
    [8,10,18,16,16,4,3,3],
    [8,10,18,16,16,4,3,8],
    [8,10,18,16,16,9,0,10],
    [8,10,18,16,16,9,0,12],
    [8,10,18,16,16,9,0,15],
    [8,10,18,16,16,9,0,17],
    [8,10,18,16,16,9,2,13],
    [8,10,18,16,16,9,2,18]]

private theorem badEight31Targets9_check :
    inverseCheck phase30Config badEight31Targets9 emptyTrie=true := by decide

private def badEight31Targets10 : List (List Nat) := [[8,10,18,18,18,11,13,2],
    [8,10,18,18,18,11,13,4],
    [8,10,18,18,18,11,13,7],
    [8,10,18,18,18,11,13,9],
    [8,10,18,18,18,11,17,12],
    [8,10,18,18,18,11,17,17],
    [8,10,18,18,18,16,3,3],
    [8,10,18,18,18,16,3,4],
    [8,10,18,18,18,16,3,7],
    [8,10,18,18,18,16,7,13],
    [8,10,18,18,18,16,7,17],
    [8,15,8,12,16,4,1,0]]

private theorem badEight31Targets10_check :
    inverseCheck phase30Config badEight31Targets10 emptyTrie=true := by decide

private def badEight31Targets11 : List (List Nat) := [[8,15,8,12,16,4,1,2],
    [8,15,8,12,16,4,1,5],
    [8,15,8,12,16,4,1,7],
    [8,15,8,12,16,4,3,3],
    [8,15,8,12,16,4,3,8],
    [8,15,8,12,16,9,0,10],
    [8,15,8,12,16,9,0,12],
    [8,15,8,12,16,9,0,15],
    [8,15,8,12,16,9,0,17],
    [8,15,8,12,16,9,2,13],
    [8,15,8,12,16,9,2,18],
    [8,15,8,17,6,4,11,0]]

private theorem badEight31Targets11_check :
    inverseCheck phase30Config badEight31Targets11 emptyTrie=true := by decide

private def badEight31Targets12 : List (List Nat) := [[8,15,8,17,6,4,11,2],
    [8,15,8,17,6,4,11,4],
    [8,15,8,17,6,4,11,6],
    [8,15,8,17,6,4,13,3],
    [8,15,8,17,6,4,13,7]]

private theorem badEight31Targets12_check :
    inverseCheck phase30Config badEight31Targets12 emptyTrie=true := by decide

private def badEight31TargetsAll : List (List Nat) := (((badEight31Targets0++(badEight31Targets1++badEight31Targets2))++(badEight31Targets3++(badEight31Targets4++badEight31Targets5)))++((badEight31Targets6++(badEight31Targets7++badEight31Targets8))++((badEight31Targets9++badEight31Targets10)++(badEight31Targets11++badEight31Targets12))))

private theorem badEight31TargetsAll_eq :
    (trieWords 8 badEightPhase31Trie)=badEight31TargetsAll := by decide

theorem bad_eight_phase30_empty_certificate :
    inverseCheck phase30Config (trieWords 8 badEightPhase31Trie) emptyTrie=true := by
  rw [badEight31TargetsAll_eq]
  change inverseCheck phase30Config (((badEight31Targets0++(badEight31Targets1++badEight31Targets2))++(badEight31Targets3++(badEight31Targets4++badEight31Targets5)))++((badEight31Targets6++(badEight31Targets7++badEight31Targets8))++((badEight31Targets9++badEight31Targets10)++(badEight31Targets11++badEight31Targets12)))) emptyTrie=true
  exact (inverse_check_append phase30Config ((badEight31Targets0++(badEight31Targets1++badEight31Targets2))++(badEight31Targets3++(badEight31Targets4++badEight31Targets5))) ((badEight31Targets6++(badEight31Targets7++badEight31Targets8))++((badEight31Targets9++badEight31Targets10)++(badEight31Targets11++badEight31Targets12))) emptyTrie
      (inverse_check_append phase30Config (badEight31Targets0++(badEight31Targets1++badEight31Targets2)) (badEight31Targets3++(badEight31Targets4++badEight31Targets5)) emptyTrie
      (inverse_check_append phase30Config badEight31Targets0 (badEight31Targets1++badEight31Targets2) emptyTrie
      badEight31Targets0_check (inverse_check_append phase30Config badEight31Targets1 badEight31Targets2 emptyTrie
      badEight31Targets1_check badEight31Targets2_check)) (inverse_check_append phase30Config badEight31Targets3 (badEight31Targets4++badEight31Targets5) emptyTrie
      badEight31Targets3_check (inverse_check_append phase30Config badEight31Targets4 badEight31Targets5 emptyTrie
      badEight31Targets4_check badEight31Targets5_check))) (inverse_check_append phase30Config (badEight31Targets6++(badEight31Targets7++badEight31Targets8)) ((badEight31Targets9++badEight31Targets10)++(badEight31Targets11++badEight31Targets12)) emptyTrie
      (inverse_check_append phase30Config badEight31Targets6 (badEight31Targets7++badEight31Targets8) emptyTrie
      badEight31Targets6_check (inverse_check_append phase30Config badEight31Targets7 badEight31Targets8 emptyTrie
      badEight31Targets7_check badEight31Targets8_check)) (inverse_check_append phase30Config (badEight31Targets9++badEight31Targets10) (badEight31Targets11++badEight31Targets12) emptyTrie
      (inverse_check_append phase30Config badEight31Targets9 badEight31Targets10 emptyTrie
      badEight31Targets9_check badEight31Targets10_check) (inverse_check_append phase30Config badEight31Targets11 badEight31Targets12 emptyTrie
      badEight31Targets11_check badEight31Targets12_check))))

theorem bad_eight_phase35_prefix_certificate :
    (trieWords 9 badEightPhase35Trie).all (fun xs => decide (xs.take 8∈badEightPhase35Targets))=true := by decide

#print axioms bad_eight_phase38_certificate
#print axioms bad_eight_phase36_certificate
#print axioms bad_eight_phase34_certificate
#print axioms bad_eight_phase32_certificate
#print axioms bad_eight_phase30_empty_certificate
#print axioms bad_eight_phase35_prefix_certificate

end UniformCapLeftTailDynamics.PhaseThirtyThirtyEightTenThirteenBadEightTables
