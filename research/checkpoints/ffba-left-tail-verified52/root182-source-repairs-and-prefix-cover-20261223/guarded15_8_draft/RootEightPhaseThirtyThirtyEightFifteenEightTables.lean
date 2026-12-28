import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightFifteenEightPrefixes

/-! Complete-prefix certificates for the late fifteen/eight earlier branch.
All inverse rows are necessary prefixes of full padded maps. The final empty
table is used only after the arbitrary-word cover theorem has supplied an
actual prefix. No existence assertion or finite source-length bound is made. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase32Config : PrefixConfig :=
  ⟨0,1,0,3,false,[[]],[0,1],[]⟩

def phase30Config : PrefixConfig :=
  ⟨0,1,1,5,false,[[]],[0,1],[6]⟩

def phase35SixteenTargets : List (List Nat) :=
  [[7,5,2,11,18,16,11],
    [7,5,2,11,18,16,15]]

def phase33Trie : DigitTrie :=
  .node false [(12, .node false [(9, .node false [(10, .node false [(14, .node false [(4, .node false [(3, .node false [(12, .node true [ ]),(14, .node true [ ]),(16, .node true [ ]),(18, .node true [ ]) ]) ]),(9, .node false [(3, .node false [(2, .node true [ ]),(4, .node true [ ]),(6, .node true [ ]),(8, .node true [ ]) ]) ]) ]),(18, .node false [(18, .node false [(13, .node false [(1, .node true [ ]),(3, .node true [ ]),(6, .node true [ ]),(8, .node true [ ]) ]),(17, .node false [(11, .node true [ ]),(13, .node true [ ]),(16, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]) ]) ]) ]

def phase31Trie : DigitTrie :=
  .node false [(4, .node false [(0, .node false [(9, .node false [(9, .node false [(9, .node false [(12, .node false [(0, .node true [ ]),(1, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]) ]),(14, .node false [(1, .node true [ ]),(2, .node true [ ]),(3, .node true [ ]),(4, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]),(8, .node true [ ]),(9, .node true [ ]) ]) ]),(14, .node false [(11, .node false [(10, .node true [ ]),(11, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(13, .node false [(11, .node true [ ]),(12, .node true [ ]),(13, .node true [ ]),(14, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]),(18, .node true [ ]) ]) ]) ]),(14, .node false [(14, .node false [(1, .node false [(11, .node true [ ]),(12, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(3, .node false [(9, .node true [ ]),(11, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(16, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]),(14, .node false [(14, .node false [(4, .node false [(2, .node false [(1, .node true [ ]),(2, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]) ]),(4, .node false [(1, .node true [ ]),(2, .node true [ ]),(4, .node true [ ]),(6, .node true [ ]),(7, .node true [ ]),(8, .node true [ ]) ]) ]),(9, .node false [(1, .node false [(11, .node true [ ]),(12, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(3, .node false [(9, .node true [ ]),(11, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(16, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]) ]),(5, .node false [(9, .node false [(9, .node false [(9, .node false [(2, .node false [(1, .node true [ ]),(2, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]) ]),(4, .node false [(1, .node true [ ]),(2, .node true [ ]),(4, .node true [ ]),(6, .node true [ ]),(7, .node true [ ]),(8, .node true [ ]) ]),(6, .node false [(9, .node true [ ]),(11, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(8, .node false [(11, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(16, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]) ]) ]),(8, .node false [(10, .node false [(14, .node false [(4, .node false [(4, .node false [(12, .node false [(0, .node true [ ]),(1, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]) ]),(14, .node false [(1, .node true [ ]),(2, .node true [ ]),(3, .node true [ ]),(4, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]),(8, .node true [ ]),(9, .node true [ ]) ]) ]) ]),(9, .node false [(4, .node false [(2, .node false [(1, .node true [ ]),(2, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]) ]),(4, .node false [(1, .node true [ ]),(2, .node true [ ]),(4, .node true [ ]),(6, .node true [ ]),(7, .node true [ ]),(8, .node true [ ]) ]) ]),(9, .node false [(1, .node false [(11, .node true [ ]),(12, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(3, .node false [(9, .node true [ ]),(11, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(16, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]),(18, .node false [(18, .node false [(18, .node false [(11, .node false [(10, .node true [ ]),(11, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]) ]),(13, .node false [(11, .node true [ ]),(12, .node true [ ]),(13, .node true [ ]),(14, .node true [ ]),(15, .node true [ ]),(16, .node true [ ]),(18, .node true [ ]) ]),(16, .node false [(0, .node true [ ]),(1, .node true [ ]),(4, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]),(9, .node true [ ]) ]),(18, .node false [(1, .node true [ ]),(2, .node true [ ]),(3, .node true [ ]),(5, .node true [ ]),(6, .node true [ ]),(8, .node true [ ]) ]) ]) ]) ]) ]) ]) ]

theorem phase35_sixteen_targets_certificate :
    (trieWords 8 phase35Trie).all (fun xs =>
      decide (xs.tail.tail.tail.tail.tail.headD 0=16 →
        xs.take 7∈phase35SixteenTargets))=true := by
  decide

theorem phase34_sixteen_prefix_certificate :
    inverseCheck phase34Config phase35SixteenTargets phase33Trie=true := by
  decide

private def phase33Targets0 : List (List Nat) :=
  [[12,9,10,14,4,3,12],
    [12,9,10,14,4,3,14],
    [12,9,10,14,4,3,16],
    [12,9,10,14,4,3,18]]

private def phase33Targets1 : List (List Nat) :=
  [[12,9,10,14,9,3,2],
    [12,9,10,14,9,3,4],
    [12,9,10,14,9,3,6],
    [12,9,10,14,9,3,8]]

private def phase33Targets2 : List (List Nat) :=
  [[12,9,10,18,18,13,1],
    [12,9,10,18,18,13,3],
    [12,9,10,18,18,13,6],
    [12,9,10,18,18,13,8]]

private def phase33Targets3 : List (List Nat) :=
  [[12,9,10,18,18,17,11],
    [12,9,10,18,18,17,13],
    [12,9,10,18,18,17,16],
    [12,9,10,18,18,17,18]]

private def phase33Targets : List (List Nat) :=
  phase33Targets0++phase33Targets1++phase33Targets2++phase33Targets3

private theorem phase33Targets_words :
    trieWords 7 phase33Trie=phase33Targets := by
  decide

private theorem phase33Targets0_check :
    inverseCheck phase32Config phase33Targets0 phase31Trie=true := by
  decide

private theorem phase33Targets1_check :
    inverseCheck phase32Config phase33Targets1 phase31Trie=true := by
  decide

private theorem phase33Targets2_check :
    inverseCheck phase32Config phase33Targets2 phase31Trie=true := by
  decide

private theorem phase33Targets3_check :
    inverseCheck phase32Config phase33Targets3 phase31Trie=true := by
  decide

theorem phase32_prefix_certificate :
    inverseCheck phase32Config (trieWords 7 phase33Trie) phase31Trie=true := by
  rw [phase33Targets_words]
  change inverseCheck phase32Config (phase33Targets0++phase33Targets1++phase33Targets2++phase33Targets3) phase31Trie=true
  exact (inverse_check_append phase32Config phase33Targets0 (phase33Targets1++phase33Targets2++phase33Targets3) phase31Trie
      phase33Targets0_check (inverse_check_append phase32Config phase33Targets1 (phase33Targets2++phase33Targets3) phase31Trie
      phase33Targets1_check (inverse_check_append phase32Config phase33Targets2 (phase33Targets3) phase31Trie
      phase33Targets2_check phase33Targets3_check)))

private def phase31Targets0 : List (List Nat) :=
  [[4,0,9,9,9,12,0],
    [4,0,9,9,9,12,1],
    [4,0,9,9,9,12,5],
    [4,0,9,9,9,12,6],
    [4,0,9,9,9,14,1],
    [4,0,9,9,9,14,2],
    [4,0,9,9,9,14,3],
    [4,0,9,9,9,14,4],
    [4,0,9,9,9,14,5],
    [4,0,9,9,9,14,6],
    [4,0,9,9,9,14,8],
    [4,0,9,9,9,14,9]]

private def phase31Targets1 : List (List Nat) :=
  [[4,0,9,9,14,11,10],
    [4,0,9,9,14,11,11],
    [4,0,9,9,14,11,15],
    [4,0,9,9,14,11,16],
    [4,0,9,9,14,13,11],
    [4,0,9,9,14,13,12],
    [4,0,9,9,14,13,13],
    [4,0,9,9,14,13,14],
    [4,0,9,9,14,13,15],
    [4,0,9,9,14,13,16],
    [4,0,9,9,14,13,18],
    [4,0,9,14,14,1,11]]

private def phase31Targets2 : List (List Nat) :=
  [[4,0,9,14,14,1,12],
    [4,0,9,14,14,1,15],
    [4,0,9,14,14,1,16],
    [4,0,9,14,14,3,9],
    [4,0,9,14,14,3,11],
    [4,0,9,14,14,3,12],
    [4,0,9,14,14,3,14],
    [4,0,9,14,14,3,16],
    [4,0,9,14,14,3,17],
    [4,0,9,14,14,3,18],
    [4,0,14,14,4,2,1],
    [4,0,14,14,4,2,2]]

private def phase31Targets3 : List (List Nat) :=
  [[4,0,14,14,4,2,5],
    [4,0,14,14,4,2,6],
    [4,0,14,14,4,4,1],
    [4,0,14,14,4,4,2],
    [4,0,14,14,4,4,4],
    [4,0,14,14,4,4,6],
    [4,0,14,14,4,4,7],
    [4,0,14,14,4,4,8],
    [4,0,14,14,9,1,11],
    [4,0,14,14,9,1,12],
    [4,0,14,14,9,1,15],
    [4,0,14,14,9,1,16]]

private def phase31Targets4 : List (List Nat) :=
  [[4,0,14,14,9,3,9],
    [4,0,14,14,9,3,11],
    [4,0,14,14,9,3,12],
    [4,0,14,14,9,3,14],
    [4,0,14,14,9,3,16],
    [4,0,14,14,9,3,17],
    [4,0,14,14,9,3,18],
    [4,5,9,9,9,2,1],
    [4,5,9,9,9,2,2],
    [4,5,9,9,9,2,5],
    [4,5,9,9,9,2,6],
    [4,5,9,9,9,4,1]]

private def phase31Targets5 : List (List Nat) :=
  [[4,5,9,9,9,4,2],
    [4,5,9,9,9,4,4],
    [4,5,9,9,9,4,6],
    [4,5,9,9,9,4,7],
    [4,5,9,9,9,4,8],
    [4,5,9,9,9,6,9],
    [4,5,9,9,9,6,11],
    [4,5,9,9,9,6,12],
    [4,5,9,9,9,6,14],
    [4,5,9,9,9,6,15],
    [4,5,9,9,9,6,16],
    [4,5,9,9,9,8,11]]

private def phase31Targets6 : List (List Nat) :=
  [[4,5,9,9,9,8,12],
    [4,5,9,9,9,8,14],
    [4,5,9,9,9,8,16],
    [4,5,9,9,9,8,17],
    [4,5,9,9,9,8,18],
    [8,10,14,4,4,12,0],
    [8,10,14,4,4,12,1],
    [8,10,14,4,4,12,5],
    [8,10,14,4,4,12,6],
    [8,10,14,4,4,14,1],
    [8,10,14,4,4,14,2],
    [8,10,14,4,4,14,3]]

private def phase31Targets7 : List (List Nat) :=
  [[8,10,14,4,4,14,4],
    [8,10,14,4,4,14,5],
    [8,10,14,4,4,14,6],
    [8,10,14,4,4,14,8],
    [8,10,14,4,4,14,9],
    [8,10,14,9,4,2,1],
    [8,10,14,9,4,2,2],
    [8,10,14,9,4,2,5],
    [8,10,14,9,4,2,6],
    [8,10,14,9,4,4,1],
    [8,10,14,9,4,4,2],
    [8,10,14,9,4,4,4]]

private def phase31Targets8 : List (List Nat) :=
  [[8,10,14,9,4,4,6],
    [8,10,14,9,4,4,7],
    [8,10,14,9,4,4,8],
    [8,10,14,9,9,1,11],
    [8,10,14,9,9,1,12],
    [8,10,14,9,9,1,15],
    [8,10,14,9,9,1,16],
    [8,10,14,9,9,3,9],
    [8,10,14,9,9,3,11],
    [8,10,14,9,9,3,12],
    [8,10,14,9,9,3,14],
    [8,10,14,9,9,3,16]]

private def phase31Targets9 : List (List Nat) :=
  [[8,10,14,9,9,3,17],
    [8,10,14,9,9,3,18],
    [8,10,18,18,18,11,10],
    [8,10,18,18,18,11,11],
    [8,10,18,18,18,11,15],
    [8,10,18,18,18,11,16],
    [8,10,18,18,18,13,11],
    [8,10,18,18,18,13,12],
    [8,10,18,18,18,13,13],
    [8,10,18,18,18,13,14],
    [8,10,18,18,18,13,15],
    [8,10,18,18,18,13,16]]

private def phase31Targets10 : List (List Nat) :=
  [[8,10,18,18,18,13,18],
    [8,10,18,18,18,16,0],
    [8,10,18,18,18,16,1],
    [8,10,18,18,18,16,4],
    [8,10,18,18,18,16,5],
    [8,10,18,18,18,16,6],
    [8,10,18,18,18,16,9],
    [8,10,18,18,18,18,1],
    [8,10,18,18,18,18,2],
    [8,10,18,18,18,18,3],
    [8,10,18,18,18,18,5],
    [8,10,18,18,18,18,6]]

private def phase31Targets11 : List (List Nat) :=
  [[8,10,18,18,18,18,8]]

private def phase31Targets : List (List Nat) :=
  phase31Targets0++phase31Targets1++phase31Targets2++phase31Targets3++phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11

private theorem phase31Targets_words :
    trieWords 7 phase31Trie=phase31Targets := by
  decide

private theorem phase31Targets0_check :
    inverseCheck phase30Config phase31Targets0 emptyTrie=true := by
  decide

private theorem phase31Targets1_check :
    inverseCheck phase30Config phase31Targets1 emptyTrie=true := by
  decide

private theorem phase31Targets2_check :
    inverseCheck phase30Config phase31Targets2 emptyTrie=true := by
  decide

private theorem phase31Targets3_check :
    inverseCheck phase30Config phase31Targets3 emptyTrie=true := by
  decide

private theorem phase31Targets4_check :
    inverseCheck phase30Config phase31Targets4 emptyTrie=true := by
  decide

private theorem phase31Targets5_check :
    inverseCheck phase30Config phase31Targets5 emptyTrie=true := by
  decide

private theorem phase31Targets6_check :
    inverseCheck phase30Config phase31Targets6 emptyTrie=true := by
  decide

private theorem phase31Targets7_check :
    inverseCheck phase30Config phase31Targets7 emptyTrie=true := by
  decide

private theorem phase31Targets8_check :
    inverseCheck phase30Config phase31Targets8 emptyTrie=true := by
  decide

private theorem phase31Targets9_check :
    inverseCheck phase30Config phase31Targets9 emptyTrie=true := by
  decide

private theorem phase31Targets10_check :
    inverseCheck phase30Config phase31Targets10 emptyTrie=true := by
  decide

private theorem phase31Targets11_check :
    inverseCheck phase30Config phase31Targets11 emptyTrie=true := by
  decide

theorem phase30_empty_certificate :
    inverseCheck phase30Config (trieWords 7 phase31Trie) emptyTrie=true := by
  rw [phase31Targets_words]
  change inverseCheck phase30Config (phase31Targets0++phase31Targets1++phase31Targets2++phase31Targets3++phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie=true
  exact (inverse_check_append phase30Config phase31Targets0 (phase31Targets1++phase31Targets2++phase31Targets3++phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets0_check (inverse_check_append phase30Config phase31Targets1 (phase31Targets2++phase31Targets3++phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets1_check (inverse_check_append phase30Config phase31Targets2 (phase31Targets3++phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets2_check (inverse_check_append phase30Config phase31Targets3 (phase31Targets4++phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets3_check (inverse_check_append phase30Config phase31Targets4 (phase31Targets5++phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets4_check (inverse_check_append phase30Config phase31Targets5 (phase31Targets6++phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets5_check (inverse_check_append phase30Config phase31Targets6 (phase31Targets7++phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets6_check (inverse_check_append phase30Config phase31Targets7 (phase31Targets8++phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets7_check (inverse_check_append phase30Config phase31Targets8 (phase31Targets9++phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets8_check (inverse_check_append phase30Config phase31Targets9 (phase31Targets10++phase31Targets11) emptyTrie
      phase31Targets9_check (inverse_check_append phase30Config phase31Targets10 (phase31Targets11) emptyTrie
      phase31Targets10_check phase31Targets11_check)))))))))))

#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables.phase35_sixteen_targets_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables.phase34_sixteen_prefix_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables.phase32_prefix_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables.phase30_empty_certificate
end UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightTables
