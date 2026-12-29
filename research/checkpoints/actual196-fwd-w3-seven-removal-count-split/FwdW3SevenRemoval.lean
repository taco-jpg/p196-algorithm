import P196.Agent124ForwardInvariant.A124W3Tree

/-! Source checkpoint. Finite removal certificates against the original FwdW3
tree. This file does not assert an actual-orbit invariant for the remaining set. -/
namespace P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval
open SevenColumn SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def bad0 : List (List Nat) := [[2,16,15],[5,13,11],[11,7,3]]
def bad1 : List (List Nat) := bad0 ++ [[5,13,12],[11,7,4]]
def bad2 : List (List Nat) := bad1 ++ [[11,7,5],[11,7,6]]

def blocked (bad : List (List Nat)) (w : List Nat) : Bool :=
  (lookupC Agent124.FwdW3.fset (wordCode w)).isNone || bad.contains w

def rowCheck (bad : List (List Nat)) (w : List Nat) : Bool :=
  (prefixPredecessors w).all (blocked bad)

theorem first_layer : rowCheck bad0 [5,13,12]=true ∧
    rowCheck bad0 [11,7,4]=true := by decide
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.first_layer

theorem second_layer : rowCheck bad1 [11,7,5]=true ∧
    rowCheck bad1 [11,7,6]=true := by decide
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.second_layer

def countUnremoved (bad : List Nat) : CodeTree → Nat
  | .empty => 0
  | .node c _ left right => countUnremoved bad left +
      (if bad.contains c then 0 else 1) + countUnremoved bad right

private theorem leaf0000_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0000=262 := by decide

private theorem leaf0000_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0000=262 := by decide

private theorem leaf0001_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0001=261 := by decide

private theorem leaf0001_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0001=260 := by decide

private theorem leaf0002_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0002=261 := by decide

private theorem leaf0002_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0002=261 := by decide

private theorem leaf0003_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0003=261 := by decide

private theorem leaf0003_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0003=259 := by decide

private theorem leaf0004_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0004=262 := by decide

private theorem leaf0004_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0004=262 := by decide

private theorem leaf0005_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0005=261 := by decide

private theorem leaf0005_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0005=261 := by decide

private theorem leaf0006_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0006=261 := by decide

private theorem leaf0006_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0006=261 := by decide

private theorem leaf0007_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0007=261 := by decide

private theorem leaf0007_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0007=261 := by decide

private theorem leaf0008_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0008=262 := by decide

private theorem leaf0008_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0008=262 := by decide

private theorem leaf0009_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0009=261 := by decide

private theorem leaf0009_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0009=257 := by decide

private theorem leaf0010_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0010=261 := by decide

private theorem leaf0010_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0010=261 := by decide

private theorem leaf0011_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0011=261 := by decide

private theorem leaf0011_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0011=261 := by decide

private theorem leaf0012_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0012=261 := by decide

private theorem leaf0012_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0012=261 := by decide

private theorem leaf0013_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0013=261 := by decide

private theorem leaf0013_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0013=261 := by decide

private theorem leaf0014_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0014=261 := by decide

private theorem leaf0014_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0014=261 := by decide

private theorem leaf0015_original_count :
    countUnremoved [] Agent124.FwdW3.leaf0015=261 := by decide

private theorem leaf0015_remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0015=261 := by decide

theorem original_count : countUnremoved [] Agent124.FwdW3.fset=4194 := by
  change ((((countUnremoved [] Agent124.FwdW3.leaf0000 + 1 + countUnremoved [] Agent124.FwdW3.leaf0001) + 1 + (countUnremoved [] Agent124.FwdW3.leaf0002 + 1 + countUnremoved [] Agent124.FwdW3.leaf0003)) + 1 + ((countUnremoved [] Agent124.FwdW3.leaf0004 + 1 + countUnremoved [] Agent124.FwdW3.leaf0005) + 1 + (countUnremoved [] Agent124.FwdW3.leaf0006 + 1 + countUnremoved [] Agent124.FwdW3.leaf0007))) + 1 + (((countUnremoved [] Agent124.FwdW3.leaf0008 + 1 + countUnremoved [] Agent124.FwdW3.leaf0009) + 1 + (countUnremoved [] Agent124.FwdW3.leaf0010 + 1 + countUnremoved [] Agent124.FwdW3.leaf0011)) + 1 + ((countUnremoved [] Agent124.FwdW3.leaf0012 + 1 + countUnremoved [] Agent124.FwdW3.leaf0013) + 1 + (countUnremoved [] Agent124.FwdW3.leaf0014 + 1 + countUnremoved [] Agent124.FwdW3.leaf0015))))=4194
  simp only [leaf0000_original_count,
    leaf0001_original_count,
    leaf0002_original_count,
    leaf0003_original_count,
    leaf0004_original_count,
    leaf0005_original_count,
    leaf0006_original_count,
    leaf0007_original_count,
    leaf0008_original_count,
    leaf0009_original_count,
    leaf0010_original_count,
    leaf0011_original_count,
    leaf0012_original_count,
    leaf0013_original_count,
    leaf0014_original_count,
    leaf0015_original_count, Nat.reduceAdd]
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.original_count

theorem remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.fset=4187 := by
  change ((((countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0000 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0001) + 1 + (countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0002 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0003)) + 1 + ((countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0004 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0005) + 1 + (countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0006 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0007))) + 1 + (((countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0008 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0009) + 1 + (countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0010 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0011)) + 1 + ((countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0012 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0013) + 1 + (countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0014 + 1 + countUnremoved (bad2.map wordCode) Agent124.FwdW3.leaf0015))))=4187
  simp only [leaf0000_remaining_count,
    leaf0001_remaining_count,
    leaf0002_remaining_count,
    leaf0003_remaining_count,
    leaf0004_remaining_count,
    leaf0005_remaining_count,
    leaf0006_remaining_count,
    leaf0007_remaining_count,
    leaf0008_remaining_count,
    leaf0009_remaining_count,
    leaf0010_remaining_count,
    leaf0011_remaining_count,
    leaf0012_remaining_count,
    leaf0013_remaining_count,
    leaf0014_remaining_count,
    leaf0015_remaining_count, Nat.reduceAdd]
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.remaining_count

def retained (w : List Nat) : Bool :=
  (lookupC Agent124.FwdW3.fset (wordCode w)).isSome && !bad2.contains w

def retainedEdge (w p : List Nat) : Bool :=
  retained w && retained p && (prefixPredecessors w).contains p

theorem required_targets_remain :
    retainedEdge [11,0,11] [5,10,5]=true ∧
    retainedEdge [11,11,0] [5,15,9]=true ∧
    retainedEdge [9,17,2] [4,18,10]=true ∧
    retainedEdge [9,17,11] [4,18,15]=true ∧
    retainedEdge [11,7,12] [5,13,15]=true := by decide
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.required_targets_remain

end P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval

