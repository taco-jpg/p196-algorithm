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

theorem second_layer : rowCheck bad1 [11,7,5]=true ∧
    rowCheck bad1 [11,7,6]=true := by decide

def countUnremoved (bad : List Nat) : CodeTree → Nat
  | .empty => 0
  | .node c _ left right => countUnremoved bad left +
      (if bad.contains c then 0 else 1) + countUnremoved bad right

theorem original_count : countUnremoved [] Agent124.FwdW3.fset=4194 := by decide

theorem remaining_count :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.fset=4187 := by decide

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

end P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval

#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.first_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.second_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.original_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.remaining_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.required_targets_remain
