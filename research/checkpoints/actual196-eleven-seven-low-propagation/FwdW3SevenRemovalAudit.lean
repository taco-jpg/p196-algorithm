import P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval

namespace P196.Root95Recovery134AuditFwdW3SevenRemoval
open SevenColumn SevenColumn.Certificate Agent124.CodeCert
open P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example : rowCheck bad0 [5,13,12]=true ∧
    rowCheck bad0 [11,7,4]=true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.first_layer

example : rowCheck bad1 [11,7,5]=true ∧
    rowCheck bad1 [11,7,6]=true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.second_layer

example : countUnremoved [] Agent124.FwdW3.fset=4194 := by
  exact P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.original_count

example :
    countUnremoved (bad2.map wordCode) Agent124.FwdW3.fset=4187 := by
  exact P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.remaining_count

example :
    retainedEdge [11,0,11] [5,10,5]=true ∧
    retainedEdge [11,11,0] [5,15,9]=true ∧
    retainedEdge [9,17,2] [4,18,10]=true ∧
    retainedEdge [9,17,11] [4,18,15]=true ∧
    retainedEdge [11,7,12] [5,13,15]=true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.required_targets_remain

example : bad0=[[2,16,15],[5,13,11],[11,7,3]] := rfl
example : bad1=[[2,16,15],[5,13,11],[11,7,3],[5,13,12],[11,7,4]] := rfl
example : bad2=[[2,16,15],[5,13,11],[11,7,3],[5,13,12],[11,7,4],[11,7,5],[11,7,6]] := rfl
example (bad : List (List Nat)) (w : List Nat) :
    blocked bad w=((lookupC Agent124.FwdW3.fset (wordCode w)).isNone || bad.contains w) := rfl
example (bad : List (List Nat)) (w : List Nat) :
    rowCheck bad w=(prefixPredecessors w).all (blocked bad) := rfl
example (bad : List Nat) : countUnremoved bad .empty=0 := rfl
example (bad : List Nat) (c r : Nat) (left right : CodeTree) :
    countUnremoved bad (.node c r left right)=countUnremoved bad left +
      (if bad.contains c then 0 else 1) + countUnremoved bad right := rfl
example (w : List Nat) : retained w=((lookupC Agent124.FwdW3.fset (wordCode w)).isSome && !bad2.contains w) := rfl
example (w p : List Nat) : retainedEdge w p=(retained w && retained p && (prefixPredecessors w).contains p) := rfl

end P196.Root95Recovery134AuditFwdW3SevenRemoval

#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.first_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.second_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.original_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.remaining_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.required_targets_remain
