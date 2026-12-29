import P196.Actual196NongrowthAdjacency.FwdW3TenRemoval

namespace P196.Serotine651AuditFwdW3TenRemoval
open SevenColumn SevenColumn.Certificate Agent124.CodeCert
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.FwdW3TenRemoval
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example :
    newSeeds.map wordCode = [9064,11270] ∧
    extra.map wordCode = [9064,11270,11269] ∧
    removed.length = 10 ∧ (removed.map wordCode).Nodup := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.key_bindings

example :
    prefixPredecessors [12,4,2] = [[6,2,1]] := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.additional_predecessor

example :
    FwdW3SevenRemoval.rowCheck seeds [5,13,12] = true ∧
    FwdW3SevenRemoval.rowCheck seeds [11,7,4] = true ∧
    FwdW3SevenRemoval.rowCheck seeds [12,4,2] = true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.first_layer

example :
    FwdW3SevenRemoval.rowCheck layer1 [11,7,5] = true ∧
    FwdW3SevenRemoval.rowCheck layer1 [11,7,6] = true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.second_layer

example :
    countNewlyRemoved (FwdW3SevenRemoval.bad2.map wordCode)
      (extra.map wordCode) Agent124.FwdW3.fset = 3 := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.newly_removed_count

example :
    FwdW3SevenRemoval.countUnremoved [] Agent124.FwdW3.fset = 4194 ∧
    FwdW3SevenRemoval.countUnremoved (removed.map wordCode)
      Agent124.FwdW3.fset = 4184 := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.remaining_count

example :
    retained [8,8,13] = true ∧
    retainedEdge [11,0,11] [5,10,5] = true ∧
    retainedEdge [11,11,0] [5,15,9] = true ∧
    retainedEdge [9,17,2] [4,18,10] = true ∧
    retainedEdge [9,17,11] [4,18,15] = true ∧
    retainedEdge [11,7,12] [5,13,15] = true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.required_targets_remain

example :
    (fixedNG3 6 2 1 12 4 2 0 ∧ NoOverflow [12,4,2] [6,2,1] 0 0) ∧
    (fixedNG3 5 10 5 11 0 11 0 ∧ NoOverflow [11,0,11] [5,10,5] 0 0) ∧
    (fixedNG3 5 15 9 11 11 0 1 ∧ NoOverflow [11,11,0] [5,15,9] 0 0) := by
  exact P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.carry_witnesses

example : newSeeds = [[6,2,1],[12,4,3]] := rfl
example : extra = newSeeds ++ [[12,4,2]] := rfl
example : seeds = FwdW3SevenRemoval.bad0 ++ newSeeds := rfl
example : layer1 = FwdW3SevenRemoval.bad1 ++ extra := rfl
example : removed = FwdW3SevenRemoval.bad2 ++ extra := rfl
example (bad more : List Nat) : countNewlyRemoved bad more .empty = 0 := rfl
example (bad more : List Nat) (c r : Nat) (left right : CodeTree) :
    countNewlyRemoved bad more (.node c r left right) =
      countNewlyRemoved bad more left +
        (if bad.contains c then 0 else if more.contains c then 1 else 0) +
        countNewlyRemoved bad more right := rfl
example (w : List Nat) :
    retained w = (FwdW3SevenRemoval.retained w && !extra.contains w) := rfl
example (w p : List Nat) :
    retainedEdge w p =
      (retained w && retained p && (prefixPredecessors w).contains p) := rfl
example (a b c x y z e : Nat) :
    fixedNG3 a b c x y z e =
      (a < 19 ∧ b < 19 ∧ c < 19 ∧ e < 2 ∧
      carry a (carry b (carry c e)) = 0 ∧
      x = lowDigit a 0 + lowDigit a (carry b (carry c e)) ∧
      y = lowDigit b (carry a 0) + lowDigit b (carry c e) ∧
      z = lowDigit c (carry b (carry a 0)) + lowDigit c e) := rfl

end P196.Serotine651AuditFwdW3TenRemoval

#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.key_bindings
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.additional_predecessor
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.first_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.second_layer
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.newly_removed_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.remaining_count
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.required_targets_remain
#print axioms P196.Actual196NongrowthAdjacency.FwdW3TenRemoval.carry_witnesses
