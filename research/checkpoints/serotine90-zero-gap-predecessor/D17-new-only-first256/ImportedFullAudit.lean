import P196.Direct196Nongrowth.D17First256Predecessors

namespace P196.Direct196Nongrowth.D17First256Predecessors.ImportedFullAudit
open SevenColumn
set_option autoImplicit false
set_option Elab.async false

example : P196.Direct196Nongrowth.D17First256Predecessors.rows.all P196.Direct196Nongrowth.D17First256Predecessors.rowCorrect = true := by
  exact P196.Direct196Nongrowth.D17First256Predecessors.checked_rows

example : P196.Direct196Nongrowth.D17First256Predecessors.rows.length = 256 := by
  exact P196.Direct196Nongrowth.D17First256Predecessors.row_count

example (target : List Nat) (parents : List (List Nat))
    (h : (target,parents) ∈ P196.Direct196Nongrowth.D17First256Predecessors.rows) :
    prefixPredecessors target = parents := by
  exact P196.Direct196Nongrowth.D17First256Predecessors.rows_correct target parents h

#print axioms P196.Direct196Nongrowth.D17First256Predecessors.checked_rows
#print axioms P196.Direct196Nongrowth.D17First256Predecessors.row_count
#print axioms P196.Direct196Nongrowth.D17First256Predecessors.rows_correct
end P196.Direct196Nongrowth.D17First256Predecessors.ImportedFullAudit
