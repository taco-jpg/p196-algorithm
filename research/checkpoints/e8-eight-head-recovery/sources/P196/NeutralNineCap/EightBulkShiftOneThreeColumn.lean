import P196.NeutralNineCap.EightBulkShiftOneTwoColumnTrace

/-! Literal witnesses with three shared coefficients across phases8..15.
The entire eleven-cell prefix is retained. Every source has three
coefficients and its deeper inlet is binary. The first and second inlet
are computed through these same coefficients. Only the deeper inlet
remains independent across time; no actual suffix, cap, or return is
asserted. At the final crop, two next free coefficients are observed and
the final third placeholder is outside the eleven-cell comparison.
-/
namespace NeutralNineCap.EightBulkShiftOneThreeColumn

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkShiftOneHeadTrace
open NeutralNineCap.EightBulkShiftOneTwoColumnTrace (rootHeads)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

def rows : List (List (List Nat)) := [[[0,0,4],[0,0,4],[1,0,9],[1,1,9],[3,3,9],[3,6,12],[7,13,4],[7,11,8],[2,17,0]],[[1,0,9],[1,1,9],[3,3,9],[3,6,12],[7,13,4],[7,11,8],[16,2,17],[7,9,10],[9,0,0]],[[2,0,2],[2,2,2],[5,4,5],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[3,7,0]],[[3,0,0],[3,3,0],[7,6,0],[7,13,6],[16,6,13],[7,13,10],[16,7,1],[7,14,8],[8,17,0]],[[4,5,4],[4,9,9],[10,9,9],[1,0,9],[3,0,18],[3,3,9],[7,6,18],[7,13,15],[7,11,0]],[[5,4,5],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[16,3,7],[7,10,10],[1,1,0]],[[6,6,0],[6,12,6],[14,4,14],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[3,7,0]],[[7,5,4],[7,12,9],[16,5,0],[7,12,5],[16,4,12],[7,11,7],[16,2,16],[7,9,9],[9,9,0]],[[10,0,9],[1,1,9],[3,3,9],[3,6,12],[7,13,4],[7,11,8],[16,2,17],[7,9,10],[9,0,0]],[[11,0,2],[2,2,2],[5,4,5],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[3,7,0]],[[12,0,0],[3,3,0],[7,6,0],[7,13,6],[16,6,13],[7,13,10],[16,7,1],[7,14,8],[8,17,0]],[[13,5,4],[4,9,9],[10,9,9],[1,0,9],[3,0,18],[3,3,9],[7,6,18],[7,13,15],[7,11,0]],[[14,4,5],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[16,3,7],[7,10,10],[1,1,0]],[[15,6,0],[6,12,6],[14,4,14],[5,9,9],[12,9,9],[3,2,9],[7,4,18],[7,11,13],[3,7,0]],[[16,5,4],[7,12,9],[16,5,0],[7,12,5],[16,4,12],[7,11,7],[16,2,16],[7,9,9],[9,9,0]]]

def deeper : List (List Nat) := [[0,1,0,1,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0],[0,1,0,1,0,1,0,1],[0,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0],[0,1,0,1,0,1,0,1]]

def row (r i : Nat) : List Nat := (rows.getD r []).getD i []
def inlet (r i : Nat) : Nat := (deeper.getD r []).getD i 0
def firstCarry (r i : Nat) : Nat := exitCarry (row r i).tail.reverse (inlet r i)

/-- All fifteen saved initial heads have an exact three-column prefix
witness through every selected physical clock edge and its true crop. -/
theorem shared_three_column_traces : ∀ r : Fin 15,
    (row r.val 0).headD 0 = rootHeads.getD r.val 0 ∧
    ∀ i : Fin 8,
      (row r.val i.val).length = 3 ∧
      (∀ x ∈ row r.val i.val, x < 19) ∧ inlet r.val i.val < 2 ∧
      firstCarry r.val i.val < 2 ∧
      prefixFrame (rightFrameAt (8+i.val))
        (word (8+i.val) ++ row r.val i.val) (inlet r.val i.val) =
        ((rightFrameAt (8+i.val)).targetLeft ++ word (9+i.val) ++
          row r.val (i.val+1)).take 11 := by
  decide +kernel

/-- The same literal rows project to the existing scalar relation, with
the reverse inlet through the same two subsequent coefficients. -/
theorem scalar_projection : ∀ r : Fin 15, ∀ i : Fin 8,
    rawPrefix (8+i.val) ((row r.val i.val).headD 0) (firstCarry r.val i.val) =
      requiredPrefix (8+i.val) ((row r.val (i.val+1)).headD 0) := by
  decide +kernel

/-- A head3 witness remains distinct from the reference16, even with all
three columns shared. This is only a necessary-prefix counterexample. -/
theorem head_three_nonreference :
    (row 3 0).headD 0 = 3 ∧
    3 ≤ (row 3 0).headD 0 ∧
    (row 3 0).headD 0 ≠ (word 8).headD 0 ∧
    (∀ i : Fin 8, inlet 3 i.val = 0) := by
  decide +kernel

#print axioms shared_three_column_traces
#print axioms scalar_projection
#print axioms head_three_nonreference

end NeutralNineCap.EightBulkShiftOneThreeColumn
