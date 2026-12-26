import P196.NeutralNineCap.EightBulkShiftOneHeadTrace

/-! Exact shared two-column witnesses through the physical phase8..15
prefixes. Deeper reverse inlets remain independent. No full exterior
acceptance, actual evolving deeper suffix, or cap existence is asserted.
The final moving crop observes the next head only; the final second-cell
placeholder is never constrained by the ten-cell comparison.
-/
namespace NeutralNineCap.EightBulkShiftOneTwoColumnTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkShiftOneHeadTrace

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def rootHeads : List Nat := [0,1,2,3,4,5,6,7,10,11,12,13,14,15,16]

def heads : List (List Nat) := [[0,0,1,1,3,3,7,7,9],
  [1,1,3,3,7,7,16,7,9],
  [2,2,5,5,12,3,7,7,2],
  [3,3,7,7,16,7,16,7,6],
  [4,4,10,1,3,3,7,7,6],
  [5,5,12,3,7,7,16,7,9],
  [6,6,14,5,12,3,7,7,2],
  [7,7,16,7,16,7,16,7,9],
  [10,1,3,3,7,7,16,7,9],
  [11,2,5,5,12,3,7,7,2],
  [12,3,7,7,16,7,16,7,6],
  [13,4,10,1,3,3,7,7,6],
  [14,5,12,3,7,7,16,7,9],
  [15,6,14,5,12,3,7,7,2],
  [16,7,16,7,16,7,16,7,9]]

def seconds : List (List Nat) := [[0,0,0,1,2,5,11,9,0],
  [0,1,3,6,13,11,2,9,0],
  [0,2,4,9,9,2,4,11,0],
  [0,3,6,13,6,13,6,13,0],
  [5,9,9,0,0,3,6,13,0],
  [4,9,9,2,4,11,2,9,0],
  [6,12,4,9,9,2,4,11,0],
  [5,12,5,12,4,11,2,9,0],
  [0,1,3,6,13,11,2,9,0],
  [0,2,4,9,9,2,4,11,0],
  [0,3,6,13,6,13,6,13,0],
  [5,9,9,0,0,3,6,13,0],
  [4,9,9,2,4,11,2,9,0],
  [6,12,4,9,9,2,4,11,0],
  [5,12,5,12,4,11,2,9,0]]

def deeper : List (List Nat) := [[0,0,0,0,0,1,0,1],
  [0,1,0,1,0,0,0,1],
  [0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,1],
  [0,0,0,1,0,0,0,0],
  [0,1,0,0,0,0,0,1],
  [0,1,0,1,0,0,0,1],
  [0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,1],
  [0,0,0,1,0,0,0,0],
  [0,1,0,0,0,0,0,1]]

def head (r i : Nat) : Nat := ((heads.getD r []).getD i 0)
def second (r i : Nat) : Nat := ((seconds.getD r []).getD i 0)
def inlet (r i : Nat) : Nat := ((deeper.getD r []).getD i 0)
def firstCarry (r i : Nat) : Nat := (second r i + inlet r i) / 10

/-- Each listed root has a complete ten-cell prefix witness for all eight
physical clock edges. The first-cell inlet is computed from the SAME
second coefficient and deeper inlet; it is not independently selected. -/
theorem shared_two_column_traces : ∀ r : Fin 15,
    head r.val 0 = rootHeads.getD r.val 0 ∧
    ∀ i : Fin 8,
      head r.val i.val < 19 ∧ second r.val i.val < 19 ∧ inlet r.val i.val < 2 ∧
      firstCarry r.val i.val < 2 ∧
      prefixFrame (rightFrameAt (8 + i.val))
        (word (8 + i.val) ++ [head r.val i.val, second r.val i.val])
        (inlet r.val i.val) =
        ((rightFrameAt (8 + i.val)).targetLeft ++ word (9 + i.val) ++
          [head r.val (i.val + 1), second r.val (i.val + 1)]).take 10 := by
  decide +kernel

/-- The same data also satisfy the previously defined one-head relation,
using the coupled first inlet, including its actual last crop. -/
theorem scalar_projection : ∀ r : Fin 15, ∀ i : Fin 8,
    rawPrefix (8 + i.val) (head r.val i.val) (firstCarry r.val i.val) =
      requiredPrefix (8 + i.val) (head r.val (i.val + 1)) := by
  decide +kernel

/-- Positivity of the first cropped head does not force the reference16
inside this necessary two-column relation. This witness starts with15;
its final observed next head is2. No physical-cap counterexample follows. -/
theorem positive_nonreference_example :
    head 13 0 = 15 ∧ 0 < head 13 0 ∧ head 13 0 ≠ (word 8).headD 0 ∧
      head 13 8 = 2 := by
  decide +kernel

#print axioms shared_two_column_traces
#print axioms scalar_projection
#print axioms positive_nonreference_example

end NeutralNineCap.EightBulkShiftOneTwoColumnTrace
