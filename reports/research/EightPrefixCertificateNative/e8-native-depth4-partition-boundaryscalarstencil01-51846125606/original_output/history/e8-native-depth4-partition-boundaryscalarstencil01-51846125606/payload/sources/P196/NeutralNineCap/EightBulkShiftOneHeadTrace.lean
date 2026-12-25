import P196.NeutralNineCap.EightBulkRotation
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! A candidate scalar trace across the second physical crop block.

The exact known bulk prefix and its final cropped coefficient are checked
against the imported physical frames. The eight tail carries below are
chosen independently. No common tails, complete Accept hypotheses, or
physical right-cap construction are asserted.

The statements concern only this finite prefix relation.
-/
namespace NeutralNineCap.EightBulkShiftOneHeadTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false

def chosenHead (i : Nat) : Nat := [0,0,1,1,3,3,7,7].getD i 0
def chosenTailCarry (i : Nat) : Nat := [0,0,0,0,0,0,0,1].getD i 0

/-- This is the exact prefix calculation appearing in the existing
take_window_prefix theorem. A physical consumer would have to identify
c with exitCarry of its own remaining source tail. -/
def rawPrefix (t x c : Nat) : List Nat :=
  RenewalPrefixBarrier.prefixFrame (rightFrameAt t) (word t ++ [x]) c

/-- At an uncropped edge this retains the next head. At the final crop
its nine entries end with the next bulk word, so y is discarded. -/
def requiredPrefix (t y : Nat) : List Nat :=
  ((rightFrameAt t).targetLeft ++ word (EightBulkRotation.next t) ++ [y]).take 9

/-- Only these eight literal prefix checks are claimed. Every known
bulk coefficient is compared, together with the ninth raw coefficient. -/
theorem shift_one_prefix_trace : ∀ i : Fin 8,
    shift (8 + i.val) = 1 ∧
    chosenHead i.val < 19 ∧ chosenTailCarry i.val < 2 ∧
    rawPrefix (8 + i.val) (chosenHead i.val) (chosenTailCarry i.val) =
      requiredPrefix (8 + i.val) (chosenHead (i.val + 1)) := by
  decide +kernel

/-- The trace starts with a nonreference coefficient in the even row
and remains nonreference in the following odd row. -/
theorem initial_reference_mismatch :
    chosenHead 0 = 0 ∧ (word 8).headD 0 = 16 ∧
    chosenHead 1 = 0 ∧ (word 9).headD 0 = 7 ∧
    chosenHead 0 ≠ (word 8).headD 0 ∧ chosenHead 1 ≠ (word 9).headD 0 := by
  decide +kernel

/-- The last raw coefficient is the required16 at the actual crop.
This equation contains no assertion about the next free cap head. -/
theorem final_cropped_coefficient :
    (rightFrameAt 15).targetLeft.length = 1 ∧
    rawPrefix 15 (chosenHead 7) (chosenTailCarry 7) =
      (rightFrameAt 15).targetLeft ++ word 16 ∧
    (rawPrefix 15 (chosenHead 7) (chosenTailCarry 7)).getD 8 0 = 16 := by
  decide +kernel

#print axioms shift_one_prefix_trace
#print axioms initial_reference_mismatch
#print axioms final_cropped_coefficient

end NeutralNineCap.EightBulkShiftOneHeadTrace
