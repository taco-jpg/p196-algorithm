import P196.NeutralNineCap.EightBulkRotation
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! A literal second-column continuation of the opening prefix relation.

The first free source heads are0,10,0,10,0,10,0,10. The same second
coefficient and binary deeper inlet determine its reverse tail carry
and its next coefficient. Every ten-cell prefix is compared with the
actual original frame and moving target crop.

The deeper inlets are chosen independently across time. No common
physical suffix evolution, complete Accept, or cap existence is claimed.
-/
namespace NeutralNineCap.EightBulkOpeningSecondTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false

/-- Entry8 is the first free target coefficient after the phase7 crop;
entries0 through7 are second free source coefficients. -/
def column (t : Nat) : Nat := [0,0,1,1,3,3,7,7,15].getD t 0

def sourceHead (t : Nat) : Nat := if t % 2 = 0 then 0 else 10
def deeperCarry (_t : Nat) : Nat := 0
def tailCarry (t : Nat) : Nat := (column t + deeperCarry t) / 10

def rawPrefix (t : Nat) : List Nat :=
  prefixFrame (rightFrameAt t) (word t ++ [sourceHead t, column t]) (deeperCarry t)

/-- The last source edge loses its known first free coefficient to the
actual crop, so only the next free head is compared there. -/
def requiredPrefix (t : Nat) : List Nat :=
  ((rightFrameAt t).targetLeft ++ word (t + 1) ++
    (if t = 7 then [column 8] else [sourceHead (t + 1), column (t + 1)])).take 10

/-- These eight literal equations retain the whole known bulk prefix,
the prescribed opening heads, and the SAME second cell in both uses of
its tail carry. Deeper suffix compatibility remains outside the relation. -/
theorem opening_second_prefix_trace : ∀ t : Fin 8,
    sourceHead t.val < 19 ∧ column t.val < 19 ∧ deeperCarry t.val < 2 ∧
    tailCarry t.val = 0 ∧
    column (t.val + 1) =
      (if t.val % 2 = 0 then column t.val % 10 + tailCarry t.val
       else (column t.val + 1) % 10 + (column t.val + deeperCarry t.val) % 10) ∧
    rawPrefix t.val = requiredPrefix t.val := by
  decide +kernel

/-- The relaxed continuation has positive cropped head15, rather than
the reference coefficient16. This is not a complete accepted cap edge. -/
theorem first_crop_head_fifteen :
    (rightFrameAt 7).targetLeft.length = 1 ∧
    rawPrefix 7 = (rightFrameAt 7).targetLeft ++ word 8 ++ [15] ∧
    (rawPrefix 7).getD 9 0 = 15 ∧ column 8 = 15 ∧
    (word 8).headD 0 = 16 ∧ 0 < column 8 ∧ column 8 ≠ (word 8).headD 0 := by
  decide +kernel

#print axioms opening_second_prefix_trace
#print axioms first_crop_head_fifteen

end NeutralNineCap.EightBulkOpeningSecondTrace
