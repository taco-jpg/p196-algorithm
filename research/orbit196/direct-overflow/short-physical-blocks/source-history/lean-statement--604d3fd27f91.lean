import P196.Direct196Overflow.BSavedSevenPathEighthObstructions

/-!
RESEARCH_STATEMENT_ONLY_UNPROVED.
The data and the exact physical obstruction proposition are saved here.
No theorem establishing the proposition is declared. This file is excluded
from the verified build and from native target selection.
-/
namespace Direct196Overflow.BHighCarryShortBlockResearch
open _root_.Direct196Overflow.BSavedSevenPathEighthObstructions

def highBackwardWords (variant : Fin 2) : List (List Nat) :=
  [[4,18,5,12,5,12,7],
   [2,9,2,16,2,6,3],
   [1,4,11,7,11,2,11],
   [10,3+9*variant.val,17,9,1,1,9]]

def highCarryObstructionClaim : Prop :=
  ∀ (variant : Fin 2) (qD qA qB qC : Nat → Nat) (nD nA nB nC : Nat),
    SevenRow nD qD [4,18,5,12,5,12,7] →
    SevenRow nA qA [2,9,2,16,2,6,3] →
    SevenRow nB qB [1,4,11,7,11,2,11] →
    SevenRow nC qC [10,3+9*variant.val,17,9,1,1,9] →
    PhysicalStep nA nD qA qD →
    PhysicalStep nB nA qB qA →
    PhysicalStep nC nB qC qB → False

end Direct196Overflow.BHighCarryShortBlockResearch
