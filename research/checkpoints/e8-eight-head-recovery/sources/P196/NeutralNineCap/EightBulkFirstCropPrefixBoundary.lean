import P196.NeutralNineCap.EightBulkRotation
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! A literal boundary witness for a necessary finite-prefix relaxation.
The observed lists are prefixes, not complete caps. Four free coefficients
are observed before the first crop, then three afterward. The same
observed target coefficients are used by the next source equation.
The deeper bits are not supplied by a common evolving physical suffix.
-/
namespace NeutralNineCap.EightBulkFirstCropPrefixBoundary

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def observedRows : List (List Nat) :=
  [[0,2,8,2],[10,2,10,10],[0,6,1,1],[10,6,7,2],
   [0,13,14,4],[10,4,9,9],[0,10,9,9],[10,1,0,9],
   [3,0,18],[3,3,9],[7,6,18],[7,13,15],[16,7,11],
   [7,14,9],[16,8,9],[7,15,17],[11,15,0]]

def deeperBits : List Nat :=
  [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]

def observed (t : Nat) : List Nat := observedRows.getD t []
def deeper (t : Nat) : Nat := deeperBits.getD t 0

/-- All sixteen true crop-prefix equations permit the lower boundary3.
This is a literal witness only for the displayed necessary relaxation;
it supplies no complete Accept edge, cyclic return, or physical cap. -/
theorem prefix_equations_admit_head_three :
    (observed 8).headD 0=3 ∧
    ∀ t : Fin 16,
      (observed t.val).length=(if t.val<8 then 4 else 3) ∧
      (∀ x ∈ observed t.val, x<19) ∧ deeper t.val<2 ∧
      prefixFrame (rightFrameAt t.val)
        (word t.val++observed t.val) (deeper t.val) =
        ((rightFrameAt t.val).targetLeft++word (t.val+1)++
          observed (t.val+1)).take (8+(observed t.val).length) := by
  decide +kernel

#print axioms prefix_equations_admit_head_three

end NeutralNineCap.EightBulkFirstCropPrefixBoundary
