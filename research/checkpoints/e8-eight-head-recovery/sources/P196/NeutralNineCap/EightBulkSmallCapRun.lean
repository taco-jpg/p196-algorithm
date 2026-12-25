import P196.NeutralNineCap.EightBulkSmallCapStep

/-! Shared exact successor iteration. This is the unchanged run definition
from the finite certificate, extracted so separate coefficient blocks and
other checked finite consumers can share it without repeating a census.
-/
namespace NeutralNineCap.EightBulkSmallCaps

set_option Elab.async false

def run : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, R => some R
  | n+1, t, R => (step t R).bind (fun Z => run n (t+1) Z)

#print axioms run

end NeutralNineCap.EightBulkSmallCaps
