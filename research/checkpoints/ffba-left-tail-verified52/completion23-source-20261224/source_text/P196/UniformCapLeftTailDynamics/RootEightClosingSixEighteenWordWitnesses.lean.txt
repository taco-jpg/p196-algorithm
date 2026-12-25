import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse

/-! Nineteen finite witnesses for the closing-prefix algebra alone.
Every possible seventh coefficient occurs in these exact word identities.
No Accept edge, ReturningLeftCap, First228 stream, or physical-cap witness
is asserted. The actual phase226 pad selector is retained in the algebra.

For an odd coefficient 2*x-1 use S=[1,x,9+x]; for a positive even
coefficient 2*x use S=[1,9,9+x,9+x]. The zero case is S=[0,10,9].
The finite certificate checks only these explicitly written words.
-/
namespace UniformCapLeftTailDynamics.ClosingSixEighteenWordWitnesses
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sourcePrefix (m : Fin 19) : List Nat :=
  if m.val=0 then [10,9,0,9]
  else if m.val%2=1 then [1,0,(m.val+1)/2,9]
  else [1,0,9,m.val/2,9]

def closingPrefix (m : Fin 19) : List Nat :=
  if m.val=0 then [0,10,9]
  else if m.val%2=1 then [1,(m.val+1)/2,9+(m.val+1)/2]
  else [1,9,9+m.val/2,9+m.val/2]

def pad (m : Fin 19) : Nat := if m.val=0 then 6 else 5

def rootPrefix (m : Fin 19) : List Nat :=
  aligned (closingPrefix m) 0 1

def shiftedPrefix (P : List Nat) (p : Nat) : List Nat :=
  List.zipWith (·+·) (digits P 0++[9])
    (p::(digits P.reverse 0).reverse)

/-- These nineteen finite words retain the exact predecessor inlet zero,
physical pad selector, closing carry one, reverse carry zero, and the
aligned root prefix. The conclusion concerns this algebra only. -/
theorem all_nineteen_closing_prefix_values : ∀ m : Fin 19,
    bounded (sourcePrefix m) ∧ bounded (closingPrefix m) ∧
    bounded (rootPrefix m) ∧ sourcePrefix m≠[] ∧ closingPrefix m≠[] ∧
    exitCarry (sourcePrefix m) 0=0 ∧
    exitCarry [9,3,6,7,5,14,14].reverse 1=0 ∧
    pad m=(if exitCarry
      (sourcePrefix m++[9,3,6,7,5,14,14]).reverse 1=0 then 5 else 6) ∧
    shiftedPrefix (sourcePrefix m) (pad m)=(6::closingPrefix m)++[18] ∧
    exitCarry (closingPrefix m) 0=1 ∧
    exitCarry (closingPrefix m).reverse 1=0 ∧
    (rootPrefix m).getLastD 0=m.val := by
  unfold bounded
  decide +kernel

#print axioms all_nineteen_closing_prefix_values
end UniformCapLeftTailDynamics.ClosingSixEighteenWordWitnesses
