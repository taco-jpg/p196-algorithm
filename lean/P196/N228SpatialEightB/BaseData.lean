import P196.N228SpatialEightB.Caps

/-! Executable complete-window checks for short free caps. The evaluator
uses the established acceptB reflection with every actual physical guard.
Cropping proposes a successor; acceptance is still checked separately. -/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false

def rightNext (t s : Nat) (R : List Nat) : List Nat :=
  ((frameWindow (rightFrameAt t s) (word t s++R)).drop
    ((rightFrameAt t s).targetLeft.length+8)).take R.length

def rightAdvanceB (t s : Nat) (R : List Nat) : Bool :=
  N76UniformCapGluing.acceptB (rightFrameAt t s) (word t s++R)
    (word (t+1) s++rightNext t s R)

def rightRunB : Nat → Nat → Nat → List Nat → Bool
  | 0,_,_,_ => true
  | n+1,t,s,R => rightAdvanceB t s R && rightRunB n (t+1) s (rightNext t s R)

end N228SpatialEightB
