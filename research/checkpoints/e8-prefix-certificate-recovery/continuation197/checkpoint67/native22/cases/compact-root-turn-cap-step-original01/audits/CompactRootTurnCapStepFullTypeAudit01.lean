import CompactRootTurnCapStep
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootTurnCapStep
set_option autoImplicit false
set_option Elab.async false

example (n : Nat) (hs : ShorterSafe n) (f : Block → Bit) :
    Safe (turnProfile f) n :=
  turn_safe_of_shorter n hs f

#print axioms Rec0Rotation.CompactRootTurnCapStep.turn_safe_of_shorter
