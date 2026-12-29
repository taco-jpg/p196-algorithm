import P196.N76LiteralBridge.InteriorMotion

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (t : Nat) :
    (literal t).targetLeft.length + cropCount t = cropCount (t+1) ∧
    (literal t).highLeft0.length = 1-t%2 ∧ (literal t).highLeft1.length = 1-t%2 := literal_motion t

example (Q : Nat → List Nat) (h : First228 Q) (s i j k : Nat)
    (hj : j + cropCount s = i + cropCount (s+1)) (hk : k + (1-s%2) = j)
    (hl : 1 ≤ j) (hr : k+1 < (row Q s).length) :
    ∃ a b, a ≤ 1 ∧ b ≤ 1 ∧
      (2 ≤ j → ResetAt (row Q s) (j-2) a) ∧
      (k+2 < (row Q s).length → ResetAt (row Q s) (k+2) b) ∧
      (row Q (s+1)).getD i 0 =
        normTwo ((row Q s).getD (j-1) 0) ((row Q s).getD j 0) a +
        normTwo ((row Q s).getD (k+1) 0) ((row Q s).getD k 0) b := literal_interior Q h s i j k hj hk hl hr

#print axioms literal_motion
#print axioms literal_interior
end N76LiteralBridge.FlatComplete
