import P196.N76LiteralBridge.EightStep

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (Q : Nat → List Nat) (h : First228 Q) (s i j r : Nat)
    (hj : j + cropCount s = i + cropCount (s+1))
    (hl : reachL s (j+r) ≤ j)
    (hp : ∀ p, j ≤ p + reachL s (j+r) → p ≤ j + reachR s (j+r) →
      p < (row Q s).length ∧ (row Q s).getD p 0 = cell8 s (p+r)) :
    i < (row Q (s+1)).length ∧
    (row Q (s+1)).getD i 0 = cell8 (s+1) (j+r) := eight_step Q h s i j r hj hl hp

#print axioms eight_step
end N76LiteralBridge.FlatComplete
