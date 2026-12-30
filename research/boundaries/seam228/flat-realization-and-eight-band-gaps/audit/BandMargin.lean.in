import P196.N76LiteralBridge.BandMargin

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (t x : Nat) :
    marginL t x ≤ 1 ∧ marginR t x ≤ 9 := margin_bounds t x

example (t x z : Nat) (hl : 2 ≤ z + reachL t x)
    (hr : z ≤ 2 + reachR t x) :
    2 + marginL t (x+6+z) ≤ 1 + marginL (t+1) x + z ∧
      7*z + marginR t (x+6+z) ≤ 18 + marginR (t+1) x := margin_step t x z hl hr

example (t x y j p : Nat) (hxy : x+p = y+j)
    (hl : j ≤ p + reachL t x) (hr : p ≤ j + reachR t x) :
    j + marginL t y ≤ 1 + marginL (t+1) x + p ∧
    7*p + marginR t y ≤ 4 + marginR (t+1) x + 7*j := margin_parent t x y j p hxy hl hr

#print axioms margin_bounds
#print axioms margin_step
#print axioms margin_parent
end N76LiteralBridge.FlatComplete
