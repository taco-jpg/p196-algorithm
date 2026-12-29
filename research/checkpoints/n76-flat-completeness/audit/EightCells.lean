import P196.N76LiteralBridge.EightCells

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (s t x y : Nat) (ht : s%2=t%2) (hx : x%8=y%8) :
    cell8 s x = cell8 t y := cell8_congr s t x y ht hx

example (t x a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hl : t%2=0 → x%8=0 → a=1) (hr : t%2=0 → x%8=7 → b=0) :
    normTwo (cell8 t (x+7)) (cell8 t x) a +
      normTwo (cell8 t (x+t%2)) (cell8 t (x+7+t%2)) b = cell8 (t+1) x := cell8_update t x a b ha hb hl hr

example (s x : Nat) :
    cell8 (s+228) (x+30) ≠ cell8 s x := cell8_no_six s x

#print axioms cell8_congr
#print axioms cell8_update
#print axioms cell8_no_six
end N76LiteralBridge.FlatComplete
