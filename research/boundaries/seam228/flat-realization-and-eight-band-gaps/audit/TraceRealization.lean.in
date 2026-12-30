import P196.N76LiteralBridge.TraceRealization
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ t, t < 76 → PaddingShape (tableFrame t) ∧
  (tableFrame t).lowIn ≤ 1 ∧ (tableFrame t).highIn ≤ 1 := frame_parameters
#print axioms frame_parameters

example : ∀ f : LiteralFrame, ∀ Q Z : List Nat, PaddingShape f → f.lowIn ≤ 1 →
  f.highIn ≤ 1 → Accept f Q Z → Realized f Q Z (Low f Q) (High f Q) := accept_realized
#print axioms accept_realized

example : ∀ Q : Nat → List Nat, First228 Q ↔ IntegerRows228 Q := original_integer_rows_iff
#print axioms original_integer_rows_iff

end N76LiteralBridge.FlatComplete
