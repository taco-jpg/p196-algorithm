import P196.N76LiteralBridge.OppositeOutlets
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ (f : LiteralFrame) (A B : List Nat), f.lowIn ≤ 1 → f.highIn ≤ 1 →
  bounded A → bounded B → A.length = B.length → divisible 16 (delta A B) → A = B ∨ Opposite f A B := clash_or_equal
#print axioms clash_or_equal

example : ∀ (f : LiteralFrame) (A B : List Nat), A.length = B.length → Opposite f A B →
  Low f A ≠ Low f B ∧ High f A ≠ High f B := opposite_breaks_both
#print axioms opposite_breaks_both

end N76LiteralBridge.FlatComplete
