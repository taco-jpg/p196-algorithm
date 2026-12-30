import P196.N76LiteralBridge.SevenModulus
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ Q, First228 Q → ∀ s, Accept (literal s) (row Q s) (row Q (s+1)) := actual_row
#print axioms actual_row

example : ∀ Q, First228 Q → ∀ s, (row Q (s+1)).length = (row Q s).length := row_width
#print axioms row_width

example : ∀ Q Z, First228 Q → First228 Z → ∀ s t, s%76=t%76 → s%2=1 → Seven Q Z s t →
  (row Q (s+7)).length = (row Z (t+7)).length ∧ divisible 16 (delta (row Q (s+7)) (row Z (t+7))) := seven_modulus
#print axioms seven_modulus

end N76LiteralBridge.FlatComplete
