import P196.N76LiteralBridge.AddressKey
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ z, FlatRows z → ∀ t, lowCarries z (t%228) = Low (literal t) (row (words z) t) ∧
  highCarries z (t%228) = High (literal t) (row (words z) t) := actual_carry_blocks
#print axioms actual_carry_blocks

example : ∀ z y, FlatRows z → FlatRows y → ∀ s, s%2=1 → ShortKey z y s →
  ∀ i, i < 44232 → z i = y i := key_determines_all
#print axioms key_determines_all

end N76LiteralBridge.FlatComplete
