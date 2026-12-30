import P196.N76LiteralBridge.RootDetermination
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ z y, FlatRows z → FlatRows y → qCells z 0 = qCells y 0 →
  ∀ t, t < 228 → qCells z t = qCells y t := same_seams
#print axioms same_seams

example : ∀ z y, FlatRows z → FlatRows y → qCells z 0 = qCells y 0 →
  ∀ t, t < 228 → ∀ j, j ≤ 64 →
  lowValue z t j = lowValue y t j ∧ highValue z t j = highValue y t j := same_ports
#print axioms same_ports

example : ∀ z y, FlatRows z → FlatRows y → qCells z 0 = qCells y 0 →
  ∀ i, i < 44232 → z i = y i := root_determines_all
#print axioms root_determines_all

example : ∀ Q, Width64 Q → First228 Q → FlatRows (encode Q) ∧ Reads (encode Q) Q ∧
  ∀ z, FlatRows z → qCells z 0 = Q 0 → ∀ i, i < 44232 → z i = encode Q i := encoded_unique
#print axioms encoded_unique

end N76LiteralBridge.FlatComplete
