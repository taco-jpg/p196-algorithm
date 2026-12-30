import P196.N76LiteralBridge.AddressedRealization
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ {α : Type} (f : Nat → α) (s n j : Nat),
  (cells f s n)[j]? = if j < n then some (f (s+j)) else none := lookup_cell
#print axioms lookup_cell

example : ∀ {α : Type} (f : Nat → α) (n j : Nat), j < n → f j ∈ cells f 0 n := cell_mem
#print axioms cell_mem

example : ∀ {α : Type} (f : Nat → α) (n : Nat), backCells f n = (cells f 0 n).reverse := backward_cells
#print axioms backward_cells

example : ∀ z : Nat → Nat, (∀ t, t < 228 → Aligned z t) → FlatRows z := aligned_flat
#print axioms aligned_flat

end N76LiteralBridge.FlatComplete
