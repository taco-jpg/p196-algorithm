import P196.N76LiteralBridge.CircularThirty
namespace N76LiteralBridge.FlatComplete
example : ∀ w : Nat → Nat, (∀ i, w (i+38) = w i) →
  (∀ i, w i = 0 ∨ w i = 2 ∨ w i = 3) → (∀ i, 3 ≤ four w i) →
    30 ≤ total w 0 38 := circular_thirty
#print axioms circular_thirty
end N76LiteralBridge.FlatComplete
