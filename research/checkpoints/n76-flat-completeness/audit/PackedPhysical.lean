import P196.N76LiteralBridge.PackedPhysical
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ Q, Width64 Q → ∀ t, qCells (encode Q) t = Q (t % 228) := read_word
#print axioms read_word

example : ∀ Q, Width64 Q → ∀ t, t < 228 →
  lowCarries (encode Q) t = Low (tableFrame (t%76)) (Q (t%228)) := read_low
#print axioms read_low

example : ∀ Q, Width64 Q → ∀ t, t < 228 →
  highCarries (encode Q) t = High (tableFrame (t%76)) (Q (t%228)) := read_high
#print axioms read_high

example : ∀ Q, Width64 Q → Reads (encode Q) Q := encode_reads
#print axioms encode_reads

example : ∀ Q, Width64 Q → First228 Q → FlatRows (encode Q) := encode_flat
#print axioms encode_flat

example : ∀ Q z, FlatRows z → Reads z Q → First228 Q ∧ Width64 Q := decoded_physical
#print axioms decoded_physical

example : ∀ Q, First228 Q ∧ Width64 Q ↔ ∃ z, FlatRows z ∧ Reads z Q := flat_iff_original
#print axioms flat_iff_original

end N76LiteralBridge.FlatComplete
