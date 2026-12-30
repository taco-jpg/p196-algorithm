import P196.N76LiteralBridge.ShortHistory
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ Q Z, First228 Q → First228 Z → ∀ s t, s%76=t%76 → s%2=1 → Seven Q Z s t →
  Synchronous Q Z s t ∨ Opposite (literal (s+7)) (row Q (s+7)) (row Z (t+7)) := seven_or_opposite
#print axioms seven_or_opposite

example : ∀ Q Z, First228 Q → First228 Z → ∀ s t, s%76=t%76 → s%2=1 →
  (Synchronous Q Z s t ↔ Seven Q Z s t ∧ OneSide (literal (s+7)) (row Q (s+7)) (row Z (t+7))) := fifteen_traces
#print axioms fifteen_traces

example : ∀ Q Z, First228 Q → First228 Z → ∀ s t, s%76=t%76 →
  (Synchronous Q Z s t ↔ let d := 1-s%2; Seven Q Z (s+d) (t+d) ∧
                        OneSide (literal (s+d+7)) (row Q (s+d+7)) (row Z (t+d+7))) := arbitrary_start
#print axioms arbitrary_start

example : ∀ Q, First228 Q → Q 0 ≠ Q 76 → ∀ s, s%2=1 →
  ¬ Seven Q Q s (s+76) ∨ Opposite (literal (s+7)) (row Q (s+7)) (row Q (s+76+7)) := adjacent_lap_obstruction
#print axioms adjacent_lap_obstruction

end N76LiteralBridge.FlatComplete
