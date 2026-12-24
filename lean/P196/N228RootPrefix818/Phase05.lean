import P196.N228RootPrefix818.Phase05Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check5 : stepCheck (tableFrame 5) (prefixes5) prefixes6 = true := by
  have hs : (prefixes5) = source5_0 := by rfl
  rw [hs]
  exact checked5_0

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) (prefixes5) prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp hE

#print axioms step5
end N228RootPrefix818
