import P196.N228RootPrefix818.Phase02Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check2 : stepCheck (tableFrame 2) (prefixes2) prefixes3 = true := by
  have hs : (prefixes2) = source2_0 := by rfl
  rw [hs]
  exact checked2_0

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) (prefixes2) prefixes3 Q Z (by decide)
    (by decide) (by decide) check2 hp hE

#print axioms step2
end N228RootPrefix818
