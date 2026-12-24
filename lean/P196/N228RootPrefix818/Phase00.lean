import P196.N228RootPrefix818.Phase00Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check0 : stepCheck (tableFrame 0) (prefixes0) prefixes1 = true := by
  have hs : (prefixes0) = source0_0 := by rfl
  rw [hs]
  exact checked0_0

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) (prefixes0) prefixes1 Q Z (by decide)
    (by decide) (by decide) check0 hp hE

#print axioms step0
end N228RootPrefix818
