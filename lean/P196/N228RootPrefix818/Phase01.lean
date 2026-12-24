import P196.N228RootPrefix818.Phase01Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check1 : stepCheck (tableFrame 1) (prefixes1) prefixes2 = true := by
  have hs : (prefixes1) = source1_0 := by rfl
  rw [hs]
  exact checked1_0

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) (prefixes1) prefixes2 Q Z (by decide)
    (by decide) (by decide) check1 hp hE

#print axioms step1
end N228RootPrefix818
