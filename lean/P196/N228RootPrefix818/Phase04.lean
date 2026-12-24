import P196.N228RootPrefix818.Phase04Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check4 : stepCheck (tableFrame 4) (prefixes4) prefixes5 = true := by
  have hs : (prefixes4) = source4_0 := by rfl
  rw [hs]
  exact checked4_0

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) (prefixes4) prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp hE

#print axioms step4
end N228RootPrefix818
