import P196.N228RootPrefix818.Phase03Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check3 : stepCheck (tableFrame 3) (prefixes3) prefixes4 = true := by
  have hs : (prefixes3) = source3_0 := by rfl
  rw [hs]
  exact checked3_0

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) (prefixes3) prefixes4 Q Z (by decide)
    (by decide) (by decide) check3 hp hE

#print axioms step3
end N228RootPrefix818
