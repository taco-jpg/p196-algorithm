import P196.N228RootPrefix818.Phase22Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check22 : stepCheck (tableFrame 22) (prefixes22) prefixes23 = true := by
  have hs : (prefixes22) = source22_0 ++ source22_1 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (checked22_0) checked22_1)

theorem step22 (Q Z : List Nat) (hE : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  transfer (tableFrame 22) (prefixes22) prefixes23 Q Z (by decide)
    (by decide) (by decide) check22 hp hE

#print axioms step22
end N228RootPrefix818
