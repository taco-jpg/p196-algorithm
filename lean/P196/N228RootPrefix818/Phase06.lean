import P196.N228RootPrefix818.Phase06Part00

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check6 : stepCheck (tableFrame 6) (prefixes6) prefixes7 = true := by
  have hs : (prefixes6) = source6_0 ++ source6_1 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (checked6_0) checked6_1)

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) (prefixes6) prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp hE

#print axioms step6
end N228RootPrefix818
