import P196.N228RootPrefix818.Phase12Part00
import P196.N228RootPrefix818.Phase12Part01
import P196.N228RootPrefix818.Phase12Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check12 : stepCheck (tableFrame 12) (prefixes12) prefixes13 = true := by
  have hs : (prefixes12) = source12_0 ++ source12_1 ++ source12_2 ++ source12_3 ++ source12_4 ++ source12_5 ++ source12_6 ++ source12_7 ++ source12_8 ++ source12_9 ++ source12_10 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked12_0) checked12_1) checked12_2) checked12_3) checked12_4) checked12_5) checked12_6) checked12_7) checked12_8) checked12_9) checked12_10)

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) (prefixes12) prefixes13 Q Z (by decide)
    (by decide) (by decide) check12 hp hE

#print axioms step12
end N228RootPrefix818
