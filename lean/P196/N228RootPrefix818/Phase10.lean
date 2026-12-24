import P196.N228RootPrefix818.Phase10Part00
import P196.N228RootPrefix818.Phase10Part01
import P196.N228RootPrefix818.Phase10Part02
import P196.N228RootPrefix818.Phase10Part03
import P196.N228RootPrefix818.Phase10Part04

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check10 : stepCheck (tableFrame 10) (prefixes10) prefixes11 = true := by
  have hs : (prefixes10) = source10_0 ++ source10_1 ++ source10_2 ++ source10_3 ++ source10_4 ++ source10_5 ++ source10_6 ++ source10_7 ++ source10_8 ++ source10_9 ++ source10_10 ++ source10_11 ++ source10_12 ++ source10_13 ++ source10_14 ++ source10_15 ++ source10_16 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked10_0) checked10_1) checked10_2) checked10_3) checked10_4) checked10_5) checked10_6) checked10_7) checked10_8) checked10_9) checked10_10) checked10_11) checked10_12) checked10_13) checked10_14) checked10_15) checked10_16)

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) (prefixes10) prefixes11 Q Z (by decide)
    (by decide) (by decide) check10 hp hE

#print axioms step10
end N228RootPrefix818
