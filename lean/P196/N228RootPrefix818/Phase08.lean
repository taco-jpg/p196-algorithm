import P196.N228RootPrefix818.Phase08Part00
import P196.N228RootPrefix818.Phase08Part01
import P196.N228RootPrefix818.Phase08Part02
import P196.N228RootPrefix818.Phase08Part03
import P196.N228RootPrefix818.Phase08Part04
import P196.N228RootPrefix818.Phase08Part05

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check8 : stepCheck (tableFrame 8) (prefixes8) prefixes9 = true := by
  have hs : (prefixes8) = source8_0 ++ source8_1 ++ source8_2 ++ source8_3 ++ source8_4 ++ source8_5 ++ source8_6 ++ source8_7 ++ source8_8 ++ source8_9 ++ source8_10 ++ source8_11 ++ source8_12 ++ source8_13 ++ source8_14 ++ source8_15 ++ source8_16 ++ source8_17 ++ source8_18 ++ source8_19 ++ source8_20 ++ source8_21 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked8_0) checked8_1) checked8_2) checked8_3) checked8_4) checked8_5) checked8_6) checked8_7) checked8_8) checked8_9) checked8_10) checked8_11) checked8_12) checked8_13) checked8_14) checked8_15) checked8_16) checked8_17) checked8_18) checked8_19) checked8_20) checked8_21)

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) (prefixes8) prefixes9 Q Z (by decide)
    (by decide) (by decide) check8 hp hE

#print axioms step8
end N228RootPrefix818
