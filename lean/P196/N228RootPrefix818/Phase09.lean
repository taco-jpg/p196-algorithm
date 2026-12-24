import P196.N228RootPrefix818.Phase09Part00
import P196.N228RootPrefix818.Phase09Part01
import P196.N228RootPrefix818.Phase09Part02
import P196.N228RootPrefix818.Phase09Part03

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check9 : stepCheck (tableFrame 9) (prefixes9) prefixes10 = true := by
  have hs : (prefixes9) = source9_0 ++ source9_1 ++ source9_2 ++ source9_3 ++ source9_4 ++ source9_5 ++ source9_6 ++ source9_7 ++ source9_8 ++ source9_9 ++ source9_10 ++ source9_11 ++ source9_12 ++ source9_13 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked9_0) checked9_1) checked9_2) checked9_3) checked9_4) checked9_5) checked9_6) checked9_7) checked9_8) checked9_9) checked9_10) checked9_11) checked9_12) checked9_13)

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) (prefixes9) prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp hE

#print axioms step9
end N228RootPrefix818
