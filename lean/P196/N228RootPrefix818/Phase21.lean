import P196.N228RootPrefix818.Phase21Part00
import P196.N228RootPrefix818.Phase21Part01

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check21 : stepCheck (tableFrame 21) (prefixes21) prefixes22 = true := by
  have hs : (prefixes21) = source21_0 ++ source21_1 ++ source21_2 ++ source21_3 ++ source21_4 ++ source21_5 ++ source21_6 ++ source21_7 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked21_0) checked21_1) checked21_2) checked21_3) checked21_4) checked21_5) checked21_6) checked21_7)

theorem step21 (Q Z : List Nat) (hE : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  transfer (tableFrame 21) (prefixes21) prefixes22 Q Z (by decide)
    (by decide) (by decide) check21 hp hE

#print axioms step21
end N228RootPrefix818
