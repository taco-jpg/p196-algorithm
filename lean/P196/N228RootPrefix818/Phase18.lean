import P196.N228RootPrefix818.Phase18Part00
import P196.N228RootPrefix818.Phase18Part01
import P196.N228RootPrefix818.Phase18Part02
import P196.N228RootPrefix818.Phase18Part03
import P196.N228RootPrefix818.Phase18Part04
import P196.N228RootPrefix818.Phase18Part05

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check18 : stepCheck (tableFrame 18) (prefixes18) prefixes19 = true := by
  have hs : (prefixes18) = source18_0 ++ source18_1 ++ source18_2 ++ source18_3 ++ source18_4 ++ source18_5 ++ source18_6 ++ source18_7 ++ source18_8 ++ source18_9 ++ source18_10 ++ source18_11 ++ source18_12 ++ source18_13 ++ source18_14 ++ source18_15 ++ source18_16 ++ source18_17 ++ source18_18 ++ source18_19 ++ source18_20 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked18_0) checked18_1) checked18_2) checked18_3) checked18_4) checked18_5) checked18_6) checked18_7) checked18_8) checked18_9) checked18_10) checked18_11) checked18_12) checked18_13) checked18_14) checked18_15) checked18_16) checked18_17) checked18_18) checked18_19) checked18_20)

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) (prefixes18) prefixes19 Q Z (by decide)
    (by decide) (by decide) check18 hp hE

#print axioms step18
end N228RootPrefix818
