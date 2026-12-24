import P196.N228RootPrefix818.Phase20Part00
import P196.N228RootPrefix818.Phase20Part01
import P196.N228RootPrefix818.Phase20Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check20 : stepCheck (tableFrame 20) (prefixes20) prefixes21 = true := by
  have hs : (prefixes20) = source20_0 ++ source20_1 ++ source20_2 ++ source20_3 ++ source20_4 ++ source20_5 ++ source20_6 ++ source20_7 ++ source20_8 ++ source20_9 ++ source20_10 ++ source20_11 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked20_0) checked20_1) checked20_2) checked20_3) checked20_4) checked20_5) checked20_6) checked20_7) checked20_8) checked20_9) checked20_10) checked20_11)

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) (prefixes20) prefixes21 Q Z (by decide)
    (by decide) (by decide) check20 hp hE

#print axioms step20
end N228RootPrefix818
