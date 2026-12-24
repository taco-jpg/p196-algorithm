import P196.N228RootPrefix818.Phase19Part00
import P196.N228RootPrefix818.Phase19Part01
import P196.N228RootPrefix818.Phase19Part02
import P196.N228RootPrefix818.Phase19Part03

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check19 : stepCheck (tableFrame 19) (prefixes19) prefixes20 = true := by
  have hs : (prefixes19) = source19_0 ++ source19_1 ++ source19_2 ++ source19_3 ++ source19_4 ++ source19_5 ++ source19_6 ++ source19_7 ++ source19_8 ++ source19_9 ++ source19_10 ++ source19_11 ++ source19_12 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked19_0) checked19_1) checked19_2) checked19_3) checked19_4) checked19_5) checked19_6) checked19_7) checked19_8) checked19_9) checked19_10) checked19_11) checked19_12)

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) (prefixes19) prefixes20 Q Z (by decide)
    (by decide) (by decide) check19 hp hE

#print axioms step19
end N228RootPrefix818
