import P196.N228RootPrefix818.Phase14Part00
import P196.N228RootPrefix818.Phase14Part01
import P196.N228RootPrefix818.Phase14Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check14 : stepCheck (tableFrame 14) (prefixes14) prefixes15 = true := by
  have hs : (prefixes14) = source14_0 ++ source14_1 ++ source14_2 ++ source14_3 ++ source14_4 ++ source14_5 ++ source14_6 ++ source14_7 ++ source14_8 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked14_0) checked14_1) checked14_2) checked14_3) checked14_4) checked14_5) checked14_6) checked14_7) checked14_8)

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) (prefixes14) prefixes15 Q Z (by decide)
    (by decide) (by decide) check14 hp hE

#print axioms step14
end N228RootPrefix818
