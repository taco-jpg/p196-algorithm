import P196.N228RootPrefix818.Phase13Part00
import P196.N228RootPrefix818.Phase13Part01
import P196.N228RootPrefix818.Phase13Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check13 : stepCheck (tableFrame 13) (prefixes13) prefixes14 = true := by
  have hs : (prefixes13) = source13_0 ++ source13_1 ++ source13_2 ++ source13_3 ++ source13_4 ++ source13_5 ++ source13_6 ++ source13_7 ++ source13_8 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked13_0) checked13_1) checked13_2) checked13_3) checked13_4) checked13_5) checked13_6) checked13_7) checked13_8)

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) (prefixes13) prefixes14 Q Z (by decide)
    (by decide) (by decide) check13 hp hE

#print axioms step13
end N228RootPrefix818
