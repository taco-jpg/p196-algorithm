import P196.N228RootPrefix818.Phase11Part00
import P196.N228RootPrefix818.Phase11Part01
import P196.N228RootPrefix818.Phase11Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check11 : stepCheck (tableFrame 11) (prefixes11) prefixes12 = true := by
  have hs : (prefixes11) = source11_0 ++ source11_1 ++ source11_2 ++ source11_3 ++ source11_4 ++ source11_5 ++ source11_6 ++ source11_7 ++ source11_8 ++ source11_9 ++ source11_10 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked11_0) checked11_1) checked11_2) checked11_3) checked11_4) checked11_5) checked11_6) checked11_7) checked11_8) checked11_9) checked11_10)

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) (prefixes11) prefixes12 Q Z (by decide)
    (by decide) (by decide) check11 hp hE

#print axioms step11
end N228RootPrefix818
