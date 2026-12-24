import P196.N228RootPrefix818.Phase17Part00
import P196.N228RootPrefix818.Phase17Part01
import P196.N228RootPrefix818.Phase17Part02

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check17 : stepCheck (tableFrame 17) (prefixes17) prefixes18 = true := by
  have hs : (prefixes17) = source17_0 ++ source17_1 ++ source17_2 ++ source17_3 ++ source17_4 ++ source17_5 ++ source17_6 ++ source17_7 ++ source17_8 ++ source17_9 ++ source17_10 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked17_0) checked17_1) checked17_2) checked17_3) checked17_4) checked17_5) checked17_6) checked17_7) checked17_8) checked17_9) checked17_10)

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) (prefixes17) prefixes18 Q Z (by decide)
    (by decide) (by decide) check17 hp hE

#print axioms step17
end N228RootPrefix818
