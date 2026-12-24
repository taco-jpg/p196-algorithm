import P196.N228RootPrefix818.Phase16Part00
import P196.N228RootPrefix818.Phase16Part01
import P196.N228RootPrefix818.Phase16Part02
import P196.N228RootPrefix818.Phase16Part03
import P196.N228RootPrefix818.Phase16Part04
import P196.N228RootPrefix818.Phase16Part05

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check16 : stepCheck (tableFrame 16) (prefixes16) prefixes17 = true := by
  have hs : (prefixes16) = source16_0 ++ source16_1 ++ source16_2 ++ source16_3 ++ source16_4 ++ source16_5 ++ source16_6 ++ source16_7 ++ source16_8 ++ source16_9 ++ source16_10 ++ source16_11 ++ source16_12 ++ source16_13 ++ source16_14 ++ source16_15 ++ source16_16 ++ source16_17 ++ source16_18 ++ source16_19 ++ source16_20 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked16_0) checked16_1) checked16_2) checked16_3) checked16_4) checked16_5) checked16_6) checked16_7) checked16_8) checked16_9) checked16_10) checked16_11) checked16_12) checked16_13) checked16_14) checked16_15) checked16_16) checked16_17) checked16_18) checked16_19) checked16_20)

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) (prefixes16) prefixes17 Q Z (by decide)
    (by decide) (by decide) check16 hp hE

#print axioms step16
end N228RootPrefix818
