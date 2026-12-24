import P196.N228RootPrefix818.Phase07Part00
import P196.N228RootPrefix818.Phase07Part01
import P196.N228RootPrefix818.Phase07Part02
import P196.N228RootPrefix818.Phase07Part03
import P196.N228RootPrefix818.Phase07Part04
import P196.N228RootPrefix818.Phase07Part05
import P196.N228RootPrefix818.Phase07Part06
import P196.N228RootPrefix818.Phase07Part07

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check7 : stepCheck (tableFrame 7) (N228RootPrefix1817.extendOne prefixes7) prefixes8 = true := by
  have hs : (N228RootPrefix1817.extendOne prefixes7) = source7_0 ++ source7_1 ++ source7_2 ++ source7_3 ++ source7_4 ++ source7_5 ++ source7_6 ++ source7_7 ++ source7_8 ++ source7_9 ++ source7_10 ++ source7_11 ++ source7_12 ++ source7_13 ++ source7_14 ++ source7_15 ++ source7_16 ++ source7_17 ++ source7_18 ++ source7_19 ++ source7_20 ++ source7_21 ++ source7_22 ++ source7_23 ++ source7_24 ++ source7_25 ++ source7_26 ++ source7_27 ++ source7_28 ++ source7_29 ++ source7_30 ++ source7_31 ++ source7_32 ++ source7_33 ++ source7_34 ++ source7_35 ++ source7_36 ++ source7_37 ++ source7_38 ++ source7_39 ++ source7_40 ++ source7_41 ++ source7_42 ++ source7_43 ++ source7_44 ++ source7_45 ++ source7_46 ++ source7_47 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked7_0) checked7_1) checked7_2) checked7_3) checked7_4) checked7_5) checked7_6) checked7_7) checked7_8) checked7_9) checked7_10) checked7_11) checked7_12) checked7_13) checked7_14) checked7_15) checked7_16) checked7_17) checked7_18) checked7_19) checked7_20) checked7_21) checked7_22) checked7_23) checked7_24) checked7_25) checked7_26) checked7_27) checked7_28) checked7_29) checked7_30) checked7_31) checked7_32) checked7_33) checked7_34) checked7_35) checked7_36) checked7_37) checked7_38) checked7_39) checked7_40) checked7_41) checked7_42) checked7_43) checked7_44) checked7_45) checked7_46) checked7_47)

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) (hw : 4≤Q.length) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) (N228RootPrefix1817.extendOne prefixes7) prefixes8 Q Z (by decide)
    (by decide) (by decide) check7 (N228RootPrefix1817.refresh prefixes7 Q 4 hp (by decide) hw hE.1) hE

#print axioms step7
end N228RootPrefix818
