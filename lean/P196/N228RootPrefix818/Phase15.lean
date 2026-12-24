import P196.N228RootPrefix818.Phase15Part00
import P196.N228RootPrefix818.Phase15Part01
import P196.N228RootPrefix818.Phase15Part02
import P196.N228RootPrefix818.Phase15Part03
import P196.N228RootPrefix818.Phase15Part04
import P196.N228RootPrefix818.Phase15Part05
import P196.N228RootPrefix818.Phase15Part06
import P196.N228RootPrefix818.Phase15Part07
import P196.N228RootPrefix818.Phase15Part08
import P196.N228RootPrefix818.Phase15Part09
import P196.N228RootPrefix818.Phase15Part10
import P196.N228RootPrefix818.Phase15Part11
import P196.N228RootPrefix818.Phase15Part12
import P196.N228RootPrefix818.Phase15Part13
import P196.N228RootPrefix818.Phase15Part14
import P196.N228RootPrefix818.Phase15Part15
import P196.N228RootPrefix818.Phase15Part16
import P196.N228RootPrefix818.Phase15Part17
import P196.N228RootPrefix818.Phase15Part18
import P196.N228RootPrefix818.Phase15Part19
import P196.N228RootPrefix818.Phase15Part20
import P196.N228RootPrefix818.Phase15Part21
import P196.N228RootPrefix818.Phase15Part22
import P196.N228RootPrefix818.Phase15Part23
import P196.N228RootPrefix818.Phase15Part24
import P196.N228RootPrefix818.Phase15Part25
import P196.N228RootPrefix818.Phase15Part26
import P196.N228RootPrefix818.Phase15Part27
import P196.N228RootPrefix818.Phase15Part28
import P196.N228RootPrefix818.Phase15Part29
import P196.N228RootPrefix818.Phase15Part30
import P196.N228RootPrefix818.Phase15Part31
import P196.N228RootPrefix818.Phase15Part32

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem check15_append (A B : List (List Nat))
    (ha : stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne A) prefixes16 = true)
    (hb : stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne B) prefixes16 = true) :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne (A ++ B)) prefixes16 = true := by
  simpa only [N228RootPrefix1817.extendOne, List.flatMap_append, stepCheck,
    List.all_append, Bool.and_eq_true] using And.intro ha hb

private def group15_0 : List (List Nat) := [[9,6,12],[9,6,13],[9,6,14],[9,7,5],[9,7,6],[9,7,7]]

private theorem checked15Group0 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_0) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_0 = (((((source15_0 ++ source15_1) ++ source15_2) ++ source15_3) ++ source15_4) ++ source15_5) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_0 checked15_1) checked15_2) checked15_3) checked15_4) checked15_5)

private def group15_1 : List (List Nat) := [[9,7,8],[9,7,9],[9,7,10],[9,7,11],[9,7,12],[9,7,13]]

private theorem checked15Group1 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_1) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_1 = (((((source15_6 ++ source15_7) ++ source15_8) ++ source15_9) ++ source15_10) ++ source15_11) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_6 checked15_7) checked15_8) checked15_9) checked15_10) checked15_11)

private def group15_2 : List (List Nat) := [[9,7,14],[9,7,15],[10,2,9],[10,3,0],[10,9,15],[10,10,8]]

private theorem checked15Group2 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_2) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_2 = (((((source15_12 ++ source15_13) ++ source15_14) ++ source15_15) ++ source15_16) ++ source15_17) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_12 checked15_13) checked15_14) checked15_15) checked15_16) checked15_17)

private def group15_3 : List (List Nat) := [[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14]]

private theorem checked15Group3 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_3) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_3 = (((((source15_18 ++ source15_19) ++ source15_20) ++ source15_21) ++ source15_22) ++ source15_23) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_18 checked15_19) checked15_20) checked15_21) checked15_22) checked15_23)

private def group15_4 : List (List Nat) := [[10,10,15],[10,10,16],[10,10,17],[10,11,8],[10,11,9],[10,11,10]]

private theorem checked15Group4 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_4) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_4 = (((((source15_24 ++ source15_25) ++ source15_26) ++ source15_27) ++ source15_28) ++ source15_29) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_24 checked15_25) checked15_26) checked15_27) checked15_28) checked15_29)

private def group15_5 : List (List Nat) := [[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,11,16]]

private theorem checked15Group5 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_5) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_5 = (((((source15_30 ++ source15_31) ++ source15_32) ++ source15_33) ++ source15_34) ++ source15_35) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_30 checked15_31) checked15_32) checked15_33) checked15_34) checked15_35)

private def group15_6 : List (List Nat) := [[10,11,17],[10,11,18],[11,5,2],[11,5,3],[11,5,4],[11,5,5]]

private theorem checked15Group6 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_6) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_6 = (((((source15_36 ++ source15_37) ++ source15_38) ++ source15_39) ++ source15_40) ++ source15_41) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_36 checked15_37) checked15_38) checked15_39) checked15_40) checked15_41)

private def group15_7 : List (List Nat) := [[11,5,6],[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11]]

private theorem checked15Group7 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_7) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_7 = (((((source15_42 ++ source15_43) ++ source15_44) ++ source15_45) ++ source15_46) ++ source15_47) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_42 checked15_43) checked15_44) checked15_45) checked15_46) checked15_47)

private def group15_8 : List (List Nat) := [[11,6,6],[11,6,7],[11,6,8],[11,6,9],[11,6,10],[11,6,11]]

private theorem checked15Group8 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_8) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_8 = (((((source15_48 ++ source15_49) ++ source15_50) ++ source15_51) ++ source15_52) ++ source15_53) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_48 checked15_49) checked15_50) checked15_51) checked15_52) checked15_53)

private def group15_9 : List (List Nat) := [[11,6,12],[11,7,3],[11,7,4],[11,7,5],[11,7,6],[11,7,7]]

private theorem checked15Group9 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_9) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_9 = (((((source15_54 ++ source15_55) ++ source15_56) ++ source15_57) ++ source15_58) ++ source15_59) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_54 checked15_55) checked15_56) checked15_57) checked15_58) checked15_59)

private def group15_10 : List (List Nat) := [[11,7,8],[11,7,9],[11,7,10],[11,7,11],[11,7,12],[11,7,13]]

private theorem checked15Group10 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_10) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_10 = (((((source15_60 ++ source15_61) ++ source15_62) ++ source15_63) ++ source15_64) ++ source15_65) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_60 checked15_61) checked15_62) checked15_63) checked15_64) checked15_65)

private def group15_11 : List (List Nat) := [[11,9,7],[11,9,8],[11,9,9],[11,9,10],[11,9,11],[11,9,12]]

private theorem checked15Group11 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_11) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_11 = (((((source15_66 ++ source15_67) ++ source15_68) ++ source15_69) ++ source15_70) ++ source15_71) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_66 checked15_67) checked15_68) checked15_69) checked15_70) checked15_71)

private def group15_12 : List (List Nat) := [[11,10,14],[11,10,15],[11,10,16],[11,11,7],[11,11,8],[11,11,9]]

private theorem checked15Group12 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_12) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_12 = (((((source15_72 ++ source15_73) ++ source15_74) ++ source15_75) ++ source15_76) ++ source15_77) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_72 checked15_73) checked15_74) checked15_75) checked15_76) checked15_77)

private def group15_13 : List (List Nat) := [[11,11,10],[11,11,11],[11,11,12],[11,11,13],[11,11,14],[11,11,15]]

private theorem checked15Group13 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_13) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_13 = (((((source15_78 ++ source15_79) ++ source15_80) ++ source15_81) ++ source15_82) ++ source15_83) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_78 checked15_79) checked15_80) checked15_81) checked15_82) checked15_83)

private def group15_14 : List (List Nat) := [[11,11,16],[11,11,17],[12,6,1],[12,6,2],[13,6,9],[13,7,0]]

private theorem checked15Group14 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_14) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_14 = (((((source15_84 ++ source15_85) ++ source15_86) ++ source15_87) ++ source15_88) ++ source15_89) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_84 checked15_85) checked15_86) checked15_87) checked15_88) checked15_89)

private def group15_15 : List (List Nat) := [[13,7,1],[13,7,2],[13,7,3],[13,7,4],[13,7,5],[13,7,6]]

private theorem checked15Group15 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_15) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_15 = (((((source15_90 ++ source15_91) ++ source15_92) ++ source15_93) ++ source15_94) ++ source15_95) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_90 checked15_91) checked15_92) checked15_93) checked15_94) checked15_95)

private def group15_16 : List (List Nat) := [[13,7,7],[13,7,8],[13,7,9],[13,7,10],[13,7,11],[13,8,1]]

private theorem checked15Group16 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_16) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_16 = (((((source15_96 ++ source15_97) ++ source15_98) ++ source15_99) ++ source15_100) ++ source15_101) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_96 checked15_97) checked15_98) checked15_99) checked15_100) checked15_101)

private def group15_17 : List (List Nat) := [[13,8,2],[13,8,3],[13,8,4],[13,8,5],[13,8,6],[13,8,7]]

private theorem checked15Group17 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_17) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_17 = (((((source15_102 ++ source15_103) ++ source15_104) ++ source15_105) ++ source15_106) ++ source15_107) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_102 checked15_103) checked15_104) checked15_105) checked15_106) checked15_107)

private def group15_18 : List (List Nat) := [[13,8,8],[13,8,9],[13,8,10],[13,8,11],[13,8,12],[13,9,2]]

private theorem checked15Group18 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_18) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_18 = (((((source15_108 ++ source15_109) ++ source15_110) ++ source15_111) ++ source15_112) ++ source15_113) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_108 checked15_109) checked15_110) checked15_111) checked15_112) checked15_113)

private def group15_19 : List (List Nat) := [[13,9,3],[13,9,4],[13,9,5],[13,9,6],[13,9,7],[13,9,8]]

private theorem checked15Group19 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_19) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_19 = (((((source15_114 ++ source15_115) ++ source15_116) ++ source15_117) ++ source15_118) ++ source15_119) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_114 checked15_115) checked15_116) checked15_117) checked15_118) checked15_119)

private def group15_20 : List (List Nat) := [[13,9,9],[13,9,10],[13,9,11],[13,9,12],[13,9,13],[13,10,3]]

private theorem checked15Group20 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_20) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_20 = (((((source15_120 ++ source15_121) ++ source15_122) ++ source15_123) ++ source15_124) ++ source15_125) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_120 checked15_121) checked15_122) checked15_123) checked15_124) checked15_125)

private def group15_21 : List (List Nat) := [[13,10,4],[13,10,5],[13,10,6],[13,10,7],[13,10,8],[13,10,9]]

private theorem checked15Group21 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_21) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_21 = (((((source15_126 ++ source15_127) ++ source15_128) ++ source15_129) ++ source15_130) ++ source15_131) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_126 checked15_127) checked15_128) checked15_129) checked15_130) checked15_131)

private def group15_22 : List (List Nat) := [[13,10,10],[13,10,11],[13,10,12],[13,10,13],[13,10,14],[13,11,5]]

private theorem checked15Group22 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_22) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_22 = (((((source15_132 ++ source15_133) ++ source15_134) ++ source15_135) ++ source15_136) ++ source15_137) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_132 checked15_133) checked15_134) checked15_135) checked15_136) checked15_137)

private def group15_23 : List (List Nat) := [[13,11,6],[13,11,7],[13,11,8],[13,11,9],[13,11,10],[13,11,11]]

private theorem checked15Group23 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_23) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_23 = (((((source15_138 ++ source15_139) ++ source15_140) ++ source15_141) ++ source15_142) ++ source15_143) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_138 checked15_139) checked15_140) checked15_141) checked15_142) checked15_143)

private def group15_24 : List (List Nat) := [[13,11,12],[13,11,13],[13,11,14],[13,11,15],[13,12,5],[13,12,6]]

private theorem checked15Group24 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_24) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_24 = (((((source15_144 ++ source15_145) ++ source15_146) ++ source15_147) ++ source15_148) ++ source15_149) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_144 checked15_145) checked15_146) checked15_147) checked15_148) checked15_149)

private def group15_25 : List (List Nat) := [[13,12,7],[13,12,8],[13,12,9],[13,12,10],[13,12,11],[13,12,12]]

private theorem checked15Group25 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_25) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_25 = (((((source15_150 ++ source15_151) ++ source15_152) ++ source15_153) ++ source15_154) ++ source15_155) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_150 checked15_151) checked15_152) checked15_153) checked15_154) checked15_155)

private def group15_26 : List (List Nat) := [[13,12,13],[13,12,14],[13,12,15],[13,12,16],[13,14,9],[13,14,10]]

private theorem checked15Group26 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_26) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_26 = (((((source15_156 ++ source15_157) ++ source15_158) ++ source15_159) ++ source15_160) ++ source15_161) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_156 checked15_157) checked15_158) checked15_159) checked15_160) checked15_161)

private def group15_27 : List (List Nat) := [[13,14,11],[13,14,12],[13,14,13],[13,14,14],[13,14,15],[13,14,16]]

private theorem checked15Group27 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_27) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_27 = (((((source15_162 ++ source15_163) ++ source15_164) ++ source15_165) ++ source15_166) ++ source15_167) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_162 checked15_163) checked15_164) checked15_165) checked15_166) checked15_167)

private def group15_28 : List (List Nat) := [[13,14,17],[13,15,9],[13,15,10],[13,15,11],[13,15,12],[13,15,13]]

private theorem checked15Group28 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_28) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_28 = (((((source15_168 ++ source15_169) ++ source15_170) ++ source15_171) ++ source15_172) ++ source15_173) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_168 checked15_169) checked15_170) checked15_171) checked15_172) checked15_173)

private def group15_29 : List (List Nat) := [[13,15,14],[13,15,15],[13,15,16],[13,15,18],[13,16,9],[14,16,9]]

private theorem checked15Group29 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_29) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_29 = (((((source15_174 ++ source15_175) ++ source15_176) ++ source15_177) ++ source15_178) ++ source15_179) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_174 checked15_175) checked15_176) checked15_177) checked15_178) checked15_179)

private def group15_30 : List (List Nat) := [[14,16,10],[14,16,11],[14,16,12],[14,16,18],[14,17,0],[14,17,1]]

private theorem checked15Group30 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_30) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_30 = (((((source15_180 ++ source15_181) ++ source15_182) ++ source15_183) ++ source15_184) ++ source15_185) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_180 checked15_181) checked15_182) checked15_183) checked15_184) checked15_185)

private def group15_31 : List (List Nat) := [[14,17,2],[14,17,3],[14,17,4],[14,17,5],[14,17,6],[14,17,7]]

private theorem checked15Group31 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_31) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_31 = (((((source15_186 ++ source15_187) ++ source15_188) ++ source15_189) ++ source15_190) ++ source15_191) := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro checked15_186 checked15_187) checked15_188) checked15_189) checked15_190) checked15_191)

private def group15_32 : List (List Nat) := [[14,17,9]]

private theorem checked15Group32 :
    stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne group15_32) prefixes16 = true := by
  have hs : N228RootPrefix1817.extendOne group15_32 = source15_192 := by rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked15_192

theorem check15 : stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne prefixes15) prefixes16 = true := by
  have hs : prefixes15 = ((((((((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) ++ group15_28) ++ group15_29) ++ group15_30) ++ group15_31) ++ group15_32) := by rfl
  rw [hs]
  exact (check15_append (((((((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) ++ group15_28) ++ group15_29) ++ group15_30) ++ group15_31) group15_32 (check15_append ((((((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) ++ group15_28) ++ group15_29) ++ group15_30) group15_31 (check15_append (((((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) ++ group15_28) ++ group15_29) group15_30 (check15_append ((((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) ++ group15_28) group15_29 (check15_append (((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) ++ group15_27) group15_28 (check15_append ((((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) ++ group15_26) group15_27 (check15_append (((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) ++ group15_25) group15_26 (check15_append ((((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) ++ group15_24) group15_25 (check15_append (((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) ++ group15_23) group15_24 (check15_append ((((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) ++ group15_22) group15_23 (check15_append (((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) ++ group15_21) group15_22 (check15_append ((((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) ++ group15_20) group15_21 (check15_append (((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) ++ group15_19) group15_20 (check15_append ((((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) ++ group15_18) group15_19 (check15_append (((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) ++ group15_17) group15_18 (check15_append ((((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) ++ group15_16) group15_17 (check15_append (((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) ++ group15_15) group15_16 (check15_append ((((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) ++ group15_14) group15_15 (check15_append (((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) ++ group15_13) group15_14 (check15_append ((((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) ++ group15_12) group15_13 (check15_append (((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) ++ group15_11) group15_12 (check15_append ((((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) ++ group15_10) group15_11 (check15_append (((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) ++ group15_9) group15_10 (check15_append ((((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) ++ group15_8) group15_9 (check15_append (((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) ++ group15_7) group15_8 (check15_append ((((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) ++ group15_6) group15_7 (check15_append (((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) ++ group15_5) group15_6 (check15_append ((((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) ++ group15_4) group15_5 (check15_append (((group15_0 ++ group15_1) ++ group15_2) ++ group15_3) group15_4 (check15_append ((group15_0 ++ group15_1) ++ group15_2) group15_3 (check15_append (group15_0 ++ group15_1) group15_2 (check15_append group15_0 group15_1 checked15Group0 checked15Group1) checked15Group2) checked15Group3) checked15Group4) checked15Group5) checked15Group6) checked15Group7) checked15Group8) checked15Group9) checked15Group10) checked15Group11) checked15Group12) checked15Group13) checked15Group14) checked15Group15) checked15Group16) checked15Group17) checked15Group18) checked15Group19) checked15Group20) checked15Group21) checked15Group22) checked15Group23) checked15Group24) checked15Group25) checked15Group26) checked15Group27) checked15Group28) checked15Group29) checked15Group30) checked15Group31) checked15Group32)

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) (hw : 4≤Q.length) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) (N228RootPrefix1817.extendOne prefixes15) prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 (N228RootPrefix1817.refresh prefixes15 Q 4 hp (by decide) hw hE.1) hE

#print axioms step15
end N228RootPrefix818
