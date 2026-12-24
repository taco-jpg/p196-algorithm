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

theorem check15 : stepCheck (tableFrame 15) (N228RootPrefix1817.extendOne prefixes15) prefixes16 = true := by
  have hs : (N228RootPrefix1817.extendOne prefixes15) = source15_0 ++ source15_1 ++ source15_2 ++ source15_3 ++ source15_4 ++ source15_5 ++ source15_6 ++ source15_7 ++ source15_8 ++ source15_9 ++ source15_10 ++ source15_11 ++ source15_12 ++ source15_13 ++ source15_14 ++ source15_15 ++ source15_16 ++ source15_17 ++ source15_18 ++ source15_19 ++ source15_20 ++ source15_21 ++ source15_22 ++ source15_23 ++ source15_24 ++ source15_25 ++ source15_26 ++ source15_27 ++ source15_28 ++ source15_29 ++ source15_30 ++ source15_31 ++ source15_32 ++ source15_33 ++ source15_34 ++ source15_35 ++ source15_36 ++ source15_37 ++ source15_38 ++ source15_39 ++ source15_40 ++ source15_41 ++ source15_42 ++ source15_43 ++ source15_44 ++ source15_45 ++ source15_46 ++ source15_47 ++ source15_48 ++ source15_49 ++ source15_50 ++ source15_51 ++ source15_52 ++ source15_53 ++ source15_54 ++ source15_55 ++ source15_56 ++ source15_57 ++ source15_58 ++ source15_59 ++ source15_60 ++ source15_61 ++ source15_62 ++ source15_63 ++ source15_64 ++ source15_65 ++ source15_66 ++ source15_67 ++ source15_68 ++ source15_69 ++ source15_70 ++ source15_71 ++ source15_72 ++ source15_73 ++ source15_74 ++ source15_75 ++ source15_76 ++ source15_77 ++ source15_78 ++ source15_79 ++ source15_80 ++ source15_81 ++ source15_82 ++ source15_83 ++ source15_84 ++ source15_85 ++ source15_86 ++ source15_87 ++ source15_88 ++ source15_89 ++ source15_90 ++ source15_91 ++ source15_92 ++ source15_93 ++ source15_94 ++ source15_95 ++ source15_96 ++ source15_97 ++ source15_98 ++ source15_99 ++ source15_100 ++ source15_101 ++ source15_102 ++ source15_103 ++ source15_104 ++ source15_105 ++ source15_106 ++ source15_107 ++ source15_108 ++ source15_109 ++ source15_110 ++ source15_111 ++ source15_112 ++ source15_113 ++ source15_114 ++ source15_115 ++ source15_116 ++ source15_117 ++ source15_118 ++ source15_119 ++ source15_120 ++ source15_121 ++ source15_122 ++ source15_123 ++ source15_124 ++ source15_125 ++ source15_126 ++ source15_127 ++ source15_128 ++ source15_129 ++ source15_130 ++ source15_131 ++ source15_132 ++ source15_133 ++ source15_134 ++ source15_135 ++ source15_136 ++ source15_137 ++ source15_138 ++ source15_139 ++ source15_140 ++ source15_141 ++ source15_142 ++ source15_143 ++ source15_144 ++ source15_145 ++ source15_146 ++ source15_147 ++ source15_148 ++ source15_149 ++ source15_150 ++ source15_151 ++ source15_152 ++ source15_153 ++ source15_154 ++ source15_155 ++ source15_156 ++ source15_157 ++ source15_158 ++ source15_159 ++ source15_160 ++ source15_161 ++ source15_162 ++ source15_163 ++ source15_164 ++ source15_165 ++ source15_166 ++ source15_167 ++ source15_168 ++ source15_169 ++ source15_170 ++ source15_171 ++ source15_172 ++ source15_173 ++ source15_174 ++ source15_175 ++ source15_176 ++ source15_177 ++ source15_178 ++ source15_179 ++ source15_180 ++ source15_181 ++ source15_182 ++ source15_183 ++ source15_184 ++ source15_185 ++ source15_186 ++ source15_187 ++ source15_188 ++ source15_189 ++ source15_190 ++ source15_191 ++ source15_192 := by rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked15_0) checked15_1) checked15_2) checked15_3) checked15_4) checked15_5) checked15_6) checked15_7) checked15_8) checked15_9) checked15_10) checked15_11) checked15_12) checked15_13) checked15_14) checked15_15) checked15_16) checked15_17) checked15_18) checked15_19) checked15_20) checked15_21) checked15_22) checked15_23) checked15_24) checked15_25) checked15_26) checked15_27) checked15_28) checked15_29) checked15_30) checked15_31) checked15_32) checked15_33) checked15_34) checked15_35) checked15_36) checked15_37) checked15_38) checked15_39) checked15_40) checked15_41) checked15_42) checked15_43) checked15_44) checked15_45) checked15_46) checked15_47) checked15_48) checked15_49) checked15_50) checked15_51) checked15_52) checked15_53) checked15_54) checked15_55) checked15_56) checked15_57) checked15_58) checked15_59) checked15_60) checked15_61) checked15_62) checked15_63) checked15_64) checked15_65) checked15_66) checked15_67) checked15_68) checked15_69) checked15_70) checked15_71) checked15_72) checked15_73) checked15_74) checked15_75) checked15_76) checked15_77) checked15_78) checked15_79) checked15_80) checked15_81) checked15_82) checked15_83) checked15_84) checked15_85) checked15_86) checked15_87) checked15_88) checked15_89) checked15_90) checked15_91) checked15_92) checked15_93) checked15_94) checked15_95) checked15_96) checked15_97) checked15_98) checked15_99) checked15_100) checked15_101) checked15_102) checked15_103) checked15_104) checked15_105) checked15_106) checked15_107) checked15_108) checked15_109) checked15_110) checked15_111) checked15_112) checked15_113) checked15_114) checked15_115) checked15_116) checked15_117) checked15_118) checked15_119) checked15_120) checked15_121) checked15_122) checked15_123) checked15_124) checked15_125) checked15_126) checked15_127) checked15_128) checked15_129) checked15_130) checked15_131) checked15_132) checked15_133) checked15_134) checked15_135) checked15_136) checked15_137) checked15_138) checked15_139) checked15_140) checked15_141) checked15_142) checked15_143) checked15_144) checked15_145) checked15_146) checked15_147) checked15_148) checked15_149) checked15_150) checked15_151) checked15_152) checked15_153) checked15_154) checked15_155) checked15_156) checked15_157) checked15_158) checked15_159) checked15_160) checked15_161) checked15_162) checked15_163) checked15_164) checked15_165) checked15_166) checked15_167) checked15_168) checked15_169) checked15_170) checked15_171) checked15_172) checked15_173) checked15_174) checked15_175) checked15_176) checked15_177) checked15_178) checked15_179) checked15_180) checked15_181) checked15_182) checked15_183) checked15_184) checked15_185) checked15_186) checked15_187) checked15_188) checked15_189) checked15_190) checked15_191) checked15_192)

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) (hw : 4≤Q.length) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) (N228RootPrefix1817.extendOne prefixes15) prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 (N228RootPrefix1817.refresh prefixes15 Q 4 hp (by decide) hw hE.1) hE

#print axioms step15
end N228RootPrefix818
