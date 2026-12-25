import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base04
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_128 : FourLookupCheck D fourIndex (baseOfNat 128) := by decide

private theorem row_129 : FourLookupCheck D fourIndex (baseOfNat 129) := by decide

private theorem row_130 : FourLookupCheck D fourIndex (baseOfNat 130) := by decide

private theorem row_131 : FourLookupCheck D fourIndex (baseOfNat 131) := by decide

private theorem row_132 : FourLookupCheck D fourIndex (baseOfNat 132) := by decide

private theorem row_133 : FourLookupCheck D fourIndex (baseOfNat 133) := by decide

private theorem row_134 : FourLookupCheck D fourIndex (baseOfNat 134) := by decide

private theorem row_135 : FourLookupCheck D fourIndex (baseOfNat 135) := by decide

private theorem row_136 : FourLookupCheck D fourIndex (baseOfNat 136) := by decide

private theorem row_137 : FourLookupCheck D fourIndex (baseOfNat 137) := by decide

private theorem row_138 : FourLookupCheck D fourIndex (baseOfNat 138) := by decide

private theorem row_139 : FourLookupCheck D fourIndex (baseOfNat 139) := by decide

private theorem row_140 : FourLookupCheck D fourIndex (baseOfNat 140) := by decide

private theorem row_141 : FourLookupCheck D fourIndex (baseOfNat 141) := by decide

private theorem row_142 : FourLookupCheck D fourIndex (baseOfNat 142) := by decide

private theorem row_143 : FourLookupCheck D fourIndex (baseOfNat 143) := by decide

private theorem row_144 : FourLookupCheck D fourIndex (baseOfNat 144) := by decide

private theorem row_145 : FourLookupCheck D fourIndex (baseOfNat 145) := by decide

private theorem row_146 : FourLookupCheck D fourIndex (baseOfNat 146) := by decide

private theorem row_147 : FourLookupCheck D fourIndex (baseOfNat 147) := by decide

private theorem row_148 : FourLookupCheck D fourIndex (baseOfNat 148) := by decide

private theorem row_149 : FourLookupCheck D fourIndex (baseOfNat 149) := by decide

private theorem row_150 : FourLookupCheck D fourIndex (baseOfNat 150) := by decide

private theorem row_151 : FourLookupCheck D fourIndex (baseOfNat 151) := by decide

private theorem row_152 : FourLookupCheck D fourIndex (baseOfNat 152) := by decide

private theorem row_153 : FourLookupCheck D fourIndex (baseOfNat 153) := by decide

private theorem row_154 : FourLookupCheck D fourIndex (baseOfNat 154) := by decide

private theorem row_155 : FourLookupCheck D fourIndex (baseOfNat 155) := by decide

private theorem row_156 : FourLookupCheck D fourIndex (baseOfNat 156) := by decide

private theorem row_157 : FourLookupCheck D fourIndex (baseOfNat 157) := by decide

private theorem row_158 : FourLookupCheck D fourIndex (baseOfNat 158) := by decide

theorem block_008 : Block16 (FourLookupCheck D fourIndex) 8 :=
  Fin.cases (row_128) (Fin.cases (row_129) (Fin.cases (row_130) (Fin.cases (row_131) (Fin.cases (row_132) (Fin.cases (row_133) (Fin.cases (row_134) (Fin.cases (row_135) (Fin.cases (row_136) (Fin.cases (row_137) (Fin.cases (row_138) (Fin.cases (row_139) (Fin.cases (row_140) (Fin.cases (row_141) (Fin.cases (row_142) (Fin.cases (row_143) (fun j => Fin.elim0 j))))))))))))))))

theorem block_009 : Block16 (FourLookupCheck D fourIndex) 9 :=
  Fin.cases (row_144) (Fin.cases (row_145) (Fin.cases (row_146) (Fin.cases (row_147) (Fin.cases (row_148) (Fin.cases (row_149) (Fin.cases (row_150) (Fin.cases (row_151) (Fin.cases (row_152) (Fin.cases (row_153) (Fin.cases (row_154) (Fin.cases (row_155) (Fin.cases (row_156) (Fin.cases (row_157) (Fin.cases (row_158) (Fin.cases (True.intro) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 2, Block16 (FourLookupCheck D fourIndex) (8+j.val) :=
  Fin.cases (block_008) (Fin.cases (block_009) (fun j => Fin.elim0 j))

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base04
