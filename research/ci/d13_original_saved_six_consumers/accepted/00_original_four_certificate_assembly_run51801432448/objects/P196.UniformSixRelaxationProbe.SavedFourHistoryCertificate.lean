import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base00
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base01
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base02
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base03
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base04
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History00
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History01
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History02
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History03
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History04
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History05
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History06
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History07
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History08
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History09
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History10
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History11
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History12
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History13
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History14
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History15
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History16
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History17
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.History18
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog00
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog01
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog02
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog03
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog04
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog05
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog06
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog07
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog08
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog09
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog10
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog11
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog12
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog13
import P196.UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks FiniteNormalizedFourHistoryEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem base_rows : ∀ i : Base, (FourLookupCheck D fourIndex) i := by
  apply all_of_blocks (blocks := 10) (FourLookupCheck D fourIndex) (by decide)
  exact Fin.cases (Base00.block_000) (Fin.cases (Base00.block_001) (Fin.cases (Base01.block_002) (Fin.cases (Base01.block_003) (Fin.cases (Base02.block_004) (Fin.cases (Base02.block_005) (Fin.cases (Base03.block_006) (Fin.cases (Base03.block_007) (Fin.cases (Base04.block_008) (Fin.cases (Base04.block_009) (fun j => Fin.elim0 j))))))))))

theorem history_rows : ∀ i : HistoryId, HistoryCheck i := by
  apply all_of_blocks (blocks := 145) HistoryCheck (by decide)
  exact Fin.cases (History00.block_000) (Fin.cases (History00.block_001) (Fin.cases (History00.block_002) (Fin.cases (History00.block_003) (Fin.cases (History00.block_004) (Fin.cases (History00.block_005) (Fin.cases (History00.block_006) (Fin.cases (History00.block_007) (Fin.cases (History01.block_008) (Fin.cases (History01.block_009) (Fin.cases (History01.block_010) (Fin.cases (History01.block_011) (Fin.cases (History01.block_012) (Fin.cases (History01.block_013) (Fin.cases (History01.block_014) (Fin.cases (History01.block_015) (Fin.cases (History02.block_016) (Fin.cases (History02.block_017) (Fin.cases (History02.block_018) (Fin.cases (History02.block_019) (Fin.cases (History02.block_020) (Fin.cases (History02.block_021) (Fin.cases (History02.block_022) (Fin.cases (History02.block_023) (Fin.cases (History03.block_024) (Fin.cases (History03.block_025) (Fin.cases (History03.block_026) (Fin.cases (History03.block_027) (Fin.cases (History03.block_028) (Fin.cases (History03.block_029) (Fin.cases (History03.block_030) (Fin.cases (History03.block_031) (Fin.cases (History04.block_032) (Fin.cases (History04.block_033) (Fin.cases (History04.block_034) (Fin.cases (History04.block_035) (Fin.cases (History04.block_036) (Fin.cases (History04.block_037) (Fin.cases (History04.block_038) (Fin.cases (History04.block_039) (Fin.cases (History05.block_040) (Fin.cases (History05.block_041) (Fin.cases (History05.block_042) (Fin.cases (History05.block_043) (Fin.cases (History05.block_044) (Fin.cases (History05.block_045) (Fin.cases (History05.block_046) (Fin.cases (History05.block_047) (Fin.cases (History06.block_048) (Fin.cases (History06.block_049) (Fin.cases (History06.block_050) (Fin.cases (History06.block_051) (Fin.cases (History06.block_052) (Fin.cases (History06.block_053) (Fin.cases (History06.block_054) (Fin.cases (History06.block_055) (Fin.cases (History07.block_056) (Fin.cases (History07.block_057) (Fin.cases (History07.block_058) (Fin.cases (History07.block_059) (Fin.cases (History07.block_060) (Fin.cases (History07.block_061) (Fin.cases (History07.block_062) (Fin.cases (History07.block_063) (Fin.cases (History08.block_064) (Fin.cases (History08.block_065) (Fin.cases (History08.block_066) (Fin.cases (History08.block_067) (Fin.cases (History08.block_068) (Fin.cases (History08.block_069) (Fin.cases (History08.block_070) (Fin.cases (History08.block_071) (Fin.cases (History09.block_072) (Fin.cases (History09.block_073) (Fin.cases (History09.block_074) (Fin.cases (History09.block_075) (Fin.cases (History09.block_076) (Fin.cases (History09.block_077) (Fin.cases (History09.block_078) (Fin.cases (History09.block_079) (Fin.cases (History10.block_080) (Fin.cases (History10.block_081) (Fin.cases (History10.block_082) (Fin.cases (History10.block_083) (Fin.cases (History10.block_084) (Fin.cases (History10.block_085) (Fin.cases (History10.block_086) (Fin.cases (History10.block_087) (Fin.cases (History11.block_088) (Fin.cases (History11.block_089) (Fin.cases (History11.block_090) (Fin.cases (History11.block_091) (Fin.cases (History11.block_092) (Fin.cases (History11.block_093) (Fin.cases (History11.block_094) (Fin.cases (History11.block_095) (Fin.cases (History12.block_096) (Fin.cases (History12.block_097) (Fin.cases (History12.block_098) (Fin.cases (History12.block_099) (Fin.cases (History12.block_100) (Fin.cases (History12.block_101) (Fin.cases (History12.block_102) (Fin.cases (History12.block_103) (Fin.cases (History13.block_104) (Fin.cases (History13.block_105) (Fin.cases (History13.block_106) (Fin.cases (History13.block_107) (Fin.cases (History13.block_108) (Fin.cases (History13.block_109) (Fin.cases (History13.block_110) (Fin.cases (History13.block_111) (Fin.cases (History14.block_112) (Fin.cases (History14.block_113) (Fin.cases (History14.block_114) (Fin.cases (History14.block_115) (Fin.cases (History14.block_116) (Fin.cases (History14.block_117) (Fin.cases (History14.block_118) (Fin.cases (History14.block_119) (Fin.cases (History15.block_120) (Fin.cases (History15.block_121) (Fin.cases (History15.block_122) (Fin.cases (History15.block_123) (Fin.cases (History15.block_124) (Fin.cases (History15.block_125) (Fin.cases (History15.block_126) (Fin.cases (History15.block_127) (Fin.cases (History16.block_128) (Fin.cases (History16.block_129) (Fin.cases (History16.block_130) (Fin.cases (History16.block_131) (Fin.cases (History16.block_132) (Fin.cases (History16.block_133) (Fin.cases (History16.block_134) (Fin.cases (History16.block_135) (Fin.cases (History17.block_136) (Fin.cases (History17.block_137) (Fin.cases (History17.block_138) (Fin.cases (History17.block_139) (Fin.cases (History17.block_140) (Fin.cases (History17.block_141) (Fin.cases (History17.block_142) (Fin.cases (History17.block_143) (Fin.cases (History18.block_144) (fun j => Fin.elim0 j)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem case_rows : ∀ i : CaseId, CaseCheck i := by
  apply all_of_blocks (blocks := 56) CaseCheck (by decide)
  exact Fin.cases (Catalog00.case_block_000) (Fin.cases (Catalog00.case_block_001) (Fin.cases (Catalog00.case_block_002) (Fin.cases (Catalog00.case_block_003) (Fin.cases (Catalog01.case_block_004) (Fin.cases (Catalog01.case_block_005) (Fin.cases (Catalog01.case_block_006) (Fin.cases (Catalog01.case_block_007) (Fin.cases (Catalog02.case_block_008) (Fin.cases (Catalog02.case_block_009) (Fin.cases (Catalog02.case_block_010) (Fin.cases (Catalog02.case_block_011) (Fin.cases (Catalog03.case_block_012) (Fin.cases (Catalog03.case_block_013) (Fin.cases (Catalog03.case_block_014) (Fin.cases (Catalog03.case_block_015) (Fin.cases (Catalog04.case_block_016) (Fin.cases (Catalog04.case_block_017) (Fin.cases (Catalog04.case_block_018) (Fin.cases (Catalog04.case_block_019) (Fin.cases (Catalog05.case_block_020) (Fin.cases (Catalog05.case_block_021) (Fin.cases (Catalog05.case_block_022) (Fin.cases (Catalog05.case_block_023) (Fin.cases (Catalog06.case_block_024) (Fin.cases (Catalog06.case_block_025) (Fin.cases (Catalog06.case_block_026) (Fin.cases (Catalog06.case_block_027) (Fin.cases (Catalog07.case_block_028) (Fin.cases (Catalog07.case_block_029) (Fin.cases (Catalog07.case_block_030) (Fin.cases (Catalog07.case_block_031) (Fin.cases (Catalog08.case_block_032) (Fin.cases (Catalog08.case_block_033) (Fin.cases (Catalog08.case_block_034) (Fin.cases (Catalog08.case_block_035) (Fin.cases (Catalog09.case_block_036) (Fin.cases (Catalog09.case_block_037) (Fin.cases (Catalog09.case_block_038) (Fin.cases (Catalog09.case_block_039) (Fin.cases (Catalog10.case_block_040) (Fin.cases (Catalog10.case_block_041) (Fin.cases (Catalog10.case_block_042) (Fin.cases (Catalog10.case_block_043) (Fin.cases (Catalog11.case_block_044) (Fin.cases (Catalog11.case_block_045) (Fin.cases (Catalog11.case_block_046) (Fin.cases (Catalog11.case_block_047) (Fin.cases (Catalog12.case_block_048) (Fin.cases (Catalog12.case_block_049) (Fin.cases (Catalog12.case_block_050) (Fin.cases (Catalog12.case_block_051) (Fin.cases (Catalog13.case_block_052) (Fin.cases (Catalog13.case_block_053) (Fin.cases (Catalog13.case_block_054) (Fin.cases (Catalog13.case_block_055) (fun j => Fin.elim0 j))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem seed_rows : ∀ i : SeedId, SeedDataCheck i := by
  apply all_of_blocks (blocks := 182) SeedDataCheck (by decide)
  exact Fin.cases (Catalog00.seed_block_000) (Fin.cases (Catalog00.seed_block_001) (Fin.cases (Catalog00.seed_block_002) (Fin.cases (Catalog00.seed_block_003) (Fin.cases (Catalog00.seed_block_004) (Fin.cases (Catalog00.seed_block_005) (Fin.cases (Catalog00.seed_block_006) (Fin.cases (Catalog00.seed_block_007) (Fin.cases (Catalog00.seed_block_008) (Fin.cases (Catalog00.seed_block_009) (Fin.cases (Catalog00.seed_block_010) (Fin.cases (Catalog00.seed_block_011) (Fin.cases (Catalog00.seed_block_012) (Fin.cases (Catalog01.seed_block_013) (Fin.cases (Catalog01.seed_block_014) (Fin.cases (Catalog01.seed_block_015) (Fin.cases (Catalog01.seed_block_016) (Fin.cases (Catalog01.seed_block_017) (Fin.cases (Catalog01.seed_block_018) (Fin.cases (Catalog01.seed_block_019) (Fin.cases (Catalog01.seed_block_020) (Fin.cases (Catalog01.seed_block_021) (Fin.cases (Catalog01.seed_block_022) (Fin.cases (Catalog01.seed_block_023) (Fin.cases (Catalog01.seed_block_024) (Fin.cases (Catalog01.seed_block_025) (Fin.cases (Catalog02.seed_block_026) (Fin.cases (Catalog02.seed_block_027) (Fin.cases (Catalog02.seed_block_028) (Fin.cases (Catalog02.seed_block_029) (Fin.cases (Catalog02.seed_block_030) (Fin.cases (Catalog02.seed_block_031) (Fin.cases (Catalog02.seed_block_032) (Fin.cases (Catalog02.seed_block_033) (Fin.cases (Catalog02.seed_block_034) (Fin.cases (Catalog02.seed_block_035) (Fin.cases (Catalog02.seed_block_036) (Fin.cases (Catalog02.seed_block_037) (Fin.cases (Catalog02.seed_block_038) (Fin.cases (Catalog03.seed_block_039) (Fin.cases (Catalog03.seed_block_040) (Fin.cases (Catalog03.seed_block_041) (Fin.cases (Catalog03.seed_block_042) (Fin.cases (Catalog03.seed_block_043) (Fin.cases (Catalog03.seed_block_044) (Fin.cases (Catalog03.seed_block_045) (Fin.cases (Catalog03.seed_block_046) (Fin.cases (Catalog03.seed_block_047) (Fin.cases (Catalog03.seed_block_048) (Fin.cases (Catalog03.seed_block_049) (Fin.cases (Catalog03.seed_block_050) (Fin.cases (Catalog03.seed_block_051) (Fin.cases (Catalog04.seed_block_052) (Fin.cases (Catalog04.seed_block_053) (Fin.cases (Catalog04.seed_block_054) (Fin.cases (Catalog04.seed_block_055) (Fin.cases (Catalog04.seed_block_056) (Fin.cases (Catalog04.seed_block_057) (Fin.cases (Catalog04.seed_block_058) (Fin.cases (Catalog04.seed_block_059) (Fin.cases (Catalog04.seed_block_060) (Fin.cases (Catalog04.seed_block_061) (Fin.cases (Catalog04.seed_block_062) (Fin.cases (Catalog04.seed_block_063) (Fin.cases (Catalog04.seed_block_064) (Fin.cases (Catalog05.seed_block_065) (Fin.cases (Catalog05.seed_block_066) (Fin.cases (Catalog05.seed_block_067) (Fin.cases (Catalog05.seed_block_068) (Fin.cases (Catalog05.seed_block_069) (Fin.cases (Catalog05.seed_block_070) (Fin.cases (Catalog05.seed_block_071) (Fin.cases (Catalog05.seed_block_072) (Fin.cases (Catalog05.seed_block_073) (Fin.cases (Catalog05.seed_block_074) (Fin.cases (Catalog05.seed_block_075) (Fin.cases (Catalog05.seed_block_076) (Fin.cases (Catalog05.seed_block_077) (Fin.cases (Catalog06.seed_block_078) (Fin.cases (Catalog06.seed_block_079) (Fin.cases (Catalog06.seed_block_080) (Fin.cases (Catalog06.seed_block_081) (Fin.cases (Catalog06.seed_block_082) (Fin.cases (Catalog06.seed_block_083) (Fin.cases (Catalog06.seed_block_084) (Fin.cases (Catalog06.seed_block_085) (Fin.cases (Catalog06.seed_block_086) (Fin.cases (Catalog06.seed_block_087) (Fin.cases (Catalog06.seed_block_088) (Fin.cases (Catalog06.seed_block_089) (Fin.cases (Catalog06.seed_block_090) (Fin.cases (Catalog07.seed_block_091) (Fin.cases (Catalog07.seed_block_092) (Fin.cases (Catalog07.seed_block_093) (Fin.cases (Catalog07.seed_block_094) (Fin.cases (Catalog07.seed_block_095) (Fin.cases (Catalog07.seed_block_096) (Fin.cases (Catalog07.seed_block_097) (Fin.cases (Catalog07.seed_block_098) (Fin.cases (Catalog07.seed_block_099) (Fin.cases (Catalog07.seed_block_100) (Fin.cases (Catalog07.seed_block_101) (Fin.cases (Catalog07.seed_block_102) (Fin.cases (Catalog07.seed_block_103) (Fin.cases (Catalog08.seed_block_104) (Fin.cases (Catalog08.seed_block_105) (Fin.cases (Catalog08.seed_block_106) (Fin.cases (Catalog08.seed_block_107) (Fin.cases (Catalog08.seed_block_108) (Fin.cases (Catalog08.seed_block_109) (Fin.cases (Catalog08.seed_block_110) (Fin.cases (Catalog08.seed_block_111) (Fin.cases (Catalog08.seed_block_112) (Fin.cases (Catalog08.seed_block_113) (Fin.cases (Catalog08.seed_block_114) (Fin.cases (Catalog08.seed_block_115) (Fin.cases (Catalog08.seed_block_116) (Fin.cases (Catalog09.seed_block_117) (Fin.cases (Catalog09.seed_block_118) (Fin.cases (Catalog09.seed_block_119) (Fin.cases (Catalog09.seed_block_120) (Fin.cases (Catalog09.seed_block_121) (Fin.cases (Catalog09.seed_block_122) (Fin.cases (Catalog09.seed_block_123) (Fin.cases (Catalog09.seed_block_124) (Fin.cases (Catalog09.seed_block_125) (Fin.cases (Catalog09.seed_block_126) (Fin.cases (Catalog09.seed_block_127) (Fin.cases (Catalog09.seed_block_128) (Fin.cases (Catalog09.seed_block_129) (Fin.cases (Catalog10.seed_block_130) (Fin.cases (Catalog10.seed_block_131) (Fin.cases (Catalog10.seed_block_132) (Fin.cases (Catalog10.seed_block_133) (Fin.cases (Catalog10.seed_block_134) (Fin.cases (Catalog10.seed_block_135) (Fin.cases (Catalog10.seed_block_136) (Fin.cases (Catalog10.seed_block_137) (Fin.cases (Catalog10.seed_block_138) (Fin.cases (Catalog10.seed_block_139) (Fin.cases (Catalog10.seed_block_140) (Fin.cases (Catalog10.seed_block_141) (Fin.cases (Catalog10.seed_block_142) (Fin.cases (Catalog11.seed_block_143) (Fin.cases (Catalog11.seed_block_144) (Fin.cases (Catalog11.seed_block_145) (Fin.cases (Catalog11.seed_block_146) (Fin.cases (Catalog11.seed_block_147) (Fin.cases (Catalog11.seed_block_148) (Fin.cases (Catalog11.seed_block_149) (Fin.cases (Catalog11.seed_block_150) (Fin.cases (Catalog11.seed_block_151) (Fin.cases (Catalog11.seed_block_152) (Fin.cases (Catalog11.seed_block_153) (Fin.cases (Catalog11.seed_block_154) (Fin.cases (Catalog11.seed_block_155) (Fin.cases (Catalog12.seed_block_156) (Fin.cases (Catalog12.seed_block_157) (Fin.cases (Catalog12.seed_block_158) (Fin.cases (Catalog12.seed_block_159) (Fin.cases (Catalog12.seed_block_160) (Fin.cases (Catalog12.seed_block_161) (Fin.cases (Catalog12.seed_block_162) (Fin.cases (Catalog12.seed_block_163) (Fin.cases (Catalog12.seed_block_164) (Fin.cases (Catalog12.seed_block_165) (Fin.cases (Catalog12.seed_block_166) (Fin.cases (Catalog12.seed_block_167) (Fin.cases (Catalog12.seed_block_168) (Fin.cases (Catalog13.seed_block_169) (Fin.cases (Catalog13.seed_block_170) (Fin.cases (Catalog13.seed_block_171) (Fin.cases (Catalog13.seed_block_172) (Fin.cases (Catalog13.seed_block_173) (Fin.cases (Catalog13.seed_block_174) (Fin.cases (Catalog13.seed_block_175) (Fin.cases (Catalog13.seed_block_176) (Fin.cases (Catalog13.seed_block_177) (Fin.cases (Catalog13.seed_block_178) (Fin.cases (Catalog13.seed_block_179) (Fin.cases (Catalog13.seed_block_180) (Fin.cases (Catalog13.seed_block_181) (fun j => Fin.elim0 j))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem four_coverage : ∀ a : Base, FourCoverageRow D a := by
  intro a
  exact four_coverage_of_lookup D fourIndex a (base_rows a)

theorem case_index_inverse : CaseIndexInverse D caseIndex := by
  intro i
  exact (case_rows i).2.1

theorem catalog_negative : ∀ i : CaseId, CatalogNegativeRow D i := by
  intro i
  exact (case_rows i).2.2

theorem catalog_coverage : ∀ u : HistoryId, CatalogCoverageRow D u := by
  intro u
  exact catalog_coverage_of_lookup D caseIndex u (history_rows u).2.1

theorem arrow_coverage : ∀ u : HistoryId, FourArrowCoverageRow D u := by
  intro u
  exact arrow_coverage_of_lookup D caseIndex case_index_inverse u (history_rows u).2.2

theorem certificate : FourCertificate D :=
  ⟨four_coverage,catalog_negative,catalog_coverage,arrow_coverage⟩

theorem all_four_data_exact : ∀ u : HistoryId, FourDataCheck u := by
  intro u
  exact (history_rows u).1

theorem all_case_data_exact : ∀ i : CaseId, CaseDataCheck i := by
  intro i
  exact (case_rows i).1

#print axioms four_coverage
#print axioms case_index_inverse
#print axioms catalog_negative
#print axioms catalog_coverage
#print axioms arrow_coverage
#print axioms certificate
#print axioms all_four_data_exact
#print axioms all_case_data_exact
#print axioms seed_rows
end UniformSixRelaxationProbe.SavedFourHistoryCertificate
