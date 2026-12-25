import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate000
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate001
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate002
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate003
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate004
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate005
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate006
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate007
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate008
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate010
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate011
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate012
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate013
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate014
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate015
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate016
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate017
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate018
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate019
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate020
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate021
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate022
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate023

/-! Exact source split of original e38160f7. No data values or closed proof bodies were regenerated. Native acceptance remains pending. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem row_bounded (r : Boundary) :
    StationaryGraphCertificate.Bounded (rowVertex r) := by
  have hw := r.w.isLt
  have hz := r.z.isLt
  have hx := r.x.isLt
  have hb := r.b.isLt
  change r.w.val≤18 ∧ r.z.val≤18 ∧ r.x.val≤18 ∧ r.b.val≤1
  omega

theorem data_shape : DataShape := by
  decide +kernel

private theorem coreBlocks (b : Fin 10) : CoreBlock b.val := by
  refine Fin.cases core_block_000 ?_ b
  intro b
  refine Fin.cases core_block_001 ?_ b
  intro b
  refine Fin.cases core_block_002 ?_ b
  intro b
  refine Fin.cases core_block_003 ?_ b
  intro b
  refine Fin.cases core_block_004 ?_ b
  intro b
  refine Fin.cases core_block_005 ?_ b
  intro b
  refine Fin.cases core_block_006 ?_ b
  intro b
  refine Fin.cases core_block_007 ?_ b
  intro b
  refine Fin.cases core_block_008 ?_ b
  intro b
  refine Fin.cases core_block_009 ?_ b
  intro b
  exact Fin.elim0 b

/-- The original 159 numeric labels and bounded row encodings agree with
the previously accepted RankData alphabet, in the same order. -/
theorem core_rows_exact : ∀ i : BaseId,
    originalIdData.getD i.val 0=StationaryTripleRankData.coreId i ∧
    StationaryGraphCertificate.encode (row i).phase (rowVertex (row i))=
      originalIdData.getD i.val 0 := by
  intro i
  have hi := i.isLt
  have hb : i.val/16<10 := by omega
  have h := coreBlocks ⟨i.val/16,hb⟩ ⟨i.val%16,Nat.mod_lt _ (by decide)⟩
  change CoreAt (16*(i.val/16)+i.val%16) at h
  have heq : 16*(i.val/16)+i.val%16=i.val := by omega
  rw [heq] at h
  simpa only [CoreAt,dif_pos i.isLt,CoreBinding] using h

theorem observations_encoded (i : BaseId) :
    StationaryGraphCertificate.phaseOf (StationaryTripleRankData.coreId i)=
      (observe i).phase ∧
    StationaryGraphCertificate.vertexOf (StationaryTripleRankData.coreId i)=
      rowVertex (row i) := by
  have hc : StationaryGraphCertificate.encode (row i).phase (rowVertex (row i))=
      StationaryTripleRankData.coreId i :=
    (core_rows_exact i).2.trans (core_rows_exact i).1
  constructor
  · change StationaryGraphCertificate.phaseOf (StationaryTripleRankData.coreId i)=
      (row i).phase
    rw [← hc]
    exact StationaryGraphCertificate.phaseOf_encode _ _ (row_bounded (row i))
  · rw [← hc]
    exact StationaryGraphCertificate.vertexOf_encode _ _ (row_bounded (row i))

private theorem rowBlocks (b : Fin 186) : RowBlock b.val := by
  refine Fin.cases row_block_000 ?_ b
  intro b
  refine Fin.cases row_block_001 ?_ b
  intro b
  refine Fin.cases row_block_002 ?_ b
  intro b
  refine Fin.cases row_block_003 ?_ b
  intro b
  refine Fin.cases row_block_004 ?_ b
  intro b
  refine Fin.cases row_block_005 ?_ b
  intro b
  refine Fin.cases row_block_006 ?_ b
  intro b
  refine Fin.cases row_block_007 ?_ b
  intro b
  refine Fin.cases row_block_008 ?_ b
  intro b
  refine Fin.cases row_block_009 ?_ b
  intro b
  refine Fin.cases row_block_010 ?_ b
  intro b
  refine Fin.cases row_block_011 ?_ b
  intro b
  refine Fin.cases row_block_012 ?_ b
  intro b
  refine Fin.cases row_block_013 ?_ b
  intro b
  refine Fin.cases row_block_014 ?_ b
  intro b
  refine Fin.cases row_block_015 ?_ b
  intro b
  refine Fin.cases row_block_016 ?_ b
  intro b
  refine Fin.cases row_block_017 ?_ b
  intro b
  refine Fin.cases row_block_018 ?_ b
  intro b
  refine Fin.cases row_block_019 ?_ b
  intro b
  refine Fin.cases row_block_020 ?_ b
  intro b
  refine Fin.cases row_block_021 ?_ b
  intro b
  refine Fin.cases row_block_022 ?_ b
  intro b
  refine Fin.cases row_block_023 ?_ b
  intro b
  refine Fin.cases row_block_024 ?_ b
  intro b
  refine Fin.cases row_block_025 ?_ b
  intro b
  refine Fin.cases row_block_026 ?_ b
  intro b
  refine Fin.cases row_block_027 ?_ b
  intro b
  refine Fin.cases row_block_028 ?_ b
  intro b
  refine Fin.cases row_block_029 ?_ b
  intro b
  refine Fin.cases row_block_030 ?_ b
  intro b
  refine Fin.cases row_block_031 ?_ b
  intro b
  refine Fin.cases row_block_032 ?_ b
  intro b
  refine Fin.cases row_block_033 ?_ b
  intro b
  refine Fin.cases row_block_034 ?_ b
  intro b
  refine Fin.cases row_block_035 ?_ b
  intro b
  refine Fin.cases row_block_036 ?_ b
  intro b
  refine Fin.cases row_block_037 ?_ b
  intro b
  refine Fin.cases row_block_038 ?_ b
  intro b
  refine Fin.cases row_block_039 ?_ b
  intro b
  refine Fin.cases row_block_040 ?_ b
  intro b
  refine Fin.cases row_block_041 ?_ b
  intro b
  refine Fin.cases row_block_042 ?_ b
  intro b
  refine Fin.cases row_block_043 ?_ b
  intro b
  refine Fin.cases row_block_044 ?_ b
  intro b
  refine Fin.cases row_block_045 ?_ b
  intro b
  refine Fin.cases row_block_046 ?_ b
  intro b
  refine Fin.cases row_block_047 ?_ b
  intro b
  refine Fin.cases row_block_048 ?_ b
  intro b
  refine Fin.cases row_block_049 ?_ b
  intro b
  refine Fin.cases row_block_050 ?_ b
  intro b
  refine Fin.cases row_block_051 ?_ b
  intro b
  refine Fin.cases row_block_052 ?_ b
  intro b
  refine Fin.cases row_block_053 ?_ b
  intro b
  refine Fin.cases row_block_054 ?_ b
  intro b
  refine Fin.cases row_block_055 ?_ b
  intro b
  refine Fin.cases row_block_056 ?_ b
  intro b
  refine Fin.cases row_block_057 ?_ b
  intro b
  refine Fin.cases row_block_058 ?_ b
  intro b
  refine Fin.cases row_block_059 ?_ b
  intro b
  refine Fin.cases row_block_060 ?_ b
  intro b
  refine Fin.cases row_block_061 ?_ b
  intro b
  refine Fin.cases row_block_062 ?_ b
  intro b
  refine Fin.cases row_block_063 ?_ b
  intro b
  refine Fin.cases row_block_064 ?_ b
  intro b
  refine Fin.cases row_block_065 ?_ b
  intro b
  refine Fin.cases row_block_066 ?_ b
  intro b
  refine Fin.cases row_block_067 ?_ b
  intro b
  refine Fin.cases row_block_068 ?_ b
  intro b
  refine Fin.cases row_block_069 ?_ b
  intro b
  refine Fin.cases row_block_070 ?_ b
  intro b
  refine Fin.cases row_block_071 ?_ b
  intro b
  refine Fin.cases row_block_072 ?_ b
  intro b
  refine Fin.cases row_block_073 ?_ b
  intro b
  refine Fin.cases row_block_074 ?_ b
  intro b
  refine Fin.cases row_block_075 ?_ b
  intro b
  refine Fin.cases row_block_076 ?_ b
  intro b
  refine Fin.cases row_block_077 ?_ b
  intro b
  refine Fin.cases row_block_078 ?_ b
  intro b
  refine Fin.cases row_block_079 ?_ b
  intro b
  refine Fin.cases row_block_080 ?_ b
  intro b
  refine Fin.cases row_block_081 ?_ b
  intro b
  refine Fin.cases row_block_082 ?_ b
  intro b
  refine Fin.cases row_block_083 ?_ b
  intro b
  refine Fin.cases row_block_084 ?_ b
  intro b
  refine Fin.cases row_block_085 ?_ b
  intro b
  refine Fin.cases row_block_086 ?_ b
  intro b
  refine Fin.cases row_block_087 ?_ b
  intro b
  refine Fin.cases row_block_088 ?_ b
  intro b
  refine Fin.cases row_block_089 ?_ b
  intro b
  refine Fin.cases row_block_090 ?_ b
  intro b
  refine Fin.cases row_block_091 ?_ b
  intro b
  refine Fin.cases row_block_092 ?_ b
  intro b
  refine Fin.cases row_block_093 ?_ b
  intro b
  refine Fin.cases row_block_094 ?_ b
  intro b
  refine Fin.cases row_block_095 ?_ b
  intro b
  refine Fin.cases row_block_096 ?_ b
  intro b
  refine Fin.cases row_block_097 ?_ b
  intro b
  refine Fin.cases row_block_098 ?_ b
  intro b
  refine Fin.cases row_block_099 ?_ b
  intro b
  refine Fin.cases row_block_100 ?_ b
  intro b
  refine Fin.cases row_block_101 ?_ b
  intro b
  refine Fin.cases row_block_102 ?_ b
  intro b
  refine Fin.cases row_block_103 ?_ b
  intro b
  refine Fin.cases row_block_104 ?_ b
  intro b
  refine Fin.cases row_block_105 ?_ b
  intro b
  refine Fin.cases row_block_106 ?_ b
  intro b
  refine Fin.cases row_block_107 ?_ b
  intro b
  refine Fin.cases row_block_108 ?_ b
  intro b
  refine Fin.cases row_block_109 ?_ b
  intro b
  refine Fin.cases row_block_110 ?_ b
  intro b
  refine Fin.cases row_block_111 ?_ b
  intro b
  refine Fin.cases row_block_112 ?_ b
  intro b
  refine Fin.cases row_block_113 ?_ b
  intro b
  refine Fin.cases row_block_114 ?_ b
  intro b
  refine Fin.cases row_block_115 ?_ b
  intro b
  refine Fin.cases row_block_116 ?_ b
  intro b
  refine Fin.cases row_block_117 ?_ b
  intro b
  refine Fin.cases row_block_118 ?_ b
  intro b
  refine Fin.cases row_block_119 ?_ b
  intro b
  refine Fin.cases row_block_120 ?_ b
  intro b
  refine Fin.cases row_block_121 ?_ b
  intro b
  refine Fin.cases row_block_122 ?_ b
  intro b
  refine Fin.cases row_block_123 ?_ b
  intro b
  refine Fin.cases row_block_124 ?_ b
  intro b
  refine Fin.cases row_block_125 ?_ b
  intro b
  refine Fin.cases row_block_126 ?_ b
  intro b
  refine Fin.cases row_block_127 ?_ b
  intro b
  refine Fin.cases row_block_128 ?_ b
  intro b
  refine Fin.cases row_block_129 ?_ b
  intro b
  refine Fin.cases row_block_130 ?_ b
  intro b
  refine Fin.cases row_block_131 ?_ b
  intro b
  refine Fin.cases row_block_132 ?_ b
  intro b
  refine Fin.cases row_block_133 ?_ b
  intro b
  refine Fin.cases row_block_134 ?_ b
  intro b
  refine Fin.cases row_block_135 ?_ b
  intro b
  refine Fin.cases row_block_136 ?_ b
  intro b
  refine Fin.cases row_block_137 ?_ b
  intro b
  refine Fin.cases row_block_138 ?_ b
  intro b
  refine Fin.cases row_block_139 ?_ b
  intro b
  refine Fin.cases row_block_140 ?_ b
  intro b
  refine Fin.cases row_block_141 ?_ b
  intro b
  refine Fin.cases row_block_142 ?_ b
  intro b
  refine Fin.cases row_block_143 ?_ b
  intro b
  refine Fin.cases row_block_144 ?_ b
  intro b
  refine Fin.cases row_block_145 ?_ b
  intro b
  refine Fin.cases row_block_146 ?_ b
  intro b
  refine Fin.cases row_block_147 ?_ b
  intro b
  refine Fin.cases row_block_148 ?_ b
  intro b
  refine Fin.cases row_block_149 ?_ b
  intro b
  refine Fin.cases row_block_150 ?_ b
  intro b
  refine Fin.cases row_block_151 ?_ b
  intro b
  refine Fin.cases row_block_152 ?_ b
  intro b
  refine Fin.cases row_block_153 ?_ b
  intro b
  refine Fin.cases row_block_154 ?_ b
  intro b
  refine Fin.cases row_block_155 ?_ b
  intro b
  refine Fin.cases row_block_156 ?_ b
  intro b
  refine Fin.cases row_block_157 ?_ b
  intro b
  refine Fin.cases row_block_158 ?_ b
  intro b
  refine Fin.cases row_block_159 ?_ b
  intro b
  refine Fin.cases row_block_160 ?_ b
  intro b
  refine Fin.cases row_block_161 ?_ b
  intro b
  refine Fin.cases row_block_162 ?_ b
  intro b
  refine Fin.cases row_block_163 ?_ b
  intro b
  refine Fin.cases row_block_164 ?_ b
  intro b
  refine Fin.cases row_block_165 ?_ b
  intro b
  refine Fin.cases row_block_166 ?_ b
  intro b
  refine Fin.cases row_block_167 ?_ b
  intro b
  refine Fin.cases row_block_168 ?_ b
  intro b
  refine Fin.cases row_block_169 ?_ b
  intro b
  refine Fin.cases row_block_170 ?_ b
  intro b
  refine Fin.cases row_block_171 ?_ b
  intro b
  refine Fin.cases row_block_172 ?_ b
  intro b
  refine Fin.cases row_block_173 ?_ b
  intro b
  refine Fin.cases row_block_174 ?_ b
  intro b
  refine Fin.cases row_block_175 ?_ b
  intro b
  refine Fin.cases row_block_176 ?_ b
  intro b
  refine Fin.cases row_block_177 ?_ b
  intro b
  refine Fin.cases row_block_178 ?_ b
  intro b
  refine Fin.cases row_block_179 ?_ b
  intro b
  refine Fin.cases row_block_180 ?_ b
  intro b
  refine Fin.cases row_block_181 ?_ b
  intro b
  refine Fin.cases row_block_182 ?_ b
  intro b
  refine Fin.cases row_block_183 ?_ b
  intro b
  refine Fin.cases row_block_184 ?_ b
  intro b
  refine Fin.cases row_block_185 ?_ b
  intro b
  exact Fin.elim0 b

private theorem seedBlocks (b : Fin 185) : SeedBlock b.val := by
  refine Fin.cases seed_block_000 ?_ b
  intro b
  refine Fin.cases seed_block_001 ?_ b
  intro b
  refine Fin.cases seed_block_002 ?_ b
  intro b
  refine Fin.cases seed_block_003 ?_ b
  intro b
  refine Fin.cases seed_block_004 ?_ b
  intro b
  refine Fin.cases seed_block_005 ?_ b
  intro b
  refine Fin.cases seed_block_006 ?_ b
  intro b
  refine Fin.cases seed_block_007 ?_ b
  intro b
  refine Fin.cases seed_block_008 ?_ b
  intro b
  refine Fin.cases seed_block_009 ?_ b
  intro b
  refine Fin.cases seed_block_010 ?_ b
  intro b
  refine Fin.cases seed_block_011 ?_ b
  intro b
  refine Fin.cases seed_block_012 ?_ b
  intro b
  refine Fin.cases seed_block_013 ?_ b
  intro b
  refine Fin.cases seed_block_014 ?_ b
  intro b
  refine Fin.cases seed_block_015 ?_ b
  intro b
  refine Fin.cases seed_block_016 ?_ b
  intro b
  refine Fin.cases seed_block_017 ?_ b
  intro b
  refine Fin.cases seed_block_018 ?_ b
  intro b
  refine Fin.cases seed_block_019 ?_ b
  intro b
  refine Fin.cases seed_block_020 ?_ b
  intro b
  refine Fin.cases seed_block_021 ?_ b
  intro b
  refine Fin.cases seed_block_022 ?_ b
  intro b
  refine Fin.cases seed_block_023 ?_ b
  intro b
  refine Fin.cases seed_block_024 ?_ b
  intro b
  refine Fin.cases seed_block_025 ?_ b
  intro b
  refine Fin.cases seed_block_026 ?_ b
  intro b
  refine Fin.cases seed_block_027 ?_ b
  intro b
  refine Fin.cases seed_block_028 ?_ b
  intro b
  refine Fin.cases seed_block_029 ?_ b
  intro b
  refine Fin.cases seed_block_030 ?_ b
  intro b
  refine Fin.cases seed_block_031 ?_ b
  intro b
  refine Fin.cases seed_block_032 ?_ b
  intro b
  refine Fin.cases seed_block_033 ?_ b
  intro b
  refine Fin.cases seed_block_034 ?_ b
  intro b
  refine Fin.cases seed_block_035 ?_ b
  intro b
  refine Fin.cases seed_block_036 ?_ b
  intro b
  refine Fin.cases seed_block_037 ?_ b
  intro b
  refine Fin.cases seed_block_038 ?_ b
  intro b
  refine Fin.cases seed_block_039 ?_ b
  intro b
  refine Fin.cases seed_block_040 ?_ b
  intro b
  refine Fin.cases seed_block_041 ?_ b
  intro b
  refine Fin.cases seed_block_042 ?_ b
  intro b
  refine Fin.cases seed_block_043 ?_ b
  intro b
  refine Fin.cases seed_block_044 ?_ b
  intro b
  refine Fin.cases seed_block_045 ?_ b
  intro b
  refine Fin.cases seed_block_046 ?_ b
  intro b
  refine Fin.cases seed_block_047 ?_ b
  intro b
  refine Fin.cases seed_block_048 ?_ b
  intro b
  refine Fin.cases seed_block_049 ?_ b
  intro b
  refine Fin.cases seed_block_050 ?_ b
  intro b
  refine Fin.cases seed_block_051 ?_ b
  intro b
  refine Fin.cases seed_block_052 ?_ b
  intro b
  refine Fin.cases seed_block_053 ?_ b
  intro b
  refine Fin.cases seed_block_054 ?_ b
  intro b
  refine Fin.cases seed_block_055 ?_ b
  intro b
  refine Fin.cases seed_block_056 ?_ b
  intro b
  refine Fin.cases seed_block_057 ?_ b
  intro b
  refine Fin.cases seed_block_058 ?_ b
  intro b
  refine Fin.cases seed_block_059 ?_ b
  intro b
  refine Fin.cases seed_block_060 ?_ b
  intro b
  refine Fin.cases seed_block_061 ?_ b
  intro b
  refine Fin.cases seed_block_062 ?_ b
  intro b
  refine Fin.cases seed_block_063 ?_ b
  intro b
  refine Fin.cases seed_block_064 ?_ b
  intro b
  refine Fin.cases seed_block_065 ?_ b
  intro b
  refine Fin.cases seed_block_066 ?_ b
  intro b
  refine Fin.cases seed_block_067 ?_ b
  intro b
  refine Fin.cases seed_block_068 ?_ b
  intro b
  refine Fin.cases seed_block_069 ?_ b
  intro b
  refine Fin.cases seed_block_070 ?_ b
  intro b
  refine Fin.cases seed_block_071 ?_ b
  intro b
  refine Fin.cases seed_block_072 ?_ b
  intro b
  refine Fin.cases seed_block_073 ?_ b
  intro b
  refine Fin.cases seed_block_074 ?_ b
  intro b
  refine Fin.cases seed_block_075 ?_ b
  intro b
  refine Fin.cases seed_block_076 ?_ b
  intro b
  refine Fin.cases seed_block_077 ?_ b
  intro b
  refine Fin.cases seed_block_078 ?_ b
  intro b
  refine Fin.cases seed_block_079 ?_ b
  intro b
  refine Fin.cases seed_block_080 ?_ b
  intro b
  refine Fin.cases seed_block_081 ?_ b
  intro b
  refine Fin.cases seed_block_082 ?_ b
  intro b
  refine Fin.cases seed_block_083 ?_ b
  intro b
  refine Fin.cases seed_block_084 ?_ b
  intro b
  refine Fin.cases seed_block_085 ?_ b
  intro b
  refine Fin.cases seed_block_086 ?_ b
  intro b
  refine Fin.cases seed_block_087 ?_ b
  intro b
  refine Fin.cases seed_block_088 ?_ b
  intro b
  refine Fin.cases seed_block_089 ?_ b
  intro b
  refine Fin.cases seed_block_090 ?_ b
  intro b
  refine Fin.cases seed_block_091 ?_ b
  intro b
  refine Fin.cases seed_block_092 ?_ b
  intro b
  refine Fin.cases seed_block_093 ?_ b
  intro b
  refine Fin.cases seed_block_094 ?_ b
  intro b
  refine Fin.cases seed_block_095 ?_ b
  intro b
  refine Fin.cases seed_block_096 ?_ b
  intro b
  refine Fin.cases seed_block_097 ?_ b
  intro b
  refine Fin.cases seed_block_098 ?_ b
  intro b
  refine Fin.cases seed_block_099 ?_ b
  intro b
  refine Fin.cases seed_block_100 ?_ b
  intro b
  refine Fin.cases seed_block_101 ?_ b
  intro b
  refine Fin.cases seed_block_102 ?_ b
  intro b
  refine Fin.cases seed_block_103 ?_ b
  intro b
  refine Fin.cases seed_block_104 ?_ b
  intro b
  refine Fin.cases seed_block_105 ?_ b
  intro b
  refine Fin.cases seed_block_106 ?_ b
  intro b
  refine Fin.cases seed_block_107 ?_ b
  intro b
  refine Fin.cases seed_block_108 ?_ b
  intro b
  refine Fin.cases seed_block_109 ?_ b
  intro b
  refine Fin.cases seed_block_110 ?_ b
  intro b
  refine Fin.cases seed_block_111 ?_ b
  intro b
  refine Fin.cases seed_block_112 ?_ b
  intro b
  refine Fin.cases seed_block_113 ?_ b
  intro b
  refine Fin.cases seed_block_114 ?_ b
  intro b
  refine Fin.cases seed_block_115 ?_ b
  intro b
  refine Fin.cases seed_block_116 ?_ b
  intro b
  refine Fin.cases seed_block_117 ?_ b
  intro b
  refine Fin.cases seed_block_118 ?_ b
  intro b
  refine Fin.cases seed_block_119 ?_ b
  intro b
  refine Fin.cases seed_block_120 ?_ b
  intro b
  refine Fin.cases seed_block_121 ?_ b
  intro b
  refine Fin.cases seed_block_122 ?_ b
  intro b
  refine Fin.cases seed_block_123 ?_ b
  intro b
  refine Fin.cases seed_block_124 ?_ b
  intro b
  refine Fin.cases seed_block_125 ?_ b
  intro b
  refine Fin.cases seed_block_126 ?_ b
  intro b
  refine Fin.cases seed_block_127 ?_ b
  intro b
  refine Fin.cases seed_block_128 ?_ b
  intro b
  refine Fin.cases seed_block_129 ?_ b
  intro b
  refine Fin.cases seed_block_130 ?_ b
  intro b
  refine Fin.cases seed_block_131 ?_ b
  intro b
  refine Fin.cases seed_block_132 ?_ b
  intro b
  refine Fin.cases seed_block_133 ?_ b
  intro b
  refine Fin.cases seed_block_134 ?_ b
  intro b
  refine Fin.cases seed_block_135 ?_ b
  intro b
  refine Fin.cases seed_block_136 ?_ b
  intro b
  refine Fin.cases seed_block_137 ?_ b
  intro b
  refine Fin.cases seed_block_138 ?_ b
  intro b
  refine Fin.cases seed_block_139 ?_ b
  intro b
  refine Fin.cases seed_block_140 ?_ b
  intro b
  refine Fin.cases seed_block_141 ?_ b
  intro b
  refine Fin.cases seed_block_142 ?_ b
  intro b
  refine Fin.cases seed_block_143 ?_ b
  intro b
  refine Fin.cases seed_block_144 ?_ b
  intro b
  refine Fin.cases seed_block_145 ?_ b
  intro b
  refine Fin.cases seed_block_146 ?_ b
  intro b
  refine Fin.cases seed_block_147 ?_ b
  intro b
  refine Fin.cases seed_block_148 ?_ b
  intro b
  refine Fin.cases seed_block_149 ?_ b
  intro b
  refine Fin.cases seed_block_150 ?_ b
  intro b
  refine Fin.cases seed_block_151 ?_ b
  intro b
  refine Fin.cases seed_block_152 ?_ b
  intro b
  refine Fin.cases seed_block_153 ?_ b
  intro b
  refine Fin.cases seed_block_154 ?_ b
  intro b
  refine Fin.cases seed_block_155 ?_ b
  intro b
  refine Fin.cases seed_block_156 ?_ b
  intro b
  refine Fin.cases seed_block_157 ?_ b
  intro b
  refine Fin.cases seed_block_158 ?_ b
  intro b
  refine Fin.cases seed_block_159 ?_ b
  intro b
  refine Fin.cases seed_block_160 ?_ b
  intro b
  refine Fin.cases seed_block_161 ?_ b
  intro b
  refine Fin.cases seed_block_162 ?_ b
  intro b
  refine Fin.cases seed_block_163 ?_ b
  intro b
  refine Fin.cases seed_block_164 ?_ b
  intro b
  refine Fin.cases seed_block_165 ?_ b
  intro b
  refine Fin.cases seed_block_166 ?_ b
  intro b
  refine Fin.cases seed_block_167 ?_ b
  intro b
  refine Fin.cases seed_block_168 ?_ b
  intro b
  refine Fin.cases seed_block_169 ?_ b
  intro b
  refine Fin.cases seed_block_170 ?_ b
  intro b
  refine Fin.cases seed_block_171 ?_ b
  intro b
  refine Fin.cases seed_block_172 ?_ b
  intro b
  refine Fin.cases seed_block_173 ?_ b
  intro b
  refine Fin.cases seed_block_174 ?_ b
  intro b
  refine Fin.cases seed_block_175 ?_ b
  intro b
  refine Fin.cases seed_block_176 ?_ b
  intro b
  refine Fin.cases seed_block_177 ?_ b
  intro b
  refine Fin.cases seed_block_178 ?_ b
  intro b
  refine Fin.cases seed_block_179 ?_ b
  intro b
  refine Fin.cases seed_block_180 ?_ b
  intro b
  refine Fin.cases seed_block_181 ?_ b
  intro b
  refine Fin.cases seed_block_182 ?_ b
  intro b
  refine Fin.cases seed_block_183 ?_ b
  intro b
  refine Fin.cases seed_block_184 ?_ b
  intro b
  exact Fin.elim0 b

private theorem rawRows : ∀ u : ProductId, RawRowCertificate u := by
  intro u
  have hu := u.isLt
  have hb : u.val/16<186 := by omega
  have h := rowBlocks ⟨u.val/16,hb⟩ ⟨u.val%16,Nat.mod_lt _ (by decide)⟩
  change RawRowAt (16*(u.val/16)+u.val%16) at h
  have heq : 16*(u.val/16)+u.val%16=u.val := by omega
  rw [heq] at h
  simpa only [RawRowAt,dif_pos u.isLt] using h

private theorem rawSeeds : ∀ p : ParentId, RawSeedCertificate p := by
  intro p
  have hp := p.isLt
  have hb : p.val/16<185 := by omega
  have h := seedBlocks ⟨p.val/16,hb⟩ ⟨p.val%16,Nat.mod_lt _ (by decide)⟩
  change RawSeedAt (16*(p.val/16)+p.val%16) at h
  have heq : 16*(p.val/16)+p.val%16=p.val := by omega
  rw [heq] at h
  simpa only [RawSeedAt,dif_pos p.isLt] using h

/-- Every product row equals the permitted parent row, with exact next monitor states. -/
theorem rows_certified {qCount : Nat} (oldMonitor : ParentId → Fin qCount) :
    RowsCertified (parentTable (parentData oldMonitor)) parentOutgoing observe
      (savedProduct oldMonitor) := by
  change ∀ u : ProductId, RawRowCertificate u
  exact rawRows

/-- All original parent IDs are canonical reset-over-five seeds.
This statement alone makes no assertion about a physical Entry. -/
theorem canonical_seeds {qCount : Nat} (oldMonitor : ParentId → Fin qCount) :
    CanonicalSeeds (parentTable (parentData oldMonitor)) observe
      (savedProduct oldMonitor) canonicalSeed := by
  change ∀ p : ParentId, RawSeedCertificate p
  exact rawSeeds

theorem certificate {qCount : Nat} (oldMonitor : ParentId → Fin qCount) :
    Certificate (data oldMonitor) := by
  exact ⟨rows_certified oldMonitor,canonical_seeds oldMonitor⟩

/-- The inherited parent completeness theorem is still required explicitly. -/
theorem successor_complete {qCount : Nat} (oldMonitor : ParentId → Fin qCount)
    (baseEdge : BaseId → BaseId → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word 159 → BaseId → Prop)
    (oldMonitorOK : Fin qCount → BaseId → Prop)
    (oldDelta : Fin qCount → BaseId → Fin qCount)
    (parentComplete : FiniteRetainedHistoryFold.SuccessorComplete
      (parentTable (parentData oldMonitor)) baseEdge windowOK oldMonitorOK oldDelta) :
    FiniteRetainedHistoryFold.SuccessorComplete (productTable (savedProduct oldMonitor))
      baseEdge windowOK (jointMonitorOK oldMonitorOK observe) (jointDelta oldDelta observe) := by
  exact certificate_successor_complete (data oldMonitor) baseEdge windowOK
    oldMonitorOK oldDelta (certificate oldMonitor) parentComplete


#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.data_shape
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_rows_exact
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.observations_encoded
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.rows_certified
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.canonical_seeds
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.certificate
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.successor_complete

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage
