import P196.UniformSixRelaxationProbe.StationaryTripleRankData
import P196.UniformSixRelaxationProbe.StationaryGraphSemantics

/-! Exact retained adjacency for the already saved 159-node core.
The dense rows transcribe immutable input
172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f,
SHA256 97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df.
Its original IDs equal the existing StationaryTripleRankData.coreIds.
No physical Entry or later retained-history closure is assumed. -/
namespace UniformSixRelaxationProbe.SavedCore159Adjacency

open StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original dense target indices, in their saved order. -/
def savedAdjacency : Array (List Nat) :=
  #[[41,42,43,48],
  [42,43,48],
  [41,42,43,48],
  [42,43,48],
  [44,45,46,49],
  [45,46,49],
  [44,45,46,49],
  [45,46,49],
  [51,53,54,55],
  [51,53,54,55,57],
  [51,53,54,55],
  [51,53,54,55,57],
  [56,58],
  [56,58,59],
  [47],
  [56,58],
  [56,58,59],
  [50],
  [52],
  [52],
  [41,42,43,48],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [51,53,54,55],
  [51,53,54,55],
  [51,53,54,55],
  [51,53,54,55],
  [47],
  [47],
  [56,58],
  [56,58],
  [56,58],
  [56,58],
  [47],
  [47],
  [50],
  [50],
  [60,61],
  [66],
  [72,73],
  [68,69],
  [76,77],
  [81,82],
  [87,88],
  [85,86],
  [89,90],
  [91,92],
  [80],
  [64,65],
  [62,63],
  [67],
  [74,75],
  [70,71],
  [80],
  [78,79],
  [83,84],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [106],
  [106],
  [95,99,102,105],
  [99,102,105],
  [95,99,102,105],
  [99,102,105],
  [97,101,104],
  [101,104],
  [97,101,104],
  [101,104],
  [107,108,109,110],
  [107,108,109,110],
  [107,108,109,110],
  [107,108,109,110],
  [96,98,100,103],
  [93,95,99,102,105],
  [95,99,102,105],
  [93,95,99,102,105],
  [95,99,102,105],
  [94,97,101,104],
  [97,101,104],
  [94,97,101,104],
  [97,101,104],
  [107,108,109],
  [107,108,109,110],
  [107,108,109],
  [107,108,109,110],
  [115,116],
  [120],
  [119],
  [120],
  [121,122],
  [121,122],
  [123,124],
  [127,128],
  [127,128],
  [129,130],
  [133,134],
  [133,134],
  [119],
  [111,112],
  [113,114],
  [117,118],
  [125,126],
  [131,132],
  [148,151,152,153],
  [148,151,152,153,157],
  [148,151,152,153],
  [148,151,152,153,157],
  [154,155,156],
  [154,155,156,158],
  [154,155,156],
  [154,155,156,158],
  [135,136,137,138,140,142,145,149],
  [150],
  [147],
  [147],
  [148,151,152,153],
  [148,151,152,153],
  [148,151,152,153],
  [148,151,152,153],
  [139,141,143],
  [141,143],
  [154,155,156],
  [154,155,156],
  [154,155,156],
  [154,155,156],
  [144,146],
  [146],
  [6,7],
  [10,11],
  [15,16],
  [20],
  [25,26],
  [23,24],
  [29,30],
  [27,28],
  [35,36],
  [37,38],
  [33,34],
  [39,40],
  [19],
  [0,1],
  [20],
  [2,3],
  [4,5],
  [8,9],
  [12,13],
  [14],
  [17],
  [18],
  [21,22],
  [31,32]]

/-- Complete computed successors restricted to the existing core IDs. -/
def computedDenseRow (i : Fin coreCount) : List Nat :=
  let out := successors (phaseOf (coreId i)) (vertexOf (coreId i))
  (List.range coreCount).filter (fun j => decide (coreIds.getD j 0 ∈ out))

def Adjacent (i j : Fin coreCount) : Prop :=
  j.val ∈ savedAdjacency.getD i.val []

instance (i j : Fin coreCount) : Decidable (Adjacent i j) := by
  unfold Adjacent
  infer_instance

private def RowCertificate (i : Fin coreCount) : Prop :=
  ValidNode (phaseOf (coreId i)) (vertexOf (coreId i)) ∧
  savedAdjacency.getD i.val [] = computedDenseRow i

private instance (i : Fin coreCount) : Decidable (RowCertificate i) := by
  unfold RowCertificate
  infer_instance

/-- Separate closed row proofs keep the original finite claims distinct.
The saved data and all public statements remain unchanged. -/
private theorem row_certificate_000 :
    RowCertificate ⟨0, by decide⟩ := by
  decide +kernel

private theorem row_certificate_001 :
    RowCertificate ⟨1, by decide⟩ := by
  decide +kernel

private theorem row_certificate_002 :
    RowCertificate ⟨2, by decide⟩ := by
  decide +kernel

private theorem row_certificate_003 :
    RowCertificate ⟨3, by decide⟩ := by
  decide +kernel

private theorem row_certificate_004 :
    RowCertificate ⟨4, by decide⟩ := by
  decide +kernel

private theorem row_certificate_005 :
    RowCertificate ⟨5, by decide⟩ := by
  decide +kernel

private theorem row_certificate_006 :
    RowCertificate ⟨6, by decide⟩ := by
  decide +kernel

private theorem row_certificate_007 :
    RowCertificate ⟨7, by decide⟩ := by
  decide +kernel

private theorem row_certificate_008 :
    RowCertificate ⟨8, by decide⟩ := by
  decide +kernel

private theorem row_certificate_009 :
    RowCertificate ⟨9, by decide⟩ := by
  decide +kernel

private theorem row_certificate_010 :
    RowCertificate ⟨10, by decide⟩ := by
  decide +kernel

private theorem row_certificate_011 :
    RowCertificate ⟨11, by decide⟩ := by
  decide +kernel

private theorem row_certificate_012 :
    RowCertificate ⟨12, by decide⟩ := by
  decide +kernel

private theorem row_certificate_013 :
    RowCertificate ⟨13, by decide⟩ := by
  decide +kernel

private theorem row_certificate_014 :
    RowCertificate ⟨14, by decide⟩ := by
  decide +kernel

private theorem row_certificate_015 :
    RowCertificate ⟨15, by decide⟩ := by
  decide +kernel

private theorem row_certificate_016 :
    RowCertificate ⟨16, by decide⟩ := by
  decide +kernel

private theorem row_certificate_017 :
    RowCertificate ⟨17, by decide⟩ := by
  decide +kernel

private theorem row_certificate_018 :
    RowCertificate ⟨18, by decide⟩ := by
  decide +kernel

private theorem row_certificate_019 :
    RowCertificate ⟨19, by decide⟩ := by
  decide +kernel

private theorem row_certificate_020 :
    RowCertificate ⟨20, by decide⟩ := by
  decide +kernel

private theorem row_certificate_021 :
    RowCertificate ⟨21, by decide⟩ := by
  decide +kernel

private theorem row_certificate_022 :
    RowCertificate ⟨22, by decide⟩ := by
  decide +kernel

private theorem row_certificate_023 :
    RowCertificate ⟨23, by decide⟩ := by
  decide +kernel

private theorem row_certificate_024 :
    RowCertificate ⟨24, by decide⟩ := by
  decide +kernel

private theorem row_certificate_025 :
    RowCertificate ⟨25, by decide⟩ := by
  decide +kernel

private theorem row_certificate_026 :
    RowCertificate ⟨26, by decide⟩ := by
  decide +kernel

private theorem row_certificate_027 :
    RowCertificate ⟨27, by decide⟩ := by
  decide +kernel

private theorem row_certificate_028 :
    RowCertificate ⟨28, by decide⟩ := by
  decide +kernel

private theorem row_certificate_029 :
    RowCertificate ⟨29, by decide⟩ := by
  decide +kernel

private theorem row_certificate_030 :
    RowCertificate ⟨30, by decide⟩ := by
  decide +kernel

private theorem row_certificate_031 :
    RowCertificate ⟨31, by decide⟩ := by
  decide +kernel

private theorem row_certificate_032 :
    RowCertificate ⟨32, by decide⟩ := by
  decide +kernel

private theorem row_certificate_033 :
    RowCertificate ⟨33, by decide⟩ := by
  decide +kernel

private theorem row_certificate_034 :
    RowCertificate ⟨34, by decide⟩ := by
  decide +kernel

private theorem row_certificate_035 :
    RowCertificate ⟨35, by decide⟩ := by
  decide +kernel

private theorem row_certificate_036 :
    RowCertificate ⟨36, by decide⟩ := by
  decide +kernel

private theorem row_certificate_037 :
    RowCertificate ⟨37, by decide⟩ := by
  decide +kernel

private theorem row_certificate_038 :
    RowCertificate ⟨38, by decide⟩ := by
  decide +kernel

private theorem row_certificate_039 :
    RowCertificate ⟨39, by decide⟩ := by
  decide +kernel

private theorem row_certificate_040 :
    RowCertificate ⟨40, by decide⟩ := by
  decide +kernel

private theorem row_certificate_041 :
    RowCertificate ⟨41, by decide⟩ := by
  decide +kernel

private theorem row_certificate_042 :
    RowCertificate ⟨42, by decide⟩ := by
  decide +kernel

private theorem row_certificate_043 :
    RowCertificate ⟨43, by decide⟩ := by
  decide +kernel

private theorem row_certificate_044 :
    RowCertificate ⟨44, by decide⟩ := by
  decide +kernel

private theorem row_certificate_045 :
    RowCertificate ⟨45, by decide⟩ := by
  decide +kernel

private theorem row_certificate_046 :
    RowCertificate ⟨46, by decide⟩ := by
  decide +kernel

private theorem row_certificate_047 :
    RowCertificate ⟨47, by decide⟩ := by
  decide +kernel

private theorem row_certificate_048 :
    RowCertificate ⟨48, by decide⟩ := by
  decide +kernel

private theorem row_certificate_049 :
    RowCertificate ⟨49, by decide⟩ := by
  decide +kernel

private theorem row_certificate_050 :
    RowCertificate ⟨50, by decide⟩ := by
  decide +kernel

private theorem row_certificate_051 :
    RowCertificate ⟨51, by decide⟩ := by
  decide +kernel

private theorem row_certificate_052 :
    RowCertificate ⟨52, by decide⟩ := by
  decide +kernel

private theorem row_certificate_053 :
    RowCertificate ⟨53, by decide⟩ := by
  decide +kernel

private theorem row_certificate_054 :
    RowCertificate ⟨54, by decide⟩ := by
  decide +kernel

private theorem row_certificate_055 :
    RowCertificate ⟨55, by decide⟩ := by
  decide +kernel

private theorem row_certificate_056 :
    RowCertificate ⟨56, by decide⟩ := by
  decide +kernel

private theorem row_certificate_057 :
    RowCertificate ⟨57, by decide⟩ := by
  decide +kernel

private theorem row_certificate_058 :
    RowCertificate ⟨58, by decide⟩ := by
  decide +kernel

private theorem row_certificate_059 :
    RowCertificate ⟨59, by decide⟩ := by
  decide +kernel

private theorem row_certificate_060 :
    RowCertificate ⟨60, by decide⟩ := by
  decide +kernel

private theorem row_certificate_061 :
    RowCertificate ⟨61, by decide⟩ := by
  decide +kernel

private theorem row_certificate_062 :
    RowCertificate ⟨62, by decide⟩ := by
  decide +kernel

private theorem row_certificate_063 :
    RowCertificate ⟨63, by decide⟩ := by
  decide +kernel

private theorem row_certificate_064 :
    RowCertificate ⟨64, by decide⟩ := by
  decide +kernel

private theorem row_certificate_065 :
    RowCertificate ⟨65, by decide⟩ := by
  decide +kernel

private theorem row_certificate_066 :
    RowCertificate ⟨66, by decide⟩ := by
  decide +kernel

private theorem row_certificate_067 :
    RowCertificate ⟨67, by decide⟩ := by
  decide +kernel

private theorem row_certificate_068 :
    RowCertificate ⟨68, by decide⟩ := by
  decide +kernel

private theorem row_certificate_069 :
    RowCertificate ⟨69, by decide⟩ := by
  decide +kernel

private theorem row_certificate_070 :
    RowCertificate ⟨70, by decide⟩ := by
  decide +kernel

private theorem row_certificate_071 :
    RowCertificate ⟨71, by decide⟩ := by
  decide +kernel

private theorem row_certificate_072 :
    RowCertificate ⟨72, by decide⟩ := by
  decide +kernel

private theorem row_certificate_073 :
    RowCertificate ⟨73, by decide⟩ := by
  decide +kernel

private theorem row_certificate_074 :
    RowCertificate ⟨74, by decide⟩ := by
  decide +kernel

private theorem row_certificate_075 :
    RowCertificate ⟨75, by decide⟩ := by
  decide +kernel

private theorem row_certificate_076 :
    RowCertificate ⟨76, by decide⟩ := by
  decide +kernel

private theorem row_certificate_077 :
    RowCertificate ⟨77, by decide⟩ := by
  decide +kernel

private theorem row_certificate_078 :
    RowCertificate ⟨78, by decide⟩ := by
  decide +kernel

private theorem row_certificate_079 :
    RowCertificate ⟨79, by decide⟩ := by
  decide +kernel

private theorem row_certificate_080 :
    RowCertificate ⟨80, by decide⟩ := by
  decide +kernel

private theorem row_certificate_081 :
    RowCertificate ⟨81, by decide⟩ := by
  decide +kernel

private theorem row_certificate_082 :
    RowCertificate ⟨82, by decide⟩ := by
  decide +kernel

private theorem row_certificate_083 :
    RowCertificate ⟨83, by decide⟩ := by
  decide +kernel

private theorem row_certificate_084 :
    RowCertificate ⟨84, by decide⟩ := by
  decide +kernel

private theorem row_certificate_085 :
    RowCertificate ⟨85, by decide⟩ := by
  decide +kernel

private theorem row_certificate_086 :
    RowCertificate ⟨86, by decide⟩ := by
  decide +kernel

private theorem row_certificate_087 :
    RowCertificate ⟨87, by decide⟩ := by
  decide +kernel

private theorem row_certificate_088 :
    RowCertificate ⟨88, by decide⟩ := by
  decide +kernel

private theorem row_certificate_089 :
    RowCertificate ⟨89, by decide⟩ := by
  decide +kernel

private theorem row_certificate_090 :
    RowCertificate ⟨90, by decide⟩ := by
  decide +kernel

private theorem row_certificate_091 :
    RowCertificate ⟨91, by decide⟩ := by
  decide +kernel

private theorem row_certificate_092 :
    RowCertificate ⟨92, by decide⟩ := by
  decide +kernel

private theorem row_certificate_093 :
    RowCertificate ⟨93, by decide⟩ := by
  decide +kernel

private theorem row_certificate_094 :
    RowCertificate ⟨94, by decide⟩ := by
  decide +kernel

private theorem row_certificate_095 :
    RowCertificate ⟨95, by decide⟩ := by
  decide +kernel

private theorem row_certificate_096 :
    RowCertificate ⟨96, by decide⟩ := by
  decide +kernel

private theorem row_certificate_097 :
    RowCertificate ⟨97, by decide⟩ := by
  decide +kernel

private theorem row_certificate_098 :
    RowCertificate ⟨98, by decide⟩ := by
  decide +kernel

private theorem row_certificate_099 :
    RowCertificate ⟨99, by decide⟩ := by
  decide +kernel

private theorem row_certificate_100 :
    RowCertificate ⟨100, by decide⟩ := by
  decide +kernel

private theorem row_certificate_101 :
    RowCertificate ⟨101, by decide⟩ := by
  decide +kernel

private theorem row_certificate_102 :
    RowCertificate ⟨102, by decide⟩ := by
  decide +kernel

private theorem row_certificate_103 :
    RowCertificate ⟨103, by decide⟩ := by
  decide +kernel

private theorem row_certificate_104 :
    RowCertificate ⟨104, by decide⟩ := by
  decide +kernel

private theorem row_certificate_105 :
    RowCertificate ⟨105, by decide⟩ := by
  decide +kernel

private theorem row_certificate_106 :
    RowCertificate ⟨106, by decide⟩ := by
  decide +kernel

private theorem row_certificate_107 :
    RowCertificate ⟨107, by decide⟩ := by
  decide +kernel

private theorem row_certificate_108 :
    RowCertificate ⟨108, by decide⟩ := by
  decide +kernel

private theorem row_certificate_109 :
    RowCertificate ⟨109, by decide⟩ := by
  decide +kernel

private theorem row_certificate_110 :
    RowCertificate ⟨110, by decide⟩ := by
  decide +kernel

private theorem row_certificate_111 :
    RowCertificate ⟨111, by decide⟩ := by
  decide +kernel

private theorem row_certificate_112 :
    RowCertificate ⟨112, by decide⟩ := by
  decide +kernel

private theorem row_certificate_113 :
    RowCertificate ⟨113, by decide⟩ := by
  decide +kernel

private theorem row_certificate_114 :
    RowCertificate ⟨114, by decide⟩ := by
  decide +kernel

private theorem row_certificate_115 :
    RowCertificate ⟨115, by decide⟩ := by
  decide +kernel

private theorem row_certificate_116 :
    RowCertificate ⟨116, by decide⟩ := by
  decide +kernel

private theorem row_certificate_117 :
    RowCertificate ⟨117, by decide⟩ := by
  decide +kernel

private theorem row_certificate_118 :
    RowCertificate ⟨118, by decide⟩ := by
  decide +kernel

private theorem row_certificate_119 :
    RowCertificate ⟨119, by decide⟩ := by
  decide +kernel

private theorem row_certificate_120 :
    RowCertificate ⟨120, by decide⟩ := by
  decide +kernel

private theorem row_certificate_121 :
    RowCertificate ⟨121, by decide⟩ := by
  decide +kernel

private theorem row_certificate_122 :
    RowCertificate ⟨122, by decide⟩ := by
  decide +kernel

private theorem row_certificate_123 :
    RowCertificate ⟨123, by decide⟩ := by
  decide +kernel

private theorem row_certificate_124 :
    RowCertificate ⟨124, by decide⟩ := by
  decide +kernel

private theorem row_certificate_125 :
    RowCertificate ⟨125, by decide⟩ := by
  decide +kernel

private theorem row_certificate_126 :
    RowCertificate ⟨126, by decide⟩ := by
  decide +kernel

private theorem row_certificate_127 :
    RowCertificate ⟨127, by decide⟩ := by
  decide +kernel

private theorem row_certificate_128 :
    RowCertificate ⟨128, by decide⟩ := by
  decide +kernel

private theorem row_certificate_129 :
    RowCertificate ⟨129, by decide⟩ := by
  decide +kernel

private theorem row_certificate_130 :
    RowCertificate ⟨130, by decide⟩ := by
  decide +kernel

private theorem row_certificate_131 :
    RowCertificate ⟨131, by decide⟩ := by
  decide +kernel

private theorem row_certificate_132 :
    RowCertificate ⟨132, by decide⟩ := by
  decide +kernel

private theorem row_certificate_133 :
    RowCertificate ⟨133, by decide⟩ := by
  decide +kernel

private theorem row_certificate_134 :
    RowCertificate ⟨134, by decide⟩ := by
  decide +kernel

private theorem row_certificate_135 :
    RowCertificate ⟨135, by decide⟩ := by
  decide +kernel

private theorem row_certificate_136 :
    RowCertificate ⟨136, by decide⟩ := by
  decide +kernel

private theorem row_certificate_137 :
    RowCertificate ⟨137, by decide⟩ := by
  decide +kernel

private theorem row_certificate_138 :
    RowCertificate ⟨138, by decide⟩ := by
  decide +kernel

private theorem row_certificate_139 :
    RowCertificate ⟨139, by decide⟩ := by
  decide +kernel

private theorem row_certificate_140 :
    RowCertificate ⟨140, by decide⟩ := by
  decide +kernel

private theorem row_certificate_141 :
    RowCertificate ⟨141, by decide⟩ := by
  decide +kernel

private theorem row_certificate_142 :
    RowCertificate ⟨142, by decide⟩ := by
  decide +kernel

private theorem row_certificate_143 :
    RowCertificate ⟨143, by decide⟩ := by
  decide +kernel

private theorem row_certificate_144 :
    RowCertificate ⟨144, by decide⟩ := by
  decide +kernel

private theorem row_certificate_145 :
    RowCertificate ⟨145, by decide⟩ := by
  decide +kernel

private theorem row_certificate_146 :
    RowCertificate ⟨146, by decide⟩ := by
  decide +kernel

private theorem row_certificate_147 :
    RowCertificate ⟨147, by decide⟩ := by
  decide +kernel

private theorem row_certificate_148 :
    RowCertificate ⟨148, by decide⟩ := by
  decide +kernel

private theorem row_certificate_149 :
    RowCertificate ⟨149, by decide⟩ := by
  decide +kernel

private theorem row_certificate_150 :
    RowCertificate ⟨150, by decide⟩ := by
  decide +kernel

private theorem row_certificate_151 :
    RowCertificate ⟨151, by decide⟩ := by
  decide +kernel

private theorem row_certificate_152 :
    RowCertificate ⟨152, by decide⟩ := by
  decide +kernel

private theorem row_certificate_153 :
    RowCertificate ⟨153, by decide⟩ := by
  decide +kernel

private theorem row_certificate_154 :
    RowCertificate ⟨154, by decide⟩ := by
  decide +kernel

private theorem row_certificate_155 :
    RowCertificate ⟨155, by decide⟩ := by
  decide +kernel

private theorem row_certificate_156 :
    RowCertificate ⟨156, by decide⟩ := by
  decide +kernel

private theorem row_certificate_157 :
    RowCertificate ⟨157, by decide⟩ := by
  decide +kernel

private theorem row_certificate_158 :
    RowCertificate ⟨158, by decide⟩ := by
  decide +kernel

/-- Logical assembly of the159 closed row certificates. -/
private theorem row_certificates : ∀ i : Fin coreCount, RowCertificate i := by
  exact (Fin.cases row_certificate_000 (Fin.cases row_certificate_001 (Fin.cases row_certificate_002 (Fin.cases row_certificate_003 (Fin.cases row_certificate_004 (Fin.cases row_certificate_005 (Fin.cases row_certificate_006 (Fin.cases row_certificate_007 (Fin.cases row_certificate_008 (Fin.cases row_certificate_009 (Fin.cases row_certificate_010 (Fin.cases row_certificate_011 (Fin.cases row_certificate_012 (Fin.cases row_certificate_013 (Fin.cases row_certificate_014 (Fin.cases row_certificate_015 (Fin.cases row_certificate_016 (Fin.cases row_certificate_017 (Fin.cases row_certificate_018 (Fin.cases row_certificate_019 (Fin.cases row_certificate_020 (Fin.cases row_certificate_021 (Fin.cases row_certificate_022 (Fin.cases row_certificate_023 (Fin.cases row_certificate_024 (Fin.cases row_certificate_025 (Fin.cases row_certificate_026 (Fin.cases row_certificate_027 (Fin.cases row_certificate_028 (Fin.cases row_certificate_029 (Fin.cases row_certificate_030 (Fin.cases row_certificate_031 (Fin.cases row_certificate_032 (Fin.cases row_certificate_033 (Fin.cases row_certificate_034 (Fin.cases row_certificate_035 (Fin.cases row_certificate_036 (Fin.cases row_certificate_037 (Fin.cases row_certificate_038 (Fin.cases row_certificate_039 (Fin.cases row_certificate_040 (Fin.cases row_certificate_041 (Fin.cases row_certificate_042 (Fin.cases row_certificate_043 (Fin.cases row_certificate_044 (Fin.cases row_certificate_045 (Fin.cases row_certificate_046 (Fin.cases row_certificate_047 (Fin.cases row_certificate_048 (Fin.cases row_certificate_049 (Fin.cases row_certificate_050 (Fin.cases row_certificate_051 (Fin.cases row_certificate_052 (Fin.cases row_certificate_053 (Fin.cases row_certificate_054 (Fin.cases row_certificate_055 (Fin.cases row_certificate_056 (Fin.cases row_certificate_057 (Fin.cases row_certificate_058 (Fin.cases row_certificate_059 (Fin.cases row_certificate_060 (Fin.cases row_certificate_061 (Fin.cases row_certificate_062 (Fin.cases row_certificate_063 (Fin.cases row_certificate_064 (Fin.cases row_certificate_065 (Fin.cases row_certificate_066 (Fin.cases row_certificate_067 (Fin.cases row_certificate_068 (Fin.cases row_certificate_069 (Fin.cases row_certificate_070 (Fin.cases row_certificate_071 (Fin.cases row_certificate_072 (Fin.cases row_certificate_073 (Fin.cases row_certificate_074 (Fin.cases row_certificate_075 (Fin.cases row_certificate_076 (Fin.cases row_certificate_077 (Fin.cases row_certificate_078 (Fin.cases row_certificate_079 (Fin.cases row_certificate_080 (Fin.cases row_certificate_081 (Fin.cases row_certificate_082 (Fin.cases row_certificate_083 (Fin.cases row_certificate_084 (Fin.cases row_certificate_085 (Fin.cases row_certificate_086 (Fin.cases row_certificate_087 (Fin.cases row_certificate_088 (Fin.cases row_certificate_089 (Fin.cases row_certificate_090 (Fin.cases row_certificate_091 (Fin.cases row_certificate_092 (Fin.cases row_certificate_093 (Fin.cases row_certificate_094 (Fin.cases row_certificate_095 (Fin.cases row_certificate_096 (Fin.cases row_certificate_097 (Fin.cases row_certificate_098 (Fin.cases row_certificate_099 (Fin.cases row_certificate_100 (Fin.cases row_certificate_101 (Fin.cases row_certificate_102 (Fin.cases row_certificate_103 (Fin.cases row_certificate_104 (Fin.cases row_certificate_105 (Fin.cases row_certificate_106 (Fin.cases row_certificate_107 (Fin.cases row_certificate_108 (Fin.cases row_certificate_109 (Fin.cases row_certificate_110 (Fin.cases row_certificate_111 (Fin.cases row_certificate_112 (Fin.cases row_certificate_113 (Fin.cases row_certificate_114 (Fin.cases row_certificate_115 (Fin.cases row_certificate_116 (Fin.cases row_certificate_117 (Fin.cases row_certificate_118 (Fin.cases row_certificate_119 (Fin.cases row_certificate_120 (Fin.cases row_certificate_121 (Fin.cases row_certificate_122 (Fin.cases row_certificate_123 (Fin.cases row_certificate_124 (Fin.cases row_certificate_125 (Fin.cases row_certificate_126 (Fin.cases row_certificate_127 (Fin.cases row_certificate_128 (Fin.cases row_certificate_129 (Fin.cases row_certificate_130 (Fin.cases row_certificate_131 (Fin.cases row_certificate_132 (Fin.cases row_certificate_133 (Fin.cases row_certificate_134 (Fin.cases row_certificate_135 (Fin.cases row_certificate_136 (Fin.cases row_certificate_137 (Fin.cases row_certificate_138 (Fin.cases row_certificate_139 (Fin.cases row_certificate_140 (Fin.cases row_certificate_141 (Fin.cases row_certificate_142 (Fin.cases row_certificate_143 (Fin.cases row_certificate_144 (Fin.cases row_certificate_145 (Fin.cases row_certificate_146 (Fin.cases row_certificate_147 (Fin.cases row_certificate_148 (Fin.cases row_certificate_149 (Fin.cases row_certificate_150 (Fin.cases row_certificate_151 (Fin.cases row_certificate_152 (Fin.cases row_certificate_153 (Fin.cases row_certificate_154 (Fin.cases row_certificate_155 (Fin.cases row_certificate_156 (Fin.cases row_certificate_157 (Fin.cases row_certificate_158 (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem table_shape :
    savedAdjacency.size = coreCount ∧
    (savedAdjacency.toList.map List.length).foldl (fun a b => a+b) 0 = 421 := by
  decide +kernel

theorem core_valid (i : Fin coreCount) :
    ValidNode (phaseOf (coreId i)) (vertexOf (coreId i)) :=
  (row_certificates i).1

theorem saved_adjacency_exact (i : Fin coreCount) :
    savedAdjacency.getD i.val [] = computedDenseRow i :=
  (row_certificates i).2

theorem saved_index_bound (i : Fin coreCount) (j : Nat)
    (h : j ∈ savedAdjacency.getD i.val []) : j < coreCount := by
  rw [saved_adjacency_exact i] at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem saved_edge_iff_successor (i j : Fin coreCount) :
    Adjacent i j ↔
      coreId j ∈ successors (phaseOf (coreId i)) (vertexOf (coreId i)) := by
  change j.val ∈ savedAdjacency.getD i.val [] ↔ _
  rw [saved_adjacency_exact i]
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr j.isLt,by simpa using h⟩

theorem computed_edge_iff_saved (i j : Fin coreCount) :
    coreId j ∈ (computedRow (coreId i)).getD [] ↔ Adjacent i j := by
  have hr : computedRow (coreId i) =
      some (successors (phaseOf (coreId i)) (vertexOf (coreId i))) := by
    unfold computedRow
    exact if_pos (core_valid i)
  rw [hr]
  change coreId j ∈ successors (phaseOf (coreId i)) (vertexOf (coreId i)) ↔
    Adjacent i j
  exact (saved_edge_iff_successor i j).symm

theorem computed_edge_saved (i j : Fin coreCount) (out : List Nat)
    (hrow : computedRow (coreId i) = some out)
    (htarget : coreId j ∈ out) : Adjacent i j := by
  apply (computed_edge_iff_saved i j).mp
  rw [hrow]
  exact htarget

#print axioms table_shape
#print axioms core_valid
#print axioms saved_adjacency_exact
#print axioms saved_index_bound
#print axioms saved_edge_iff_successor
#print axioms computed_edge_iff_saved
#print axioms computed_edge_saved

end UniformSixRelaxationProbe.SavedCore159Adjacency
