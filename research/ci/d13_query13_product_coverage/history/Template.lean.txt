import P196.UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage
import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore
import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-!
Concrete local completeness data for the original Query13 result.
Original result SHA256: f895079f7b14c7ce1b6798269b7e464c7a95374bf86b88a72dad7fbe225b3a42.
All 2957 parent IDs and all 2961 saved product IDs retain their numeric order.
The inherited monitor map and its carrier remain parameters.
Only supplied outgoing lists are checked; no possible-target enumeration,
old support search, graph regeneration, SCC computation, physical Entry,
parent completeness, or global physical coverage is asserted.
The closed checks below certify exact retained rows and canonical seeds.
-/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev BaseId := Fin 159
abbrev ParentId := Fin 2957
abbrev ProductId := Fin 2961
abbrev PackedState := FiniteFourteenStateEightWordMonitor.PackedState
abbrev Observation := FiniteFourteenStateEightWordMonitor.Observation

structure Boundary where
  phase : Fin 6
  w : Fin 19
  z : Fin 19
  x : Fin 19
  b : Fin 2

def originalIdData : Array Nat := #[@@CORE_IDS@@]
def boundaryData : Array Boundary := #[@@BOUNDARY_ROWS@@]
structure HistoryRow where
  a0 : BaseId
  a1 : BaseId
  a2 : BaseId
  a3 : BaseId
  a4 : BaseId

def parentHistoryData : Array HistoryRow := #[@@PARENT_HISTORIES@@]
def parentOutgoingData : Array (List ParentId) := #[@@PARENT_OUTGOING@@]
def productPayloadData : Array (ParentId × PackedState) := #[@@PRODUCT_PAYLOADS@@]
def productOutgoingData : Array (List ProductId) := #[@@PRODUCT_OUTGOING@@]
def canonicalSeedData : Array ProductId := #[@@CANONICAL_SEEDS@@]

def row (i : BaseId) : Boundary :=
  boundaryData.getD i.val
    ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩

def rowVertex (r : Boundary) : StationaryTripleProjection.Vertex :=
  ⟨r.w.val,r.z.val,r.x.val,r.b.val⟩

private theorem row_bounded (r : Boundary) :
    StationaryGraphCertificate.Bounded (rowVertex r) := by
  have hw := r.w.isLt
  have hz := r.z.isLt
  have hx := r.x.isLt
  have hb := r.b.isLt
  change r.w.val≤18 ∧ r.z.val≤18 ∧ r.x.val≤18 ∧ r.b.val≤1
  omega

def zLow (r : Boundary) : Fin 2 :=
  ⟨(r.w.val+r.b.val)/10,by
    have hw := r.w.isLt
    have hb := r.b.isLt
    omega⟩

def xLow (r : Boundary) : Fin 2 :=
  ⟨(r.z.val+(zLow r).val)/10,by
    have hz := r.z.isLt
    have hl := (zLow r).isLt
    omega⟩

/-- Original actual boundary ports: b, floor((w+b)/10), then floor((z+Lz)/10). -/
def observe (i : BaseId) : Observation where
  phase := (row i).phase
  value := fun d =>
    if d.val=0 then (row i).w else if d.val=1 then (row i).z else (row i).x
  low := fun d =>
    if d.val=0 then (row i).b else if d.val=1 then zLow (row i) else xLow (row i)

def parentHistory (p : ParentId) : FiniteRetainedHistoryFold.Word 159 :=
  let h := parentHistoryData.getD p.val
    ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
  fun j => if j.val=0 then h.a0 else if j.val=1 then h.a1 else
    if j.val=2 then h.a2 else if j.val=3 then h.a3 else h.a4

def parentOutgoing (p : ParentId) : List ParentId :=
  parentOutgoingData.getD p.val []

def productPayload (u : ProductId) : ParentId × PackedState :=
  productPayloadData.getD u.val (⟨0,by decide⟩,⟨0,by decide⟩)

def productOutgoing (u : ProductId) : List ProductId :=
  productOutgoingData.getD u.val []

def canonicalSeed (p : ParentId) : ProductId :=
  canonicalSeedData.getD p.val ⟨0,by decide⟩

/-- Shape certification prevents fallback defaults from replacing any declared row. -/
def DataShape : Prop :=
  originalIdData.size=159 ∧ boundaryData.size=159 ∧
  parentHistoryData.size=2957 ∧ parentOutgoingData.size=2957 ∧
  productPayloadData.size=2961 ∧ productOutgoingData.size=2961 ∧
  canonicalSeedData.size=2957

private instance : Decidable DataShape := by
  unfold DataShape
  infer_instance

theorem data_shape : DataShape := by
  decide +kernel

private def CoreBinding (i : BaseId) : Prop :=
  originalIdData.getD i.val 0=StationaryTripleRankData.coreId i ∧
  StationaryGraphCertificate.encode (row i).phase (rowVertex (row i))=
    originalIdData.getD i.val 0
private instance (i : BaseId) : Decidable (CoreBinding i) := by
  unfold CoreBinding
  infer_instance
private def CoreAt (n : Nat) : Prop :=
  if h : n<159 then CoreBinding ⟨n,h⟩ else True
private instance (n : Nat) : Decidable (CoreAt n) := by
  unfold CoreAt
  split <;> infer_instance
private def CoreBlock (b : Nat) : Prop := ∀ i : Fin 16, CoreAt (16*b+i.val)
private instance (b : Nat) : Decidable (CoreBlock b) := by
  unfold CoreBlock
  infer_instance

private theorem core_block_000 : CoreBlock 0 := by
  decide +kernel

private theorem core_block_001 : CoreBlock 1 := by
  decide +kernel

private theorem core_block_002 : CoreBlock 2 := by
  decide +kernel

private theorem core_block_003 : CoreBlock 3 := by
  decide +kernel

private theorem core_block_004 : CoreBlock 4 := by
  decide +kernel

private theorem core_block_005 : CoreBlock 5 := by
  decide +kernel

private theorem core_block_006 : CoreBlock 6 := by
  decide +kernel

private theorem core_block_007 : CoreBlock 7 := by
  decide +kernel

private theorem core_block_008 : CoreBlock 8 := by
  decide +kernel

private theorem core_block_009 : CoreBlock 9 := by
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

def parentData {qCount : Nat} (oldMonitor : ParentId → Fin qCount) :
    ParentData qCount where
  history := parentHistory
  monitor := oldMonitor
  outgoing := parentOutgoing
  observe := observe

def savedProduct {qCount : Nat} (oldMonitor : ParentId → Fin qCount) :
    Product (parentTable (parentData oldMonitor)) where
  count := 2961
  parent := fun u => (productPayload u).1
  after := fun u => (productPayload u).2
  outgoing := productOutgoing

def data {qCount : Nat} (oldMonitor : ParentId → Fin qCount) : Data qCount where
  parentData := parentData oldMonitor
  product := savedProduct oldMonitor
  seed := canonicalSeed

/-- This closed auxiliary instance supplies no inherited-monitor interpretation.
Both finite propositions erase its value definitionally. -/
private def closedOldMonitor : ParentId → Fin 1 := fun _ => ⟨0,by decide⟩

private def RawRowCertificate (u : ProductId) : Prop :=
  RowCertificate (parentTable (parentData closedOldMonitor)) parentOutgoing observe
    (savedProduct closedOldMonitor) u

private instance (u : ProductId) : Decidable (RawRowCertificate u) := by
  unfold RawRowCertificate
  infer_instance

private def RawSeedCertificate (p : ParentId) : Prop :=
  (canonicalSeed p).val=p.val ∧
  (productPayload (canonicalSeed p)).1=p ∧
  (productPayload (canonicalSeed p)).2=
    seedAfter (parentTable (parentData closedOldMonitor)) observe p

private instance (p : ParentId) : Decidable (RawSeedCertificate p) := by
  unfold RawSeedCertificate
  infer_instance

private def RawRowAt (n : Nat) : Prop :=
  if h : n<2961 then RawRowCertificate ⟨n,h⟩ else True

private instance (n : Nat) : Decidable (RawRowAt n) := by
  unfold RawRowAt
  split <;> infer_instance

private def RawSeedAt (n : Nat) : Prop :=
  if h : n<2957 then RawSeedCertificate ⟨n,h⟩ else True

private instance (n : Nat) : Decidable (RawSeedAt n) := by
  unfold RawSeedAt
  split <;> infer_instance

private def RowBlock (b : Nat) : Prop := ∀ i : Fin 16, RawRowAt (16*b+i.val)
private def SeedBlock (b : Nat) : Prop := ∀ i : Fin 16, RawSeedAt (16*b+i.val)

private instance (b : Nat) : Decidable (RowBlock b) := by
  unfold RowBlock
  infer_instance
private instance (b : Nat) : Decidable (SeedBlock b) := by
  unfold SeedBlock
  infer_instance

private theorem row_block_000 : RowBlock 0 := by
  decide +kernel

private theorem row_block_001 : RowBlock 1 := by
  decide +kernel

private theorem row_block_002 : RowBlock 2 := by
  decide +kernel

private theorem row_block_003 : RowBlock 3 := by
  decide +kernel

private theorem row_block_004 : RowBlock 4 := by
  decide +kernel

private theorem row_block_005 : RowBlock 5 := by
  decide +kernel

private theorem row_block_006 : RowBlock 6 := by
  decide +kernel

private theorem row_block_007 : RowBlock 7 := by
  decide +kernel

private theorem row_block_008 : RowBlock 8 := by
  decide +kernel

private theorem row_block_009 : RowBlock 9 := by
  decide +kernel

private theorem row_block_010 : RowBlock 10 := by
  decide +kernel

private theorem row_block_011 : RowBlock 11 := by
  decide +kernel

private theorem row_block_012 : RowBlock 12 := by
  decide +kernel

private theorem row_block_013 : RowBlock 13 := by
  decide +kernel

private theorem row_block_014 : RowBlock 14 := by
  decide +kernel

private theorem row_block_015 : RowBlock 15 := by
  decide +kernel

private theorem row_block_016 : RowBlock 16 := by
  decide +kernel

private theorem row_block_017 : RowBlock 17 := by
  decide +kernel

private theorem row_block_018 : RowBlock 18 := by
  decide +kernel

private theorem row_block_019 : RowBlock 19 := by
  decide +kernel

private theorem row_block_020 : RowBlock 20 := by
  decide +kernel

private theorem row_block_021 : RowBlock 21 := by
  decide +kernel

private theorem row_block_022 : RowBlock 22 := by
  decide +kernel

private theorem row_block_023 : RowBlock 23 := by
  decide +kernel

private theorem row_block_024 : RowBlock 24 := by
  decide +kernel

private theorem row_block_025 : RowBlock 25 := by
  decide +kernel

private theorem row_block_026 : RowBlock 26 := by
  decide +kernel

private theorem row_block_027 : RowBlock 27 := by
  decide +kernel

private theorem row_block_028 : RowBlock 28 := by
  decide +kernel

private theorem row_block_029 : RowBlock 29 := by
  decide +kernel

private theorem row_block_030 : RowBlock 30 := by
  decide +kernel

private theorem row_block_031 : RowBlock 31 := by
  decide +kernel

private theorem row_block_032 : RowBlock 32 := by
  decide +kernel

private theorem row_block_033 : RowBlock 33 := by
  decide +kernel

private theorem row_block_034 : RowBlock 34 := by
  decide +kernel

private theorem row_block_035 : RowBlock 35 := by
  decide +kernel

private theorem row_block_036 : RowBlock 36 := by
  decide +kernel

private theorem row_block_037 : RowBlock 37 := by
  decide +kernel

private theorem row_block_038 : RowBlock 38 := by
  decide +kernel

private theorem row_block_039 : RowBlock 39 := by
  decide +kernel

private theorem row_block_040 : RowBlock 40 := by
  decide +kernel

private theorem row_block_041 : RowBlock 41 := by
  decide +kernel

private theorem row_block_042 : RowBlock 42 := by
  decide +kernel

private theorem row_block_043 : RowBlock 43 := by
  decide +kernel

private theorem row_block_044 : RowBlock 44 := by
  decide +kernel

private theorem row_block_045 : RowBlock 45 := by
  decide +kernel

private theorem row_block_046 : RowBlock 46 := by
  decide +kernel

private theorem row_block_047 : RowBlock 47 := by
  decide +kernel

private theorem row_block_048 : RowBlock 48 := by
  decide +kernel

private theorem row_block_049 : RowBlock 49 := by
  decide +kernel

private theorem row_block_050 : RowBlock 50 := by
  decide +kernel

private theorem row_block_051 : RowBlock 51 := by
  decide +kernel

private theorem row_block_052 : RowBlock 52 := by
  decide +kernel

private theorem row_block_053 : RowBlock 53 := by
  decide +kernel

private theorem row_block_054 : RowBlock 54 := by
  decide +kernel

private theorem row_block_055 : RowBlock 55 := by
  decide +kernel

private theorem row_block_056 : RowBlock 56 := by
  decide +kernel

private theorem row_block_057 : RowBlock 57 := by
  decide +kernel

private theorem row_block_058 : RowBlock 58 := by
  decide +kernel

private theorem row_block_059 : RowBlock 59 := by
  decide +kernel

private theorem row_block_060 : RowBlock 60 := by
  decide +kernel

private theorem row_block_061 : RowBlock 61 := by
  decide +kernel

private theorem row_block_062 : RowBlock 62 := by
  decide +kernel

private theorem row_block_063 : RowBlock 63 := by
  decide +kernel

private theorem row_block_064 : RowBlock 64 := by
  decide +kernel

private theorem row_block_065 : RowBlock 65 := by
  decide +kernel

private theorem row_block_066 : RowBlock 66 := by
  decide +kernel

private theorem row_block_067 : RowBlock 67 := by
  decide +kernel

private theorem row_block_068 : RowBlock 68 := by
  decide +kernel

private theorem row_block_069 : RowBlock 69 := by
  decide +kernel

private theorem row_block_070 : RowBlock 70 := by
  decide +kernel

private theorem row_block_071 : RowBlock 71 := by
  decide +kernel

private theorem row_block_072 : RowBlock 72 := by
  decide +kernel

private theorem row_block_073 : RowBlock 73 := by
  decide +kernel

private theorem row_block_074 : RowBlock 74 := by
  decide +kernel

private theorem row_block_075 : RowBlock 75 := by
  decide +kernel

private theorem row_block_076 : RowBlock 76 := by
  decide +kernel

private theorem row_block_077 : RowBlock 77 := by
  decide +kernel

private theorem row_block_078 : RowBlock 78 := by
  decide +kernel

private theorem row_block_079 : RowBlock 79 := by
  decide +kernel

private theorem row_block_080 : RowBlock 80 := by
  decide +kernel

private theorem row_block_081 : RowBlock 81 := by
  decide +kernel

private theorem row_block_082 : RowBlock 82 := by
  decide +kernel

private theorem row_block_083 : RowBlock 83 := by
  decide +kernel

private theorem row_block_084 : RowBlock 84 := by
  decide +kernel

private theorem row_block_085 : RowBlock 85 := by
  decide +kernel

private theorem row_block_086 : RowBlock 86 := by
  decide +kernel

private theorem row_block_087 : RowBlock 87 := by
  decide +kernel

private theorem row_block_088 : RowBlock 88 := by
  decide +kernel

private theorem row_block_089 : RowBlock 89 := by
  decide +kernel

private theorem row_block_090 : RowBlock 90 := by
  decide +kernel

private theorem row_block_091 : RowBlock 91 := by
  decide +kernel

private theorem row_block_092 : RowBlock 92 := by
  decide +kernel

private theorem row_block_093 : RowBlock 93 := by
  decide +kernel

private theorem row_block_094 : RowBlock 94 := by
  decide +kernel

private theorem row_block_095 : RowBlock 95 := by
  decide +kernel

private theorem row_block_096 : RowBlock 96 := by
  decide +kernel

private theorem row_block_097 : RowBlock 97 := by
  decide +kernel

private theorem row_block_098 : RowBlock 98 := by
  decide +kernel

private theorem row_block_099 : RowBlock 99 := by
  decide +kernel

private theorem row_block_100 : RowBlock 100 := by
  decide +kernel

private theorem row_block_101 : RowBlock 101 := by
  decide +kernel

private theorem row_block_102 : RowBlock 102 := by
  decide +kernel

private theorem row_block_103 : RowBlock 103 := by
  decide +kernel

private theorem row_block_104 : RowBlock 104 := by
  decide +kernel

private theorem row_block_105 : RowBlock 105 := by
  decide +kernel

private theorem row_block_106 : RowBlock 106 := by
  decide +kernel

private theorem row_block_107 : RowBlock 107 := by
  decide +kernel

private theorem row_block_108 : RowBlock 108 := by
  decide +kernel

private theorem row_block_109 : RowBlock 109 := by
  decide +kernel

private theorem row_block_110 : RowBlock 110 := by
  decide +kernel

private theorem row_block_111 : RowBlock 111 := by
  decide +kernel

private theorem row_block_112 : RowBlock 112 := by
  decide +kernel

private theorem row_block_113 : RowBlock 113 := by
  decide +kernel

private theorem row_block_114 : RowBlock 114 := by
  decide +kernel

private theorem row_block_115 : RowBlock 115 := by
  decide +kernel

private theorem row_block_116 : RowBlock 116 := by
  decide +kernel

private theorem row_block_117 : RowBlock 117 := by
  decide +kernel

private theorem row_block_118 : RowBlock 118 := by
  decide +kernel

private theorem row_block_119 : RowBlock 119 := by
  decide +kernel

private theorem row_block_120 : RowBlock 120 := by
  decide +kernel

private theorem row_block_121 : RowBlock 121 := by
  decide +kernel

private theorem row_block_122 : RowBlock 122 := by
  decide +kernel

private theorem row_block_123 : RowBlock 123 := by
  decide +kernel

private theorem row_block_124 : RowBlock 124 := by
  decide +kernel

private theorem row_block_125 : RowBlock 125 := by
  decide +kernel

private theorem row_block_126 : RowBlock 126 := by
  decide +kernel

private theorem row_block_127 : RowBlock 127 := by
  decide +kernel

private theorem row_block_128 : RowBlock 128 := by
  decide +kernel

private theorem row_block_129 : RowBlock 129 := by
  decide +kernel

private theorem row_block_130 : RowBlock 130 := by
  decide +kernel

private theorem row_block_131 : RowBlock 131 := by
  decide +kernel

private theorem row_block_132 : RowBlock 132 := by
  decide +kernel

private theorem row_block_133 : RowBlock 133 := by
  decide +kernel

private theorem row_block_134 : RowBlock 134 := by
  decide +kernel

private theorem row_block_135 : RowBlock 135 := by
  decide +kernel

private theorem row_block_136 : RowBlock 136 := by
  decide +kernel

private theorem row_block_137 : RowBlock 137 := by
  decide +kernel

private theorem row_block_138 : RowBlock 138 := by
  decide +kernel

private theorem row_block_139 : RowBlock 139 := by
  decide +kernel

private theorem row_block_140 : RowBlock 140 := by
  decide +kernel

private theorem row_block_141 : RowBlock 141 := by
  decide +kernel

private theorem row_block_142 : RowBlock 142 := by
  decide +kernel

private theorem row_block_143 : RowBlock 143 := by
  decide +kernel

private theorem row_block_144 : RowBlock 144 := by
  decide +kernel

private theorem row_block_145 : RowBlock 145 := by
  decide +kernel

private theorem row_block_146 : RowBlock 146 := by
  decide +kernel

private theorem row_block_147 : RowBlock 147 := by
  decide +kernel

private theorem row_block_148 : RowBlock 148 := by
  decide +kernel

private theorem row_block_149 : RowBlock 149 := by
  decide +kernel

private theorem row_block_150 : RowBlock 150 := by
  decide +kernel

private theorem row_block_151 : RowBlock 151 := by
  decide +kernel

private theorem row_block_152 : RowBlock 152 := by
  decide +kernel

private theorem row_block_153 : RowBlock 153 := by
  decide +kernel

private theorem row_block_154 : RowBlock 154 := by
  decide +kernel

private theorem row_block_155 : RowBlock 155 := by
  decide +kernel

private theorem row_block_156 : RowBlock 156 := by
  decide +kernel

private theorem row_block_157 : RowBlock 157 := by
  decide +kernel

private theorem row_block_158 : RowBlock 158 := by
  decide +kernel

private theorem row_block_159 : RowBlock 159 := by
  decide +kernel

private theorem row_block_160 : RowBlock 160 := by
  decide +kernel

private theorem row_block_161 : RowBlock 161 := by
  decide +kernel

private theorem row_block_162 : RowBlock 162 := by
  decide +kernel

private theorem row_block_163 : RowBlock 163 := by
  decide +kernel

private theorem row_block_164 : RowBlock 164 := by
  decide +kernel

private theorem row_block_165 : RowBlock 165 := by
  decide +kernel

private theorem row_block_166 : RowBlock 166 := by
  decide +kernel

private theorem row_block_167 : RowBlock 167 := by
  decide +kernel

private theorem row_block_168 : RowBlock 168 := by
  decide +kernel

private theorem row_block_169 : RowBlock 169 := by
  decide +kernel

private theorem row_block_170 : RowBlock 170 := by
  decide +kernel

private theorem row_block_171 : RowBlock 171 := by
  decide +kernel

private theorem row_block_172 : RowBlock 172 := by
  decide +kernel

private theorem row_block_173 : RowBlock 173 := by
  decide +kernel

private theorem row_block_174 : RowBlock 174 := by
  decide +kernel

private theorem row_block_175 : RowBlock 175 := by
  decide +kernel

private theorem row_block_176 : RowBlock 176 := by
  decide +kernel

private theorem row_block_177 : RowBlock 177 := by
  decide +kernel

private theorem row_block_178 : RowBlock 178 := by
  decide +kernel

private theorem row_block_179 : RowBlock 179 := by
  decide +kernel

private theorem row_block_180 : RowBlock 180 := by
  decide +kernel

private theorem row_block_181 : RowBlock 181 := by
  decide +kernel

private theorem row_block_182 : RowBlock 182 := by
  decide +kernel

private theorem row_block_183 : RowBlock 183 := by
  decide +kernel

private theorem row_block_184 : RowBlock 184 := by
  decide +kernel

private theorem row_block_185 : RowBlock 185 := by
  decide +kernel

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

private theorem seed_block_000 : SeedBlock 0 := by
  decide +kernel

private theorem seed_block_001 : SeedBlock 1 := by
  decide +kernel

private theorem seed_block_002 : SeedBlock 2 := by
  decide +kernel

private theorem seed_block_003 : SeedBlock 3 := by
  decide +kernel

private theorem seed_block_004 : SeedBlock 4 := by
  decide +kernel

private theorem seed_block_005 : SeedBlock 5 := by
  decide +kernel

private theorem seed_block_006 : SeedBlock 6 := by
  decide +kernel

private theorem seed_block_007 : SeedBlock 7 := by
  decide +kernel

private theorem seed_block_008 : SeedBlock 8 := by
  decide +kernel

private theorem seed_block_009 : SeedBlock 9 := by
  decide +kernel

private theorem seed_block_010 : SeedBlock 10 := by
  decide +kernel

private theorem seed_block_011 : SeedBlock 11 := by
  decide +kernel

private theorem seed_block_012 : SeedBlock 12 := by
  decide +kernel

private theorem seed_block_013 : SeedBlock 13 := by
  decide +kernel

private theorem seed_block_014 : SeedBlock 14 := by
  decide +kernel

private theorem seed_block_015 : SeedBlock 15 := by
  decide +kernel

private theorem seed_block_016 : SeedBlock 16 := by
  decide +kernel

private theorem seed_block_017 : SeedBlock 17 := by
  decide +kernel

private theorem seed_block_018 : SeedBlock 18 := by
  decide +kernel

private theorem seed_block_019 : SeedBlock 19 := by
  decide +kernel

private theorem seed_block_020 : SeedBlock 20 := by
  decide +kernel

private theorem seed_block_021 : SeedBlock 21 := by
  decide +kernel

private theorem seed_block_022 : SeedBlock 22 := by
  decide +kernel

private theorem seed_block_023 : SeedBlock 23 := by
  decide +kernel

private theorem seed_block_024 : SeedBlock 24 := by
  decide +kernel

private theorem seed_block_025 : SeedBlock 25 := by
  decide +kernel

private theorem seed_block_026 : SeedBlock 26 := by
  decide +kernel

private theorem seed_block_027 : SeedBlock 27 := by
  decide +kernel

private theorem seed_block_028 : SeedBlock 28 := by
  decide +kernel

private theorem seed_block_029 : SeedBlock 29 := by
  decide +kernel

private theorem seed_block_030 : SeedBlock 30 := by
  decide +kernel

private theorem seed_block_031 : SeedBlock 31 := by
  decide +kernel

private theorem seed_block_032 : SeedBlock 32 := by
  decide +kernel

private theorem seed_block_033 : SeedBlock 33 := by
  decide +kernel

private theorem seed_block_034 : SeedBlock 34 := by
  decide +kernel

private theorem seed_block_035 : SeedBlock 35 := by
  decide +kernel

private theorem seed_block_036 : SeedBlock 36 := by
  decide +kernel

private theorem seed_block_037 : SeedBlock 37 := by
  decide +kernel

private theorem seed_block_038 : SeedBlock 38 := by
  decide +kernel

private theorem seed_block_039 : SeedBlock 39 := by
  decide +kernel

private theorem seed_block_040 : SeedBlock 40 := by
  decide +kernel

private theorem seed_block_041 : SeedBlock 41 := by
  decide +kernel

private theorem seed_block_042 : SeedBlock 42 := by
  decide +kernel

private theorem seed_block_043 : SeedBlock 43 := by
  decide +kernel

private theorem seed_block_044 : SeedBlock 44 := by
  decide +kernel

private theorem seed_block_045 : SeedBlock 45 := by
  decide +kernel

private theorem seed_block_046 : SeedBlock 46 := by
  decide +kernel

private theorem seed_block_047 : SeedBlock 47 := by
  decide +kernel

private theorem seed_block_048 : SeedBlock 48 := by
  decide +kernel

private theorem seed_block_049 : SeedBlock 49 := by
  decide +kernel

private theorem seed_block_050 : SeedBlock 50 := by
  decide +kernel

private theorem seed_block_051 : SeedBlock 51 := by
  decide +kernel

private theorem seed_block_052 : SeedBlock 52 := by
  decide +kernel

private theorem seed_block_053 : SeedBlock 53 := by
  decide +kernel

private theorem seed_block_054 : SeedBlock 54 := by
  decide +kernel

private theorem seed_block_055 : SeedBlock 55 := by
  decide +kernel

private theorem seed_block_056 : SeedBlock 56 := by
  decide +kernel

private theorem seed_block_057 : SeedBlock 57 := by
  decide +kernel

private theorem seed_block_058 : SeedBlock 58 := by
  decide +kernel

private theorem seed_block_059 : SeedBlock 59 := by
  decide +kernel

private theorem seed_block_060 : SeedBlock 60 := by
  decide +kernel

private theorem seed_block_061 : SeedBlock 61 := by
  decide +kernel

private theorem seed_block_062 : SeedBlock 62 := by
  decide +kernel

private theorem seed_block_063 : SeedBlock 63 := by
  decide +kernel

private theorem seed_block_064 : SeedBlock 64 := by
  decide +kernel

private theorem seed_block_065 : SeedBlock 65 := by
  decide +kernel

private theorem seed_block_066 : SeedBlock 66 := by
  decide +kernel

private theorem seed_block_067 : SeedBlock 67 := by
  decide +kernel

private theorem seed_block_068 : SeedBlock 68 := by
  decide +kernel

private theorem seed_block_069 : SeedBlock 69 := by
  decide +kernel

private theorem seed_block_070 : SeedBlock 70 := by
  decide +kernel

private theorem seed_block_071 : SeedBlock 71 := by
  decide +kernel

private theorem seed_block_072 : SeedBlock 72 := by
  decide +kernel

private theorem seed_block_073 : SeedBlock 73 := by
  decide +kernel

private theorem seed_block_074 : SeedBlock 74 := by
  decide +kernel

private theorem seed_block_075 : SeedBlock 75 := by
  decide +kernel

private theorem seed_block_076 : SeedBlock 76 := by
  decide +kernel

private theorem seed_block_077 : SeedBlock 77 := by
  decide +kernel

private theorem seed_block_078 : SeedBlock 78 := by
  decide +kernel

private theorem seed_block_079 : SeedBlock 79 := by
  decide +kernel

private theorem seed_block_080 : SeedBlock 80 := by
  decide +kernel

private theorem seed_block_081 : SeedBlock 81 := by
  decide +kernel

private theorem seed_block_082 : SeedBlock 82 := by
  decide +kernel

private theorem seed_block_083 : SeedBlock 83 := by
  decide +kernel

private theorem seed_block_084 : SeedBlock 84 := by
  decide +kernel

private theorem seed_block_085 : SeedBlock 85 := by
  decide +kernel

private theorem seed_block_086 : SeedBlock 86 := by
  decide +kernel

private theorem seed_block_087 : SeedBlock 87 := by
  decide +kernel

private theorem seed_block_088 : SeedBlock 88 := by
  decide +kernel

private theorem seed_block_089 : SeedBlock 89 := by
  decide +kernel

private theorem seed_block_090 : SeedBlock 90 := by
  decide +kernel

private theorem seed_block_091 : SeedBlock 91 := by
  decide +kernel

private theorem seed_block_092 : SeedBlock 92 := by
  decide +kernel

private theorem seed_block_093 : SeedBlock 93 := by
  decide +kernel

private theorem seed_block_094 : SeedBlock 94 := by
  decide +kernel

private theorem seed_block_095 : SeedBlock 95 := by
  decide +kernel

private theorem seed_block_096 : SeedBlock 96 := by
  decide +kernel

private theorem seed_block_097 : SeedBlock 97 := by
  decide +kernel

private theorem seed_block_098 : SeedBlock 98 := by
  decide +kernel

private theorem seed_block_099 : SeedBlock 99 := by
  decide +kernel

private theorem seed_block_100 : SeedBlock 100 := by
  decide +kernel

private theorem seed_block_101 : SeedBlock 101 := by
  decide +kernel

private theorem seed_block_102 : SeedBlock 102 := by
  decide +kernel

private theorem seed_block_103 : SeedBlock 103 := by
  decide +kernel

private theorem seed_block_104 : SeedBlock 104 := by
  decide +kernel

private theorem seed_block_105 : SeedBlock 105 := by
  decide +kernel

private theorem seed_block_106 : SeedBlock 106 := by
  decide +kernel

private theorem seed_block_107 : SeedBlock 107 := by
  decide +kernel

private theorem seed_block_108 : SeedBlock 108 := by
  decide +kernel

private theorem seed_block_109 : SeedBlock 109 := by
  decide +kernel

private theorem seed_block_110 : SeedBlock 110 := by
  decide +kernel

private theorem seed_block_111 : SeedBlock 111 := by
  decide +kernel

private theorem seed_block_112 : SeedBlock 112 := by
  decide +kernel

private theorem seed_block_113 : SeedBlock 113 := by
  decide +kernel

private theorem seed_block_114 : SeedBlock 114 := by
  decide +kernel

private theorem seed_block_115 : SeedBlock 115 := by
  decide +kernel

private theorem seed_block_116 : SeedBlock 116 := by
  decide +kernel

private theorem seed_block_117 : SeedBlock 117 := by
  decide +kernel

private theorem seed_block_118 : SeedBlock 118 := by
  decide +kernel

private theorem seed_block_119 : SeedBlock 119 := by
  decide +kernel

private theorem seed_block_120 : SeedBlock 120 := by
  decide +kernel

private theorem seed_block_121 : SeedBlock 121 := by
  decide +kernel

private theorem seed_block_122 : SeedBlock 122 := by
  decide +kernel

private theorem seed_block_123 : SeedBlock 123 := by
  decide +kernel

private theorem seed_block_124 : SeedBlock 124 := by
  decide +kernel

private theorem seed_block_125 : SeedBlock 125 := by
  decide +kernel

private theorem seed_block_126 : SeedBlock 126 := by
  decide +kernel

private theorem seed_block_127 : SeedBlock 127 := by
  decide +kernel

private theorem seed_block_128 : SeedBlock 128 := by
  decide +kernel

private theorem seed_block_129 : SeedBlock 129 := by
  decide +kernel

private theorem seed_block_130 : SeedBlock 130 := by
  decide +kernel

private theorem seed_block_131 : SeedBlock 131 := by
  decide +kernel

private theorem seed_block_132 : SeedBlock 132 := by
  decide +kernel

private theorem seed_block_133 : SeedBlock 133 := by
  decide +kernel

private theorem seed_block_134 : SeedBlock 134 := by
  decide +kernel

private theorem seed_block_135 : SeedBlock 135 := by
  decide +kernel

private theorem seed_block_136 : SeedBlock 136 := by
  decide +kernel

private theorem seed_block_137 : SeedBlock 137 := by
  decide +kernel

private theorem seed_block_138 : SeedBlock 138 := by
  decide +kernel

private theorem seed_block_139 : SeedBlock 139 := by
  decide +kernel

private theorem seed_block_140 : SeedBlock 140 := by
  decide +kernel

private theorem seed_block_141 : SeedBlock 141 := by
  decide +kernel

private theorem seed_block_142 : SeedBlock 142 := by
  decide +kernel

private theorem seed_block_143 : SeedBlock 143 := by
  decide +kernel

private theorem seed_block_144 : SeedBlock 144 := by
  decide +kernel

private theorem seed_block_145 : SeedBlock 145 := by
  decide +kernel

private theorem seed_block_146 : SeedBlock 146 := by
  decide +kernel

private theorem seed_block_147 : SeedBlock 147 := by
  decide +kernel

private theorem seed_block_148 : SeedBlock 148 := by
  decide +kernel

private theorem seed_block_149 : SeedBlock 149 := by
  decide +kernel

private theorem seed_block_150 : SeedBlock 150 := by
  decide +kernel

private theorem seed_block_151 : SeedBlock 151 := by
  decide +kernel

private theorem seed_block_152 : SeedBlock 152 := by
  decide +kernel

private theorem seed_block_153 : SeedBlock 153 := by
  decide +kernel

private theorem seed_block_154 : SeedBlock 154 := by
  decide +kernel

private theorem seed_block_155 : SeedBlock 155 := by
  decide +kernel

private theorem seed_block_156 : SeedBlock 156 := by
  decide +kernel

private theorem seed_block_157 : SeedBlock 157 := by
  decide +kernel

private theorem seed_block_158 : SeedBlock 158 := by
  decide +kernel

private theorem seed_block_159 : SeedBlock 159 := by
  decide +kernel

private theorem seed_block_160 : SeedBlock 160 := by
  decide +kernel

private theorem seed_block_161 : SeedBlock 161 := by
  decide +kernel

private theorem seed_block_162 : SeedBlock 162 := by
  decide +kernel

private theorem seed_block_163 : SeedBlock 163 := by
  decide +kernel

private theorem seed_block_164 : SeedBlock 164 := by
  decide +kernel

private theorem seed_block_165 : SeedBlock 165 := by
  decide +kernel

private theorem seed_block_166 : SeedBlock 166 := by
  decide +kernel

private theorem seed_block_167 : SeedBlock 167 := by
  decide +kernel

private theorem seed_block_168 : SeedBlock 168 := by
  decide +kernel

private theorem seed_block_169 : SeedBlock 169 := by
  decide +kernel

private theorem seed_block_170 : SeedBlock 170 := by
  decide +kernel

private theorem seed_block_171 : SeedBlock 171 := by
  decide +kernel

private theorem seed_block_172 : SeedBlock 172 := by
  decide +kernel

private theorem seed_block_173 : SeedBlock 173 := by
  decide +kernel

private theorem seed_block_174 : SeedBlock 174 := by
  decide +kernel

private theorem seed_block_175 : SeedBlock 175 := by
  decide +kernel

private theorem seed_block_176 : SeedBlock 176 := by
  decide +kernel

private theorem seed_block_177 : SeedBlock 177 := by
  decide +kernel

private theorem seed_block_178 : SeedBlock 178 := by
  decide +kernel

private theorem seed_block_179 : SeedBlock 179 := by
  decide +kernel

private theorem seed_block_180 : SeedBlock 180 := by
  decide +kernel

private theorem seed_block_181 : SeedBlock 181 := by
  decide +kernel

private theorem seed_block_182 : SeedBlock 182 := by
  decide +kernel

private theorem seed_block_183 : SeedBlock 183 := by
  decide +kernel

private theorem seed_block_184 : SeedBlock 184 := by
  decide +kernel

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

#print axioms data_shape
#print axioms core_rows_exact
#print axioms observations_encoded
#print axioms rows_certified
#print axioms canonical_seeds
#print axioms certificate
#print axioms successor_complete

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage
