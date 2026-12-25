import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Alphabet
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentHistories
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentOutgoing
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductPayload
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductOutgoing
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.CanonicalSeeds

/-! Exact source split of original e38160f7. No data values or closed proof bodies were regenerated. Native acceptance remains pending. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def row (i : BaseId) : Boundary :=
  boundaryData.getD i.val
    ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩

def rowVertex (r : Boundary) : StationaryTripleProjection.Vertex :=
  ⟨r.w.val,r.z.val,r.x.val,r.b.val⟩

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

instance : Decidable DataShape := by
  unfold DataShape
  infer_instance

def CoreBinding (i : BaseId) : Prop :=
  originalIdData.getD i.val 0=StationaryTripleRankData.coreId i ∧
  StationaryGraphCertificate.encode (row i).phase (rowVertex (row i))=
    originalIdData.getD i.val 0
instance (i : BaseId) : Decidable (CoreBinding i) := by
  unfold CoreBinding
  infer_instance
def CoreAt (n : Nat) : Prop :=
  if h : n<159 then CoreBinding ⟨n,h⟩ else True
instance (n : Nat) : Decidable (CoreAt n) := by
  unfold CoreAt
  split <;> infer_instance
def CoreBlock (b : Nat) : Prop := ∀ i : Fin 16, CoreAt (16*b+i.val)
instance (b : Nat) : Decidable (CoreBlock b) := by
  unfold CoreBlock
  infer_instance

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

def RawRowCertificate (u : ProductId) : Prop :=
  RowCertificate (parentTable (parentData closedOldMonitor)) parentOutgoing observe
    (savedProduct closedOldMonitor) u

instance (u : ProductId) : Decidable (RawRowCertificate u) := by
  unfold RawRowCertificate
  infer_instance

def RawSeedCertificate (p : ParentId) : Prop :=
  (canonicalSeed p).val=p.val ∧
  (productPayload (canonicalSeed p)).1=p ∧
  (productPayload (canonicalSeed p)).2=
    seedAfter (parentTable (parentData closedOldMonitor)) observe p

instance (p : ParentId) : Decidable (RawSeedCertificate p) := by
  unfold RawSeedCertificate
  infer_instance

def RawRowAt (n : Nat) : Prop :=
  if h : n<2961 then RawRowCertificate ⟨n,h⟩ else True

instance (n : Nat) : Decidable (RawRowAt n) := by
  unfold RawRowAt
  split <;> infer_instance

def RawSeedAt (n : Nat) : Prop :=
  if h : n<2957 then RawSeedCertificate ⟨n,h⟩ else True

instance (n : Nat) : Decidable (RawSeedAt n) := by
  unfold RawSeedAt
  split <;> infer_instance

def RowBlock (b : Nat) : Prop := ∀ i : Fin 16, RawRowAt (16*b+i.val)
def SeedBlock (b : Nat) : Prop := ∀ i : Fin 16, RawSeedAt (16*b+i.val)

instance (b : Nat) : Decidable (RowBlock b) := by
  unfold RowBlock
  infer_instance
instance (b : Nat) : Decidable (SeedBlock b) := by
  unfold SeedBlock
  infer_instance


#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.CoreBlock
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RowBlock
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.SeedBlock

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage
