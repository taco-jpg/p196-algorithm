import P196.FiniteRankCertificate
import P196.FinitePrefixSuccessors
import P196.NeutralNineCap.EightBulkPrefixLift

/-! Exact successor coverage for a finite prefix domain. The raw cache and
frame cache are required to equal the original physical-prefix expressions.
A domain lookup is allowed false positives, but never omits its own decoded
states. This is sufficient because extra checked edges are harmless. -/
namespace NeutralNineCap.EightBulkFiniteCertificate

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open P196.FiniteRankCertificate P196.FinitePrefixSuccessors

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

structure Vertex where
  phase : Fin 304
  cells : List Nat
  bit : Nat
  deriving DecidableEq

def Edge (s t : Vertex) : Prop :=
  t.phase=EightBulkTwoColumnGraph.clock (s.phase.val+1) ∧
    EightBulkPrefixLift.Step s.phase s.cells t.cells s.bit

/-- The inverse check concerns every decoded candidate, not merely the
retained subset. The actual path cover is a separate consumer premise. -/
structure Domain (depth : Nat) where
  count : Nat
  vertex : Fin count → Vertex
  lookup : Vertex → Option (Fin count)
  inverse : ∀ i, lookup (vertex i)=some i
  shape : ∀ i, (vertex i).cells.length=depth ∧
    bounded (vertex i).cells ∧ (vertex i).bit≤1

/-- Target geometry is independent of the sixteen source-normalization
classes. No cached or native value is trusted without these equalities. -/
structure ExactCache {depth : Nat} (D : Domain depth) where
  raw : Fin D.count → List Nat
  known : Fin 304 → List Nat
  crop : Fin 304 → Nat
  raw_eq : ∀ i, raw i=prefixFrame (rightFrameAt (D.vertex i).phase.val)
    (word (D.vertex i).phase.val++(D.vertex i).cells) (D.vertex i).bit
  known_eq : ∀ t, known t=(rightFrameAt t.val).targetLeft++
    word (EightBulkRotation.next t.val)
  crop_eq : ∀ t, crop t=(rightFrameAt t.val).targetLeft.length
  crop_bound : ∀ t, crop t≤1

def candidateSuccessors {depth : Nat} (D : Domain depth) (F : ExactCache D)
    (i : Fin D.count) : List (Fin D.count) :=
  (P196.FinitePrefixSuccessors.successors
    (F.known (D.vertex i).phase) (F.raw i) (F.crop (D.vertex i).phase)).filterMap
    (fun q => D.lookup
      ⟨EightBulkTwoColumnGraph.clock ((D.vertex i).phase.val+1),q.1,q.2⟩)

/-- Every actual relation edge between decoded vertices appears in the
complete finite successor list, including the true moving crop and either
next-row inlet. No quadratic pair enumeration or SCC premise is needed. -/
theorem successors_complete {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D) (i j : Fin D.count)
    (h : Edge (D.vertex i) (D.vertex j)) :
    j∈candidateSuccessors D F i := by
  have hknown : (F.known (D.vertex i).phase).length=
      8+F.crop (D.vertex i).phase := by
    rw [F.known_eq,List.length_append,existingPrefixWordLength,
      F.crop_eq]
    omega
  have heq : F.raw i=(F.known (D.vertex i).phase++(D.vertex j).cells).take
      (8+depth) := by
    rw [F.raw_eq,F.known_eq]
    have hs := h.2
    simpa only [EightBulkPrefixLift.Step,(D.shape i).1] using hs
  have hm := P196.FinitePrefixSuccessors.target_mem_successors 8 depth
    (F.crop (D.vertex i).phase) (F.known (D.vertex i).phase) (F.raw i)
    (D.vertex j).cells (D.vertex j).bit hdepth (F.crop_bound _) hknown
    (D.shape j).1 (D.shape j).2.1 (D.shape j).2.2 heq
  unfold candidateSuccessors
  apply List.mem_filterMap.mpr
  refine ⟨((D.vertex j).cells,(D.vertex j).bit),hm,?_⟩
  have hv : (⟨EightBulkTwoColumnGraph.clock ((D.vertex i).phase.val+1),
      (D.vertex j).cells,(D.vertex j).bit⟩ : Vertex)=D.vertex j := by
    rw [←h.1]
  change D.lookup _=some j
  rw [hv]
  exact D.inverse j

/-- Assemble a rank consumer only after every complete successor check
has been supplied as a Lean proof. -/
def checkedGraph {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (checks : ∀ i, (candidateSuccessors D F i).all (edgeCheck rank out i)=true) :
    CheckedGraph Vertex Edge where
  count := D.count
  vertex := D.vertex
  successors := candidateSuccessors D F
  rank := rank
  out := out
  complete := successors_complete hdepth D F
  checked := checks

#print axioms successors_complete

end NeutralNineCap.EightBulkFiniteCertificate
