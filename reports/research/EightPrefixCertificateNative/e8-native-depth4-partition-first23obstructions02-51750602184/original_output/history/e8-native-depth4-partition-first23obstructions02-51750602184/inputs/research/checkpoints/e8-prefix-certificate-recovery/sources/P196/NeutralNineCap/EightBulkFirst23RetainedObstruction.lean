import P196.NeutralNineCap.EightBulkFirst23CanonicalObstruction

/-! A single retained-D3 obstruction, from exact original literal identities.
The new reductions identify one stored selector entry and one exterior inlet.
No graph, rank census, physical suffix, or altered clock is introduced.
The imported canonical-obstruction source remains unchanged. -/
namespace NeutralNineCap.EightBulkFirst23RetainedObstruction

open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkFirst23CanonicalObstruction
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def parent43 : Fin EightBulkDepthTwoProduction.retainedCount :=
  ⟨43,by decide⟩

def parent1117 : Fin EightBulkDepthTwoProduction.domain.count :=
  ⟨1117,by decide⟩

def retained448 : Fin RetainedTreeRecovered.Depth3.retainedCount :=
  ⟨448,by decide⟩

def child817 : Fin RetainedTreeRecovered.Depth3.candidateCount :=
  ⟨817,by decide⟩

/-- Exact original kept2 ordinal43 selects canonical parent1117. -/
theorem kept2_43_eq_1117 :
    EightBulkDepthTwoProduction.kept parent43=parent1117 := by
  decide +kernel

/-- This closed reduction uses only the exact original retained interval tree. -/
private theorem tree_kept448 :
    RetainedTreeRecovered.Depth3.kept retained448=child817 := by
  decide +kernel

/-- The SAME domain3 hI selector transports the exact literal tree. -/
theorem retained3_448_eq_817 (hI : D2Inverse) :
    kept3 hI retained448=child817 := by
  change RetainedTreeRecovered.Depth3.kept retained448=child817
  exact tree_kept448

/-- Canonical child817 is fiber0 over parent ordinal43, not a chosen tail. -/
theorem retained3_vertex448 (hI : D2Inverse) :
    (domain3 hI).vertex (kept3 hI retained448)=
      (⟨⟨1,by decide⟩,[10,7,9],1⟩ : Vertex) := by
  rw [retained3_448_eq_817 hI]
  change
    (⟨(EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept parent43)).phase,
      (EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept parent43)).cells++
        [fiberCell (bitFin EightBulkDepthTwoProduction.domain
          (EightBulkDepthTwoProduction.kept parent43)) ⟨0,by decide⟩],
      fiberBit (bitFin EightBulkDepthTwoProduction.domain
        (EightBulkDepthTwoProduction.kept parent43)) ⟨0,by decide⟩⟩ : Vertex)=_
  rw [kept2_43_eq_1117]
  rfl

/-- The original physical exterior frame, at the same phase1. -/
private theorem phase_one_exterior_inlet :
    (EightBulkRotation.rightFrameAt 1).highIn=0 := by
  decide +kernel

/-- The universal retained-D3 first23 premise fails for the SAME hI.
This is not a physical suffix realization or a returning-cap exclusion. -/
theorem retained_first23_impossible (hI : D2Inverse) :
    ¬ RetainedFirst23 hI := by
  intro hall
  have h := hall retained448
  rw [retained3_vertex448 hI] at h
  have he := h (by decide)
  change (9+1)/10=(EightBulkRotation.rightFrameAt 1).highIn at he
  rw [phase_one_exterior_inlet] at he
  omega

#print axioms kept2_43_eq_1117
#print axioms retained3_448_eq_817
#print axioms retained3_vertex448
#print axioms retained_first23_impossible
end NeutralNineCap.EightBulkFirst23RetainedObstruction
