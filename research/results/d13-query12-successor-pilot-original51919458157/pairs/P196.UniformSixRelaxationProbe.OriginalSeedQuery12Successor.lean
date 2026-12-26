import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Definitions
import P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate
import P196.UniformSixRelaxationProbe.FiniteLinkedMaskProjection
import P196.UniformSixRelaxationProbe.FiniteElevenNinthMaskProjection

/-! Concrete Query12 parent successor contract on the original saved-six
arrows. The 2957 -> 2911 projection and the complete finite row witnesses
must be supplied by a new certificate from immutable saved data.
No retained-query execution, reset at intermediate nodes, or support search
is performed here. Both dedicated identity-filter layers and the additional six-row filter
inside the ninth-state product remain explicit. -/
namespace UniformSixRelaxationProbe.OriginalSeedQuery12Successor

open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage
open OriginalSeedQuery12Tuple
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev Original := OriginalSeedQuery12History.OriginalId
abbrev Parent := SavedQuery13ProductCoverage.ParentId

def edgePorts (s t : Original) (k : Column) : SixPorts :=
  portsSix (SavedFourHistoryTables.D.seed s).word
    (SavedFourHistoryTables.D.seed t).word.e k

def SixteenHit (p : SixPorts) : Prop :=
  p.a0=11 ∧ p.a1=8 ∧ p.a2=17 ∧ p.a3=16 ∧ p.a4=14 ∧
  p.a5=9 ∧ p.l0=0 ∧ p.l1=1 ∧ p.l2=0 ∧ p.l3=1 ∧ p.l4=0

def ElevenHit (p : SixPorts) : Prop :=
  p.a0=11 ∧ p.a1=8 ∧ p.a2=17 ∧ p.a3=12 ∧ p.a4=5 ∧
  p.a5=9 ∧ p.l0=0 ∧ p.l1=1 ∧ p.l2=0 ∧ p.l3=0 ∧ p.l4=1

def LinkedOK (p : SixPorts) : Prop :=
  SharedPredecessorSixLinked.Supported p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4

def EvenStart (s : Original) : Prop :=
  (phase (SavedFourHistoryTables.D.seed s).word.a).val%2=0

def ElevenClear (s t : Original) : Prop :=
  EvenStart s → ∀ k : Column, ¬ ElevenHit (edgePorts s t k)

def SixteenClear (s t : Original) : Prop :=
  EvenStart s → ∀ k : Column, ¬ SixteenHit (edgePorts s t k)

def LinkedClear (s t : Original) : Prop :=
  EvenStart s → ∀ k : Column, LinkedOK (edgePorts s t k)

def incoming (t : Original) : FiniteInheritedEightAdmission.Observation :=
  SavedQuery13ProductCoverage.observe (SavedFourHistoryTables.D.seed t).word.e

def RowComplete (project : Parent → Original) (p : Parent) : Prop :=
  ∀ t : Original, t ∈ SavedSixSuccessorTables.S.outgoing (project p) →
    ElevenClear (project p) t → SixteenClear (project p) t → LinkedClear (project p) t →
    FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t) →
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      project v=t ∧
      parentState v=FiniteInheritedEightAdmission.step (parentState p) (incoming t)

/-- The finite certificate may classify each ORIGINAL outgoing arrow without
performing an existential support decision. A linked rejection must carry
a proof of the exact recorded unsupported tuple, not merely its old mask. -/
def EdgeDisposition (project : Parent → Original) (p : Parent) (t : Original) : Prop :=
  (∃ k : Column, EvenStart (project p) ∧ ElevenHit (edgePorts (project p) t k)) ∨
  (∃ k : Column, EvenStart (project p) ∧ SixteenHit (edgePorts (project p) t k)) ∨
  (∃ k : Column, EvenStart (project p) ∧ ¬ LinkedOK (edgePorts (project p) t k)) ∨
  (¬ FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t)) ∨
  (∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
    project v=t ∧
    parentState v=FiniteInheritedEightAdmission.step (parentState p) (incoming t))

theorem row_complete_of_dispositions (project : Parent → Original) (p : Parent)
    (cases : ∀ t : Original, t ∈ SavedSixSuccessorTables.S.outgoing (project p) →
      EdgeDisposition project p t) : RowComplete project p := by
  intro t ht h11 h16 hlink ha
  rcases cases t ht with hbad | hbad | hbad | hbad | hgood
  · obtain ⟨k,he,hh⟩ := hbad
    exact False.elim (h11 he k hh)
  · obtain ⟨k,he,hh⟩ := hbad
    exact False.elim (h16 he k hh)
  · obtain ⟨k,he,hh⟩ := hbad
    exact False.elim (hh (hlink he k))
  · exact False.elim (hbad ha)
  · exact hgood

/-- All retained parents, including the noncanonical transient copies,
must have a named original seed. History equality is not a projection
identity between unrelated seed IDs with equal visible words. -/
structure Certificate (project : Parent → Original) : Prop where
  canonical : ∀ u : Original, project (OriginalSeedQuery12History.parent u)=u
  history : ∀ p : Parent, SavedQuery13ProductCoverage.parentHistory p=
    (SavedFourHistoryTables.D.seed (project p)).word.at
  rows : ∀ p : Parent, RowComplete project p

/-- A certificate for the actual original IDs supplies a recorded Query12
successor with the SAME target seed, entire shifted history, and all eight
encoded after-states. No hidden new witness or period is inferred. -/
theorem exact_parent_successor (project : Parent → Original)
    (C : Certificate project) (p : Parent) (t : Original)
    (harr : t ∈ SavedSixSuccessorTables.S.outgoing (project p))
    (h11 : ElevenClear (project p) t)
    (h16 : SixteenClear (project p) t)
    (hlink : LinkedClear (project p) t)
    (hallow : FiniteInheritedEightEncoding.Allowed (parentMonitor p) (incoming t)) :
    ∃ v : Parent, v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      project v=t ∧
      SavedQuery13ProductCoverage.parentHistory v=(SavedFourHistoryTables.D.seed t).word.at ∧
      parentMonitor v=FiniteInheritedEightEncoding.delta (parentMonitor p) (incoming t) := by
  have ha : FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t) := by
    simpa only [FiniteInheritedEightEncoding.Allowed,parentMonitor,
      FiniteInheritedEightEncoding.decode_encode] using hallow
  obtain ⟨v,hv,hproject,hstep⟩ := C.rows p t harr h11 h16 hlink ha
  refine ⟨v,hv,hproject,?_,?_⟩
  · rw [C.history v,hproject]
  · simp only [parentMonitor,FiniteInheritedEightEncoding.delta,
      FiniteInheritedEightEncoding.decode_encode,hstep]

#print axioms row_complete_of_dispositions
#print axioms exact_parent_successor
end UniformSixRelaxationProbe.OriginalSeedQuery12Successor
