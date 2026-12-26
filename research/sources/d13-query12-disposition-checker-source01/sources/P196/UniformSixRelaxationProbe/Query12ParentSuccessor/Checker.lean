import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Successor
import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Origin
import P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.All

/-! A finite, support-search-free checker for the concrete successor obligation.
The linked branch performs only literal membership matching against the381
already proved negative cases. Positive rows retain exact original target
IDs and the full simultaneous eight-component after-state. A checked list
must cover every actual original saved-six outgoing target. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor.Checker

open OriginalSeedQuery12Successor OriginalSeedQuery12Tuple
open SavedSixSuccessorCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev Column := Fin 3
abbrev project := UniformSixRelaxationProbe.Query12ParentSuccessor.origin
abbrev EightState := FiniteInheritedEightAdmission.State
abbrev Observation := FiniteInheritedEightAdmission.Observation

instance allowedDecidable (q : EightState) (x : Observation) :
    Decidable (FiniteInheritedEightAdmission.Allowed q x) := by
  unfold FiniteInheritedEightAdmission.Allowed
    FiniteInheritedEightAdmission.firstAllowed
    FiniteInheritedEightAdmission.secondAllowed
    FiniteInheritedEightAdmission.twelveAllowed
    FiniteInheritedEightAdmission.binaryAllowed
    FiniteInheritedEightAdmission.tripleAllowed
    FiniteInheritedEightAdmission.ninthAllowed
    FiniteInheritedEightAdmission.highAllowed
    FiniteThreeColumnCodec.packedMonitorOK
    FiniteSingletonPrefixCodec.monitorOK
    FiniteInheritedNinthMaskCodec.monitorOK
    FiniteInheritedNinthMaskCodec.terminal
    FiniteFourteenStateEightWordMonitor.packedMonitorOK
    FiniteFourteenStateEightWordMonitor.monitorOK
  infer_instance

def sixPorts (q : SharedPredecessorSixLinkedSearch.Ports) : SixPorts :=
  ⟨q.a0,q.a1,q.a2,q.a3,q.a4,q.a5,
    q.l0,q.l1,q.l2,q.l3,q.l4,q.h0,q.h1,q.h2,q.h3,q.h4⟩

/-- Matching sixteen stored integers does not evaluate existential support. -/
def linkedRejected (p : SixPorts) : Bool :=
  LinkedSixNegativeCertificates.rejectedCases.any
    (fun q => decide (sixPorts q.2=p))

theorem linked_rejected_sound (p : SixPorts) (h : linkedRejected p=true) :
    ¬ LinkedOK p := by
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  have heq : sixPorts q.2=p := of_decide_eq_true he
  intro hs
  apply LinkedSixNegativeCertificates.all_not_supported q hq
  change LinkedOK (sixPorts q.2)
  rw [heq]
  exact hs

inductive Disposition where
  | eleven (column : Column)
  | sixteen (column : Column)
  | linked (column : Column)
  | monitor
  | retained (target : Parent)

def EncodedAdvance (p : Parent) (t : Original) (v : Parent) : Prop :=
  FiniteInheritedEightEncoding.encode (parentState v)=
    FiniteInheritedEightEncoding.encode
      (FiniteInheritedEightAdmission.step (parentState p) (incoming t))

def Checked (p : Parent) (t : Original) : Disposition → Prop
  | .eleven k => EvenStart (project p) ∧ ElevenHit (edgePorts (project p) t k)
  | .sixteen k => EvenStart (project p) ∧ SixteenHit (edgePorts (project p) t k)
  | .linked k => EvenStart (project p) ∧ linkedRejected (edgePorts (project p) t k)=true
  | .monitor => ¬FiniteInheritedEightAdmission.Allowed (parentState p) (incoming t)
  | .retained v => v ∈ SavedQuery13ProductCoverage.parentOutgoing p ∧
      project v=t ∧ EncodedAdvance p t v

instance checkedDecidable (p : Parent) (t : Original) (r : Disposition) :
    Decidable (Checked p t r) := by
  cases r <;>
    dsimp only [Checked,EvenStart,ElevenHit,SixteenHit,EncodedAdvance] <;>
    infer_instance

theorem checked_disposition (p : Parent) (t : Original) (r : Disposition)
    (h : Checked p t r) : EdgeDisposition project p t := by
  cases r with
  | eleven k =>
    exact Or.inl ⟨k,h.1,h.2⟩
  | sixteen k =>
    exact Or.inr (Or.inl ⟨k,h.1,h.2⟩)
  | linked k =>
    exact Or.inr (Or.inr (Or.inl
      ⟨k,h.1,linked_rejected_sound (edgePorts (project p) t k) h.2⟩))
  | monitor =>
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | retained v =>
    rcases h with ⟨hv,hid,hstate⟩
    have hs : parentState v=
        FiniteInheritedEightAdmission.step (parentState p) (incoming t) := by
      have hd := congrArg FiniteInheritedEightEncoding.decode hstate
      simpa only [FiniteInheritedEightEncoding.decode_encode] using hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v,hv,hid,hs⟩)))

/-- Every ORIGINAL outgoing target needs a certified disposition. -/
def RowCheck (p : Parent) (entries : List (Original × Disposition)) : Prop :=
  (SavedSixSuccessorTables.S.outgoing (project p)).all (fun t =>
    entries.any (fun q => decide (q.1=t ∧ Checked p t q.2)))=true

instance rowCheckDecidable (p : Parent) (entries : List (Original × Disposition)) :
    Decidable (RowCheck p entries) := by
  unfold RowCheck
  infer_instance

theorem row_complete_of_check (p : Parent)
    (entries : List (Original × Disposition)) (h : RowCheck p entries) :
    RowComplete project p := by
  apply row_complete_of_dispositions project p
  intro t ht
  have he := List.all_eq_true.mp h t ht
  obtain ⟨q,_hq,hchecked⟩ := List.any_eq_true.mp he
  have hc : q.1=t ∧ Checked p t q.2 := of_decide_eq_true hchecked
  exact checked_disposition p t q.2 hc.2

theorem certificate_of_checked_rows
    (data : Parent → List (Original × Disposition))
    (h : ∀ p : Parent, RowCheck p (data p)) :
    OriginalSeedQuery12Successor.Certificate project := by
  exact ⟨UniformSixRelaxationProbe.Query12ParentSuccessor.origin_of_original,
    UniformSixRelaxationProbe.Query12ParentSuccessor.history_binding,
    fun p => row_complete_of_check p (data p) (h p)⟩

#print axioms linked_rejected_sound
#print axioms checked_disposition
#print axioms row_complete_of_check
#print axioms certificate_of_checked_rows
end UniformSixRelaxationProbe.Query12ParentSuccessor.Checker
