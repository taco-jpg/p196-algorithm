import HCParityPhaseCert
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {K N L E P Q U : Nat}

/-- Computable index metadata, independent of the new-arc soundness
    proof. Old arc endpoints/validity are read from existing certificate
    fields; no rechecking old Transition table. -/
def RawPhaseArrow {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (a b : PhasePoint (L+U))
    (e : ReuseArcRef L E) : Prop :=
  phaseReuseValid C e=true ∧ (phaseReuseArc C new e).src=a.1 ∧
    (phaseReuseArc C new e).dst=b.1 ∧ b.2=gapFlip a.2
instance rawPhaseArrowDec {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (a b : PhasePoint (L+U)) (e : ReuseArcRef L E) :
    Decidable (RawPhaseArrow C new a b e) := by unfold RawPhaseArrow; infer_instance

def RawPhaseCycle {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (a : PhasePoint (L+U))
    (e f : ReuseArcRef L E) : Prop :=
  phaseReuseValid C e=true ∧ phaseReuseValid C f=true ∧
  (phaseReuseArc C new e).src=a.1 ∧
  (phaseReuseArc C new e).dst=(phaseReuseArc C new f).src ∧
  (phaseReuseArc C new f).dst=a.1
instance rawPhaseCycleDec {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (a : PhasePoint (L+U)) (e f : ReuseArcRef L E) :
    Decidable (RawPhaseCycle C new a e f) := by unfold RawPhaseCycle; infer_instance

def RawReachGate {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (pt : Fin P → PhasePoint (L+U))
    (parent : Fin P → Fin P × ReuseArcRef L E) (i : Fin P) : Prop :=
  ((pt i).1.val=0 ∧ (pt i).2=0) ∨
  ((parent i).1.val<i.val ∧ RawPhaseArrow C new (pt (parent i).1) (pt i) (parent i).2)
instance rawReachGateDec {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (pt : Fin P → PhasePoint (L+U))
    (parent : Fin P → Fin P × ReuseArcRef L E) (i : Fin P) :
    Decidable (RawReachGate C new pt parent i) := by unfold RawReachGate; infer_instance

def RawDenseGate {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (rp : Fin P → PhasePoint (L+U))
    (pt : Fin Q → PhasePoint (L+U)) (anchor : Fin Q → Fin P × ReuseArcRef L E × ReuseArcRef L E)
    (parent : Fin Q → Fin Q × ReuseArcRef L E) (i : Fin Q) : Prop :=
  (rp (anchor i).1=pt i ∧ RawPhaseCycle C new (pt i) (anchor i).2.1 (anchor i).2.2) ∨
  ((parent i).1.val<i.val ∧ RawPhaseArrow C new (pt (parent i).1) (pt i) (parent i).2)
instance rawDenseGateDec {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+U)) (rp : Fin P → PhasePoint (L+U))
    (pt : Fin Q → PhasePoint (L+U)) (anchor : Fin Q → Fin P × ReuseArcRef L E × ReuseArcRef L E)
    (parent : Fin Q → Fin Q × ReuseArcRef L E) (i : Fin Q) :
    Decidable (RawDenseGate C new rp pt anchor parent i) := by unfold RawDenseGate; infer_instance

/-- Assemble the reach certificate only AFTER all new arc checks and
    the independent numeric metadata checks pass. -/
def phaseReachOfRaw {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (newNode : Fin U → MixedNode K N) (newArc : Fin E → PhaseArc (L+U))
    (hnew : ∀ e, MixedArc R S (phaseNodeExtend C newNode (newArc e).src)
      (phaseNodeExtend C newNode (newArc e).dst) (newArc e).q (newArc e).o)
    (pt : Fin P → PhasePoint (L+U)) (parent : Fin P → Fin P × ReuseArcRef L E)
    (hgate : ∀ i, RawReachGate C newArc pt parent i) :
    PhaseReachCert (phaseReuseTable C newNode newArc hnew) P where
  point := pt
  parent := parent
  gate i := by
    rcases hgate i with ⟨h0,hp⟩|h
    · apply Or.inl
      refine ⟨?_,hp⟩
      have he : (pt i).1=phaseOldLift (P:=U) (⟨0,C.pos⟩ : Fin L) := Fin.ext h0
      change phaseNodeExtend C newNode (pt i).1=mixedOrigin R S
      rw [he,phase_node_old]
      exact C.origin
    · exact Or.inr h

def phaseDenseOfRaw {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (newNode : Fin U → MixedNode K N) (newArc : Fin E → PhaseArc (L+U))
    (hnew : ∀ e, MixedArc R S (phaseNodeExtend C newNode (newArc e).src)
      (phaseNodeExtend C newNode (newArc e).dst) (newArc e).q (newArc e).o)
    (rp : Fin P → PhasePoint (L+U)) (rparent : Fin P → Fin P × ReuseArcRef L E)
    (hrgate : ∀ i, RawReachGate C newArc rp rparent i)
    (pt : Fin Q → PhasePoint (L+U)) (anchor : Fin Q → Fin P × ReuseArcRef L E × ReuseArcRef L E)
    (parent : Fin Q → Fin Q × ReuseArcRef L E)
    (hgate : ∀ i, RawDenseGate C newArc rp pt anchor parent i) :
    PhaseDenseCert (phaseReuseTable C newNode newArc hnew)
      (phaseReachOfRaw C newNode newArc hnew rp rparent hrgate) Q where
  point := pt
  anchor := anchor
  parent := parent
  gate i := hgate i

#print axioms phaseReachOfRaw
#print axioms phaseDenseOfRaw
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
