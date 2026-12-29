import HCParityMaskConsumer
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {K N L E P Q : Nat}

structure PhaseArc (L : Nat) where
  src : Fin L
  dst : Fin L
  q : Nat
  o : Nat

instance [NeZero L] : Inhabited (PhaseArc L) := ⟨⟨0,0,0,0⟩⟩

structure PhaseArcTable (R : DFA K) (S : DFA N) (L : Nat) (A : Type) where
  node : Fin L → MixedNode K N
  arc : A → PhaseArc L
  valid : A → Bool
  sound : ∀ e, valid e=true → MixedArc R S (node (arc e).src) (node (arc e).dst) (arc e).q (arc e).o

abbrev PhasePoint (L : Nat) := Fin L × Fin 2

def PhaseArrow {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a b : PhasePoint L) (e : A) : Prop :=
  G.valid e=true ∧ (G.arc e).src=a.1 ∧ (G.arc e).dst=b.1 ∧ b.2=gapFlip a.2

def PhaseCycle {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a : PhasePoint L) (e f : A) : Prop :=
  G.valid e=true ∧ G.valid f=true ∧ (G.arc e).src=a.1 ∧
  (G.arc e).dst=(G.arc f).src ∧ (G.arc f).dst=a.1

def PhaseReach {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a : PhasePoint L) : Prop :=
  ∃ xs ys, parityOf xs.length=a.2 ∧ MixedTrace R S (G.node a.1) xs ys

theorem phase_arrow_reach {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a b : PhasePoint L) (e : A)
    (he : PhaseArrow G a b e) (hr : PhaseReach G a) : PhaseReach G b := by
  obtain ⟨hv,hs,ht,hp⟩ := he
  obtain ⟨xs,ys,hpar,htr⟩ := hr
  have h := G.sound e hv
  rw [hs,ht] at h
  refine ⟨xs++[(G.arc e).q],ys++[(G.arc e).o],?_,mixed_trace_more R S htr h⟩
  apply Fin.ext
  rw [hp,gap_flip_val,←hpar]
  change (xs++[(G.arc e).q]).length%2=(xs.length%2+1)%2
  simp only [List.length_append,List.length_singleton]
  omega

theorem phase_arrow_dense {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a b : PhasePoint L) (e : A)
    (he : PhaseArrow G a b e) (hd : MixedParityDense R S (G.node a.1) a.2) :
    MixedParityDense R S (G.node b.1) b.2 := by
  obtain ⟨hv,hs,ht,hp⟩ := he
  have h := G.sound e hv
  rw [hs,ht] at h
  rw [hp]
  exact mixed_dense_more R S _ _ a.2 _ _ h hd

theorem phase_cycle_dense {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (a : PhasePoint L) (e f : A)
    (he : PhaseCycle G a e f) (hr : PhaseReach G a) :
    MixedParityDense R S (G.node a.1) a.2 := by
  obtain ⟨hve,hvf,hs,ht,hu⟩ := he
  obtain ⟨xs,ys,hpar,htr⟩ := hr
  have he' := G.sound e hve
  have hf' := G.sound f hvf
  rw [hs] at he'
  rw [←ht,hu] at hf'
  exact mixed_two_cycle_dense R S _ _ xs ys a.2 (congrArg Fin.val hpar) htr _ _ _ _ he' hf'

/-- All data are indexed. Nodes can refer directly to the previously
    certified graph; the parity metadata only checks endpoint identity,
    arc validity, and a strict predecessor index. -/
structure PhaseReachCert {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (P : Nat) where
  point : Fin P → PhasePoint L
  parent : Fin P → Fin P × A
  gate : ∀ i,
    (G.node (point i).1=mixedOrigin R S ∧ (point i).2=0) ∨
    ((parent i).1.val<i.val ∧ PhaseArrow G (point (parent i).1) (point i) (parent i).2)

theorem phase_reach_checked {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (C : PhaseReachCert G P) (i : Fin P) :
    PhaseReach G (C.point i) := by
  have H : ∀ n : Nat, ∀ i : Fin P, i.val=n → PhaseReach G (C.point i) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      rcases C.gate i with ⟨ho,hp⟩|⟨hlt,he⟩
      · refine ⟨[],[],?_ ,?_⟩
        · rw [hp]; rfl
        · rw [ho]; exact mixed_trace_start R S
      · have hh := ih (C.parent i).1.val (by omega) (C.parent i).1 rfl
        exact phase_arrow_reach G _ _ _ he hh
  exact H i.val i rfl

structure PhaseDenseCert {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (C : PhaseReachCert G P) (Q : Nat) where
  point : Fin Q → PhasePoint L
  anchor : Fin Q → Fin P × A × A
  parent : Fin Q → Fin Q × A
  gate : ∀ i,
    (C.point (anchor i).1=point i ∧ PhaseCycle G (point i) (anchor i).2.1 (anchor i).2.2) ∨
    ((parent i).1.val<i.val ∧ PhaseArrow G (point (parent i).1) (point i) (parent i).2)

theorem phase_dense_checked {R : DFA K} {S : DFA N} {A : Type}
    (G : PhaseArcTable R S L A) (C : PhaseReachCert G P)
    (D : PhaseDenseCert G C Q) (i : Fin Q) :
    MixedParityDense R S (G.node (D.point i).1) (D.point i).2 := by
  have H : ∀ n : Nat, ∀ i : Fin Q, i.val=n →
      MixedParityDense R S (G.node (D.point i).1) (D.point i).2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      rcases D.gate i with ⟨ha,he⟩|⟨hlt,he⟩
      · have hr := phase_reach_checked G C (D.anchor i).1
        rw [ha] at hr
        exact phase_cycle_dense G _ _ _ he hr
      · have hd := ih (D.parent i).1.val (by omega) (D.parent i).1 rfl
        exact phase_arrow_dense G _ _ _ he hd
  exact H i.val i rfl

/-- Old selected node identifiers are preserved exactly. A new vertex
    is appended only if absent from the old checked graph. -/
def phaseOldLift (i : Fin L) : Fin (L+P) := ⟨i.val,by have := i.isLt; omega⟩
def phaseNewLift (i : Fin P) : Fin (L+P) := ⟨L+i.val,by have := i.isLt; omega⟩
def phaseNodeExtend {R : DFA K} {S : DFA N}
    (C : MixedGraphCert R S L) (new : Fin P → MixedNode K N) (i : Fin (L+P)) : MixedNode K N :=
  if h : i.val<L then C.node ⟨i.val,h⟩ else new ⟨i.val-L,by have := i.isLt; omega⟩

theorem phase_node_old {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin P → MixedNode K N) (i : Fin L) :
    phaseNodeExtend C new (phaseOldLift (P:=P) i)=C.node i := by
  simp [phaseNodeExtend,phaseOldLift,i.isLt]

theorem phase_node_new {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin P → MixedNode K N) (i : Fin P) :
    phaseNodeExtend C new (phaseNewLift (L:=L) i)=new i := by
  unfold phaseNodeExtend phaseNewLift
  simp only [Fin.val_mk]
  rw [dif_neg (by omega)]
  congr
  omega

inductive ReuseArcRef (L E : Nat) where
  | oldReach : Fin L → ReuseArcRef L E
  | oldPred : Fin L → ReuseArcRef L E
  | newArc : Fin E → ReuseArcRef L E

instance [NeZero L] : Inhabited (ReuseArcRef L E) := ⟨.oldReach 0⟩

/-- Reused old reach/marked-predecessor arcs use their exact original
    labels and original proof. Only new arcs need a computational gate. -/
def phaseReuseArc {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (new : Fin E → PhaseArc (L+P)) : ReuseArcRef L E → PhaseArc (L+P)
  | .oldReach i => ⟨phaseOldLift (C.parent i).1,phaseOldLift i,(C.parent i).2.1,(C.parent i).2.2⟩
  | .oldPred i => ⟨phaseOldLift (C.pred i).1,phaseOldLift i,(C.pred i).2.1,(C.pred i).2.2⟩
  | .newArc i => new i

def phaseReuseValid {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L) : ReuseArcRef L E → Bool
  | .oldReach i => decide (i.val≠0)
  | .oldPred i => C.mark i
  | .newArc _ => true

theorem phase_reuse_sound {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (newNode : Fin P → MixedNode K N) (newArc : Fin E → PhaseArc (L+P))
    (hnew : ∀ e, MixedArc R S (phaseNodeExtend C newNode (newArc e).src)
      (phaseNodeExtend C newNode (newArc e).dst) (newArc e).q (newArc e).o)
    (e : ReuseArcRef L E) (he : phaseReuseValid C e=true) :
    MixedArc R S (phaseNodeExtend C newNode (phaseReuseArc C newArc e).src)
      (phaseNodeExtend C newNode (phaseReuseArc C newArc e).dst)
      (phaseReuseArc C newArc e).q (phaseReuseArc C newArc e).o := by
  cases e with
  | oldReach i =>
    change decide (i.val≠0)=true at he
    have hn := of_decide_eq_true he
    rcases C.reach i with h0|⟨_,ha⟩
    · exact False.elim (hn h0)
    · simpa only [phaseReuseArc,phase_node_old] using ha
  | oldPred i =>
    have ha := (C.cofinal i he).2
    simpa only [phaseReuseArc,phase_node_old] using ha
  | newArc i => exact hnew i

def phaseReuseTable {R : DFA K} {S : DFA N} (C : MixedGraphCert R S L)
    (newNode : Fin P → MixedNode K N) (newArc : Fin E → PhaseArc (L+P))
    (hnew : ∀ e, MixedArc R S (phaseNodeExtend C newNode (newArc e).src)
      (phaseNodeExtend C newNode (newArc e).dst) (newArc e).q (newArc e).o) :
    PhaseArcTable R S (L+P) (ReuseArcRef L E) where
  node := phaseNodeExtend C newNode
  arc := phaseReuseArc C newArc
  valid := phaseReuseValid C
  sound := phase_reuse_sound C newNode newArc hnew

#print axioms phase_arrow_reach
#print axioms phase_arrow_dense
#print axioms phase_cycle_dense
#print axioms phase_reach_checked
#print axioms phase_dense_checked
#print axioms phase_node_old
#print axioms phase_node_new
#print axioms phase_reuse_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
