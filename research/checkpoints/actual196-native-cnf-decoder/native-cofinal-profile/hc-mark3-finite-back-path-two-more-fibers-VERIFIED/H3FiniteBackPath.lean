import H3BackwardsPointwise
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat}

/-- Fixed actual observation vertex, including parity and observer state. -/
abbrev ActionTailVertex (K : Nat) := FinalCell HCStates × Fin 2 × Fin K

def ActionTailEdge (G : DFA K) (B : Nat) (a b : ActionTailVertex K) : Prop :=
  ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    hcProfile.run hcProfile.start u.pairs=a.1.1 ∧ u.center=slotCenter a.1.2.val ∧
    hcProfile.run hcProfile.start v.pairs=b.1.1 ∧ v.center=slotCenter b.1.2.val ∧
    u.pairs.length%2=a.2.1.val ∧ v.pairs.length%2=b.2.1.val ∧
    G.run G.start u.pairs=a.2.2 ∧ G.run G.start v.pairs=b.2.2

/-- Arbitrarily long FINITE path of exact original links at B.
    Intermediate words need not be identical; their full observations
    must match exactly. This makes no global reachability claim. -/
inductive ActionTailPath (G : DFA K) (B : Nat) : ActionTailVertex K → ActionTailVertex K → Prop
  | refl (a) : ActionTailPath G B a a
  | cons {a b c} : ActionTailEdge G B a b → ActionTailPath G B b c → ActionTailPath G B a c

theorem action_reject_back_path (G : DFA K) (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines G M B) {a b : ActionTailVertex K}
    (hp : ActionTailPath G B a b)
    (hb : ActionFiberRejected G M B b.1 b.2.1 b.2.2) :
    ActionFiberRejected G M B a.1 a.2.1 a.2.2 := by
  induction hp with
  | refl _ => exact hb
  | cons he _ ih =>
    exact action_reject_back_link G M B hc hs hobs _ _ _ _ _ _ (ih hb) he

/-- A cofinal full-HC flip-on-3 edge provides an actual tail edge
    for each cutoff B without changing source or target group. -/
theorem h3_tail_edge (B : Nat) {x y : FinalCell HCStates} {r g g' : Fin 2}
    (he : H3RFullEdge x y r g g') :
    ActionTailEdge h3Group B (x,r,g) (y,cellParity r x.2 y.2,g') := he B

def h3cPred0 : FinalCell HCStates := (154323,9)
def h3cPred1 : FinalCell HCStates := (158529,4)
def h3cN0 : MixedNode HCStates HCStates := (40,154323,274987)
def h3cN1 : MixedNode HCStates HCStates := (29,158529,253960)

theorem h3cA0 : MixedArc hcProfile hcProfile h3bN2 h3cN0 14 4 := by decide +kernel
theorem h3cA1 : MixedArc hcProfile hcProfile h3bN2 h3cN1 15 5 := by decide +kernel
theorem h3cFin0 : h3bRow∈finishRows h3cN0.1.val 9 := by decide +kernel
theorem h3cFin1 : h3bRow∈finishRows h3cN1.1.val 4 := by decide +kernel

def h3cIn0 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[14]
def h3cRaw0 (n : Nat) : List Nat := ([10,9]++List.replicate n 9)++[4]
def h3cIn1 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[15]
def h3cRaw1 (n : Nat) : List Nat := ([10,9]++List.replicate n 9)++[5]
def h3cU0 (n : Nat) : Word := ⟨h3cIn0 n,slotCenter 9⟩
def h3cV0 (n : Nat) : Word := ⟨h3cRaw0 n++h3bRow.extra.toList,slotCenter 0⟩
def h3cU1 (n : Nat) : Word := ⟨h3cIn1 n,slotCenter 4⟩
def h3cV1 (n : Nat) : Word := ⟨h3cRaw1 n++h3bRow.extra.toList,slotCenter 0⟩

theorem h3cTrace0 (n : Nat) :
    MixedTrace hcProfile hcProfile h3cN0 (h3cIn0 n) (h3cRaw0 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3bA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3bA1
  have t3 := h3r_repeat_unit t2 h3bA2 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3cA0
  simpa only [h3cIn0,h3cRaw0,List.append_assoc,List.append_nil] using t4

theorem h3cTrace1 (n : Nat) :
    MixedTrace hcProfile hcProfile h3cN1 (h3cIn1 n) (h3cRaw1 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3bA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3bA1
  have t3 := h3r_repeat_unit t2 h3bA2 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3cA1
  simpa only [h3cIn1,h3cRaw1,List.append_assoc,List.append_nil] using t4

theorem h3cTarget0 : hcProfile.run h3cN0.2.2 h3bRow.extra.toList=h3fPred.1 := by decide +kernel
theorem h3cTarget1 : hcProfile.run h3cN1.2.2 h3bRow.extra.toList=h3fPred.1 := by decide +kernel

theorem h3cFamily0 : H3RFamily h3cU0 h3cV0 h3cPred0 h3fPred := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3cTrace0 n) (9 : Fin 11) h3bRow h3cFin0
  exact ⟨hl,hx,rfl,hy.trans h3cTarget0,rfl⟩

theorem h3cFamily1 : H3RFamily h3cU1 h3cV1 h3cPred1 h3fPred := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3cTrace1 n) (4 : Fin 11) h3bRow h3cFin1
  exact ⟨hl,hx,rfl,hy.trans h3cTarget1,rfl⟩

theorem h3cGroupU0 (n : Nat) : h3Group.run h3Group.start (h3cU0 n).pairs=0 := by
  change h3Group.run h3Group.start (([9,9]++List.replicate n 9)++[14])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3cGroupV0 (n : Nat) : h3Group.run h3Group.start (h3cV0 n).pairs=0 := by
  change h3Group.run h3Group.start ((([10,9]++List.replicate n 9)++[4])++[12])=0
  rw [List.append_assoc,h3a_group_insert 9 (by decide)]; decide
theorem h3cGroupU1 (n : Nat) : h3Group.run h3Group.start (h3cU1 n).pairs=0 := by
  change h3Group.run h3Group.start (([9,9]++List.replicate n 9)++[15])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3cGroupV1 (n : Nat) : h3Group.run h3Group.start (h3cV1 n).pairs=0 := by
  change h3Group.run h3Group.start ((([10,9]++List.replicate n 9)++[5])++[12])=0
  rw [List.append_assoc,h3a_group_insert 9 (by decide)]; decide
theorem h3cLen0 (n : Nat) : (h3cU0 n).pairs.length=3+n := by simp [h3cU0,h3cIn0] <;> omega
theorem h3cLen1 (n : Nat) : (h3cU1 n).pairs.length=3+n := by simp [h3cU1,h3cIn1] <;> omega

theorem h3cEdge0 (r : Fin 2) : H3RFullEdge h3cPred0 h3fPred r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3cFamily0 h3cGroupU0 h3cGroupV0 h3cLen0
theorem h3cEdge1 (r : Fin 2) : H3RFullEdge h3cPred1 h3fPred r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3cFamily1 h3cGroupU1 h3cGroupV1 h3cLen1

theorem h3cPacked : h3cPred0.1=hcPack 36 20 43 ∧ h3cPred1.1=hcPack 37 20 44 := by decide
theorem h3cAllowed : allowed compact (cellProject hcProjO h3cPred0)=true ∧
    allowed compact (cellProject hcProjO h3cPred1)=true := by decide +kernel
theorem h3cParityFlip (r : Fin 2) :
    (cellParity r h3cPred0.2 h3fPred.2).val=(r.val+1)%2 ∧
    (cellParity r h3cPred1.2 h3fPred.2).val=(r.val+1)%2 := by
  have hr : r=0 ∨ r=1 := by have := r.isLt; omega
  rcases hr with rfl|rfl <;> decide

theorem h3cPointwiseReject (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r : Fin 2) :
    ActionFiberRejected h3Group M B h3cPred0 r 0 ∧
    ActionFiberRejected h3Group M B h3cPred1 r 0 := by
  refine ⟨h3_reject_back_edge M B hc hs hobs (h3cEdge0 r) ?_,
    h3_reject_back_edge M B hc hs hobs (h3cEdge1 r) ?_⟩
  all_goals
    intro u hu hq huc _ _
    exact h3fPointwiseReject M B hc hsafe hs hobs u hu hq huc
#print axioms ActionTailVertex
#print axioms ActionTailEdge
#print axioms ActionTailPath
#print axioms action_reject_back_path
#print axioms h3_tail_edge
#print axioms h3cPred0
#print axioms h3cPred1
#print axioms h3cN0
#print axioms h3cN1
#print axioms h3cA0
#print axioms h3cA1
#print axioms h3cFin0
#print axioms h3cFin1
#print axioms h3cIn0
#print axioms h3cRaw0
#print axioms h3cIn1
#print axioms h3cRaw1
#print axioms h3cU0
#print axioms h3cV0
#print axioms h3cU1
#print axioms h3cV1
#print axioms h3cTrace0
#print axioms h3cTrace1
#print axioms h3cTarget0
#print axioms h3cTarget1
#print axioms h3cFamily0
#print axioms h3cFamily1
#print axioms h3cGroupU0
#print axioms h3cGroupV0
#print axioms h3cGroupU1
#print axioms h3cGroupV1
#print axioms h3cLen0
#print axioms h3cLen1
#print axioms h3cEdge0
#print axioms h3cEdge1
#print axioms h3cPacked
#print axioms h3cAllowed
#print axioms h3cParityFlip
#print axioms h3cPointwiseReject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
