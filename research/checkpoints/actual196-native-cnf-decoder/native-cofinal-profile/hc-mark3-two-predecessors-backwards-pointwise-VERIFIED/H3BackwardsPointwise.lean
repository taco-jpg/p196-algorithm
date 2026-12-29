import H3FurtherPred
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat}

/-- General pointwise rejection at the original factoring cutoff. -/
def ActionFiberRejected (G : DFA K) (M : DFA J) (B : Nat)
    (x : FinalCell HCStates) (r : Fin 2) (g : Fin K) : Prop :=
  ∀ u : Word, B≤u.pairs.length →
    hcProfile.run hcProfile.start u.pairs=x.1 → u.center=slotCenter x.2.val →
    u.pairs.length%2=r.val → G.run G.start u.pairs=g → ¬ M.accepts u

/-- One genuine original Link suffices, provided both endpoints are
    beyond B and match the fixed cells, parity, and action memory.
    No need to compute or compare rank, or demand a cofinal edge. -/
theorem action_reject_back_link (G : DFA K) (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines G M B)
    (x y : FinalCell HCStates) (r r' : Fin 2) (g g' : Fin K)
    (hbad : ActionFiberRejected G M B y r' g')
    (hlink : ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
      hcProfile.run hcProfile.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
      hcProfile.run hcProfile.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val ∧
      u.pairs.length%2=r.val ∧ v.pairs.length%2=r'.val ∧
      G.run G.start u.pairs=g ∧ G.run G.start v.pairs=g') :
    ActionFiberRejected G M B x r g := by
  intro a hal haq hac har hag ha
  obtain ⟨u,v,hl,hu,hv,huq,huc,hvq,hvc,hur,hvr,hug,hvg⟩ := hlink
  have huAcc := (hobs a u hal hu (haq.trans huq.symm) (hac.trans huc.symm)
    (har.trans hur.symm) (hag.trans hug.symm)).1 ha
  have hvAcc := ((image_inclusion M).2 ⟨hc,hs⟩) _ ((exact_image M _).2 (Or.inr ⟨u,huAcc,hl⟩))
  exact hbad v hv hvq hvc hvr hvg hvAcc

/-- A cofinal original full-HC edge is a cutoff-uniform instance. -/
theorem h3_reject_back_edge (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B)
    {x y : FinalCell HCStates} {r g g' : Fin 2}
    (he : H3RFullEdge x y r g g')
    (hbad : ActionFiberRejected h3Group M B y (cellParity r x.2 y.2) g') :
    ActionFiberRejected h3Group M B x r g :=
  action_reject_back_link h3Group M B hc hs hobs _ _ _ _ _ _ hbad (he B)

def h3bPred0 : FinalCell HCStates := (145911,10)
def h3bPred1 : FinalCell HCStates := (150117,5)
def h3bN0 : MixedNode HCStates HCStates := (0,0,0)
def h3bN1 : MixedNode HCStates HCStates := (13,35098,39449)
def h3bN2 : MixedNode HCStates HCStates := (13,35098,211902)
def h3bN3 : MixedNode HCStates HCStates := (38,145911,300221)
def h3bN4 : MixedNode HCStates HCStates := (27,150117,296014)

theorem h3bA0 : MixedArc hcProfile hcProfile h3bN0 h3bN1 9 10 := by decide +kernel
theorem h3bA1 : MixedArc hcProfile hcProfile h3bN1 h3bN2 9 9 := by decide +kernel
theorem h3bA2 : MixedArc hcProfile hcProfile h3bN2 h3bN2 9 9 := by decide +kernel
theorem h3bA3 : MixedArc hcProfile hcProfile h3bN2 h3bN3 12 2 := by decide +kernel
theorem h3bA4 : MixedArc hcProfile hcProfile h3bN2 h3bN4 13 3 := by decide +kernel

def h3bRow : FinishRow := ⟨some 12,0⟩
theorem h3bFin0 : h3bRow∈finishRows h3bN3.1.val 10 := by decide +kernel
theorem h3bFin1 : h3bRow∈finishRows h3bN4.1.val 5 := by decide +kernel

def h3bIn0 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[12]
def h3bRaw0 (n : Nat) : List Nat := ([10,9]++List.replicate n 9)++[2]
def h3bIn1 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[13]
def h3bRaw1 (n : Nat) : List Nat := ([10,9]++List.replicate n 9)++[3]
def h3bU0 (n : Nat) : Word := ⟨h3bIn0 n,slotCenter 10⟩
def h3bV0 (n : Nat) : Word := ⟨h3bRaw0 n++h3bRow.extra.toList,slotCenter 0⟩
def h3bU1 (n : Nat) : Word := ⟨h3bIn1 n,slotCenter 5⟩
def h3bV1 (n : Nat) : Word := ⟨h3bRaw1 n++h3bRow.extra.toList,slotCenter 0⟩

theorem h3bTrace0 (n : Nat) :
    MixedTrace hcProfile hcProfile h3bN3 (h3bIn0 n) (h3bRaw0 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3bA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3bA1
  have t3 := h3r_repeat_unit t2 h3bA2 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3bA3
  simpa only [h3bIn0,h3bRaw0,List.append_assoc,List.append_nil] using t4

theorem h3bTrace1 (n : Nat) :
    MixedTrace hcProfile hcProfile h3bN4 (h3bIn1 n) (h3bRaw1 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3bA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3bA1
  have t3 := h3r_repeat_unit t2 h3bA2 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3bA4
  simpa only [h3bIn1,h3bRaw1,List.append_assoc,List.append_nil] using t4

theorem h3bTarget0 : hcProfile.run h3bN3.2.2 h3bRow.extra.toList=h3fPred.1 := by decide +kernel
theorem h3bTarget1 : hcProfile.run h3bN4.2.2 h3bRow.extra.toList=h3fPred.1 := by decide +kernel

theorem h3bFamily0 : H3RFamily h3bU0 h3bV0 h3bPred0 h3fPred := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3bTrace0 n) (10 : Fin 11) h3bRow h3bFin0
  exact ⟨hl,hx,rfl,hy.trans h3bTarget0,rfl⟩

theorem h3bFamily1 : H3RFamily h3bU1 h3bV1 h3bPred1 h3fPred := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3bTrace1 n) (5 : Fin 11) h3bRow h3bFin1
  exact ⟨hl,hx,rfl,hy.trans h3bTarget1,rfl⟩

theorem h3bGroupU0 (n : Nat) : h3Group.run h3Group.start (h3bU0 n).pairs=0 := by
  change h3Group.run h3Group.start (([9,9]++List.replicate n 9)++[12])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3bGroupV0 (n : Nat) : h3Group.run h3Group.start (h3bV0 n).pairs=0 := by
  change h3Group.run h3Group.start ((([10,9]++List.replicate n 9)++[2])++[12])=0
  rw [List.append_assoc,h3a_group_insert 9 (by decide)]; decide
theorem h3bGroupU1 (n : Nat) : h3Group.run h3Group.start (h3bU1 n).pairs=0 := by
  change h3Group.run h3Group.start (([9,9]++List.replicate n 9)++[13])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3bGroupV1 (n : Nat) : h3Group.run h3Group.start (h3bV1 n).pairs=1 := by
  change h3Group.run h3Group.start ((([10,9]++List.replicate n 9)++[3])++[12])=1
  rw [List.append_assoc,h3a_group_insert 9 (by decide)]; decide
theorem h3bLen0 (n : Nat) : (h3bU0 n).pairs.length=3+n := by simp [h3bU0,h3bIn0] <;> omega
theorem h3bLen1 (n : Nat) : (h3bU1 n).pairs.length=3+n := by simp [h3bU1,h3bIn1] <;> omega

theorem h3bEdge0 (r : Fin 2) : H3RFullEdge h3bPred0 h3fPred r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3bFamily0 h3bGroupU0 h3bGroupV0 h3bLen0
theorem h3bEdge1 (r : Fin 2) : H3RFullEdge h3bPred1 h3fPred r 0 1 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3bFamily1 h3bGroupU1 h3bGroupV1 h3bLen1

theorem h3bPacked : h3bPred0.1=hcPack 34 20 41 ∧ h3bPred1.1=hcPack 35 20 42 := by decide
theorem h3bAllowed : allowed compact (cellProject hcProjO h3bPred0)=true ∧
    allowed compact (cellProject hcProjO h3bPred1)=true := by decide +kernel
theorem h3bParityFlip (r : Fin 2) :
    (cellParity r h3bPred0.2 h3fPred.2).val=(r.val+1)%2 ∧
    (cellParity r h3bPred1.2 h3fPred.2).val=(r.val+1)%2 := by
  have hr : r=0 ∨ r=1 := by have := r.isLt; omega
  rcases hr with rfl|rfl <;> decide

/-- Two new cofinal physically realizable marked-group0 predecessors,
    mapping respectively into target group0 and 1, with actual
    parity flip. Both are pointwise rejected exactly at the original B. -/
theorem h3bPointwiseReject (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r : Fin 2) :
    ActionFiberRejected h3Group M B h3bPred0 r 0 ∧
    ActionFiberRejected h3Group M B h3bPred1 r 0 := by
  refine ⟨h3_reject_back_edge M B hc hs hobs (h3bEdge0 r) ?_,
    h3_reject_back_edge M B hc hs hobs (h3bEdge1 r) ?_⟩
  all_goals
    intro u hu hq huc _ _
    exact h3fPointwiseReject M B hc hsafe hs hobs u hu hq huc
#print axioms ActionFiberRejected
#print axioms action_reject_back_link
#print axioms h3_reject_back_edge
#print axioms h3bPred0
#print axioms h3bPred1
#print axioms h3bN0
#print axioms h3bN1
#print axioms h3bN2
#print axioms h3bN3
#print axioms h3bN4
#print axioms h3bA0
#print axioms h3bA1
#print axioms h3bA2
#print axioms h3bA3
#print axioms h3bA4
#print axioms h3bRow
#print axioms h3bFin0
#print axioms h3bFin1
#print axioms h3bIn0
#print axioms h3bRaw0
#print axioms h3bIn1
#print axioms h3bRaw1
#print axioms h3bU0
#print axioms h3bV0
#print axioms h3bU1
#print axioms h3bV1
#print axioms h3bTrace0
#print axioms h3bTrace1
#print axioms h3bTarget0
#print axioms h3bTarget1
#print axioms h3bFamily0
#print axioms h3bFamily1
#print axioms h3bGroupU0
#print axioms h3bGroupV0
#print axioms h3bGroupU1
#print axioms h3bGroupV1
#print axioms h3bLen0
#print axioms h3bLen1
#print axioms h3bEdge0
#print axioms h3bEdge1
#print axioms h3bPacked
#print axioms h3bAllowed
#print axioms h3bParityFlip
#print axioms h3bPointwiseReject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
