import H3PredLocalRepair
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

def h3fPred : FinalCell HCStates := (144576,0)
def h3fN0 : MixedNode HCStates HCStates := (0,0,0)
def h3fN1 : MixedNode HCStates HCStates := (36,39449,8702)
def h3fN2 : MixedNode HCStates HCStates := (32,169853,81800)
def h3fN3 : MixedNode HCStates HCStates := (14,392794,81800)
def h3fN4 : MixedNode HCStates HCStates := (13,405408,81800)
def h3fN5 : MixedNode HCStates HCStates := (38,144576,308852)
def h3fN6 : MixedNode HCStates HCStates := (17,296014,81800)

theorem h3fA0 : MixedArc hcProfile hcProfile h3fN0 h3fN1 10 1 := by decide +kernel
theorem h3fA1 : MixedArc hcProfile hcProfile h3fN1 h3fN2 18 10 := by decide +kernel
theorem h3fA2 : MixedArc hcProfile hcProfile h3fN2 h3fN3 0 9 := by decide +kernel
theorem h3fA3 : MixedArc hcProfile hcProfile h3fN3 h3fN4 9 10 := by decide +kernel
theorem h3fA4 : MixedArc hcProfile hcProfile h3fN4 h3fN4 9 9 := by decide +kernel
theorem h3fA5 : MixedArc hcProfile hcProfile h3fN4 h3fN5 12 2 := by decide +kernel
theorem h3fA6 : MixedArc hcProfile hcProfile h3fN2 h3fN6 3 12 := by decide +kernel
theorem h3fA7 : MixedArc hcProfile hcProfile h3fN6 h3fN4 9 13 := by decide +kernel

def h3fRow : FinishRow := ⟨none,4⟩
theorem h3fFinish : h3fRow∈finishRows h3fN5.1.val 0 := by decide +kernel

def h3fIn0 (n : Nat) : List Nat := ([10,18,0,9]++List.replicate n 9)++[12]
def h3fOut0 (n : Nat) : List Nat := ([1,10,9,10]++List.replicate n 9)++[2]
def h3fIn1 (n : Nat) : List Nat := ([10,18,3,9]++List.replicate n 9)++[12]
def h3fOut1 (n : Nat) : List Nat := ([1,10,12,13]++List.replicate n 9)++[2]
def h3fU0 (n : Nat) : Word := ⟨h3fIn0 n,slotCenter 0⟩
def h3fV0 (n : Nat) : Word := ⟨h3fOut0 n,slotCenter 4⟩
def h3fU1 (n : Nat) : Word := ⟨h3fIn1 n,slotCenter 0⟩
def h3fV1 (n : Nat) : Word := ⟨h3fOut1 n,slotCenter 4⟩

theorem h3fTrace0 (n : Nat) :
    MixedTrace hcProfile hcProfile h3fN5 (h3fIn0 n) (h3fOut0 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3fA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3fA1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3fA2
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3fA3
  have t5 := h3r_repeat_unit t4 h3fA4 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3fA5
  simpa only [h3fIn0,h3fOut0,List.append_assoc,List.append_nil] using t6

theorem h3fTrace1 (n : Nat) :
    MixedTrace hcProfile hcProfile h3fN5 (h3fIn1 n) (h3fOut1 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3fA0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3fA1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3fA6
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3fA7
  have t5 := h3r_repeat_unit t4 h3fA4 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3fA5
  simpa only [h3fIn1,h3fOut1,List.append_assoc,List.append_nil] using t6

theorem h3fFamily0 : H3RFamily h3fU0 h3fV0 h3fPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3fTrace0 n) (0 : Fin 11) h3fRow h3fFinish
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3fU0,h3fV0,h3fRow,Option.toList,List.append_nil] using hl
  · simpa only [h3fV0,h3fRow,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem h3fFamily1 : H3RFamily h3fU1 h3fV1 h3fPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3fTrace1 n) (0 : Fin 11) h3fRow h3fFinish
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3fU1,h3fV1,h3fRow,Option.toList,List.append_nil] using hl
  · simpa only [h3fV1,h3fRow,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem h3fGroupU0 (n : Nat) : h3Group.run h3Group.start (h3fU0 n).pairs=0 := by
  change h3Group.run h3Group.start (([10,18,0,9]++List.replicate n 9)++[12])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3fGroupV0 (n : Nat) : h3Group.run h3Group.start (h3fV0 n).pairs=0 := by
  change h3Group.run h3Group.start (([1,10,9,10]++List.replicate n 9)++[2])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3fGroupU1 (n : Nat) : h3Group.run h3Group.start (h3fU1 n).pairs=1 := by
  change h3Group.run h3Group.start (([10,18,3,9]++List.replicate n 9)++[12])=1
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3fGroupV1 (n : Nat) : h3Group.run h3Group.start (h3fV1 n).pairs=0 := by
  change h3Group.run h3Group.start (([1,10,12,13]++List.replicate n 9)++[2])=0
  rw [h3a_group_insert 9 (by decide)]; decide
theorem h3fLen0 (n : Nat) : (h3fU0 n).pairs.length=5+n := by
  simp [h3fU0,h3fIn0] <;> omega
theorem h3fLen1 (n : Nat) : (h3fU1 n).pairs.length=5+n := by
  simp [h3fU1,h3fIn1] <;> omega

/-- All four cofinal source parity/group fibers, exact shared carry and
    real target group0, even though the source groups differ. -/
theorem h3fEdge (r g : Fin 2) : H3RFullEdge h3fPred h3iAlt r g 0 := by
  have hg : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases hg with rfl|rfl
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 5 h3fFamily0 h3fGroupU0 h3fGroupV0 h3fLen0
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 5 h3fFamily1 h3fGroupU1 h3fGroupV1 h3fLen1

theorem h3fPredPacked : h3fPred.1=hcPack 34 11 11 := by decide
theorem h3fPredAllowed : allowed compact (cellProject hcProjO h3fPred)=true := by decide +kernel
theorem h3fPredCofinal (r g : Fin 2) : CofinalActionPhys h3Group h3fPred r g :=
  h3r_edge_source_cofinal (h3fEdge r g)

theorem h3fNotCofinalAccept (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r g : Fin 2) :
    ¬ CofinalActionAccept h3Group M h3fPred r g := by
  intro ha
  exact h3a_alt_not_cofinal_accept M B hc hsafe hs hobs _ 0
    (h3r_advance_accept M B hc hs hobs ha (h3fEdge r g))

/-- New pointwise exclusion for the third concrete full-HC cell,
    under the original eventual factoring hypothesis, no extra cutoff. -/
theorem h3fPointwiseReject (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B)
    (u : Word) (hu : B≤u.pairs.length)
    (hq : hcProfile.run hcProfile.start u.pairs=h3fPred.1)
    (huc : u.center=slotCenter h3fPred.2.val) : ¬ M.accepts u :=
  action_pointwise_reject h3Group M B hobs _ (parityOf u.pairs.length)
    (h3Group.run h3Group.start u.pairs)
    (h3fPredCofinal _ _) (h3fNotCofinalAccept M B hc hsafe hs hobs _ _)
    u hu hq huc rfl rfl
#print axioms h3fPred
#print axioms h3fN0
#print axioms h3fN1
#print axioms h3fN2
#print axioms h3fN3
#print axioms h3fN4
#print axioms h3fN5
#print axioms h3fN6
#print axioms h3fA0
#print axioms h3fA1
#print axioms h3fA2
#print axioms h3fA3
#print axioms h3fA4
#print axioms h3fA5
#print axioms h3fA6
#print axioms h3fA7
#print axioms h3fRow
#print axioms h3fFinish
#print axioms h3fIn0
#print axioms h3fOut0
#print axioms h3fIn1
#print axioms h3fOut1
#print axioms h3fU0
#print axioms h3fV0
#print axioms h3fU1
#print axioms h3fV1
#print axioms h3fTrace0
#print axioms h3fTrace1
#print axioms h3fFamily0
#print axioms h3fFamily1
#print axioms h3fGroupU0
#print axioms h3fGroupV0
#print axioms h3fGroupU1
#print axioms h3fGroupV1
#print axioms h3fLen0
#print axioms h3fLen1
#print axioms h3fEdge
#print axioms h3fPredPacked
#print axioms h3fPredAllowed
#print axioms h3fPredCofinal
#print axioms h3fNotCofinalAccept
#print axioms h3fPointwiseReject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
