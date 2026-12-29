import HCPhysicalGrowthFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- True literal successor of the first growth edge's output template.
    No independently selected intermediate word. -/
def gcTrueN0 : MixedNode HCStates HCStates := (24,39449,8702)
def gcTrueN1 : MixedNode HCStates HCStates := (33,211902,14357)
def gcTrueN2 : MixedNode HCStates HCStates := (33,211902,77449)
def gcTrueN3 : MixedNode HCStates HCStates := (2,392794,90065)
theorem gcTrueArc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gcTrueN0 10 1 := by decide +kernel
theorem gcTrueArc1 : MixedArc hcProfile hcProfile gcTrueN0 gcTrueN1 9 0 := by decide +kernel
theorem gcTrueArc2 : MixedArc hcProfile hcProfile gcTrueN1 gcTrueN2 9 9 := by decide +kernel
theorem gcTrueLoop : MixedArc hcProfile hcProfile gcTrueN2 gcTrueN2 9 9 := by decide +kernel
theorem gcTrueArc3 : MixedArc hcProfile hcProfile gcTrueN2 gcTrueN3 0 10 := by decide +kernel
theorem gcTrueArcZero : MixedArc hcProfile hcProfile gcTrueN1 gcTrueN3 0 10 := by decide +kernel
def gcTrueRow : FinishRow := ⟨none,1⟩
theorem gcTrueFinish : gcTrueRow∈finishRows gcTrueN3.1.val 0 := by decide +kernel
def gcTrueDenied : FinalCell HCStates := (90065,1)
theorem gcTrueDenied_exact : allowed hcProfile gcTrueDenied=false := by decide +kernel
def gcTrueV (n : Nat) : Word := ⟨([1,0]++List.replicate n 9)++[10],slotCenter 1⟩

theorem gcTrueTrace (n : Nat) :
    MixedTrace hcProfile hcProfile gcTrueN3 (gc0V n).pairs (gcTrueV n).pairs := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gcTrueArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gcTrueArc1
  cases n with
  | zero =>
    simpa only [gc0V,gc0Row,gcTrueV,List.replicate_zero,Option.toList,List.append_nil,List.append_assoc] using
      mixed_trace_more hcProfile hcProfile t2 gcTrueArcZero
  | succ n =>
    have t3 := mixed_trace_more hcProfile hcProfile t2 gcTrueArc2
    have t4 := h3r_repeat_unit t3 gcTrueLoop n
    have t5 := mixed_trace_more hcProfile hcProfile t4 gcTrueArc3
    simpa only [gc0V,gc0Row,gcTrueV,List.replicate_succ,Option.toList,List.append_nil,List.append_assoc,List.cons_append] using t5

theorem gcTrueFamily : H3RFamily gc0V gcTrueV growthCell1 gcTrueDenied := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gcTrueTrace n) (0 : Fin 11) gcTrueRow gcTrueFinish
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [gc0V,gc0Row,gcTrueV,gcTrueRow,Option.toList,List.append_nil] using hl
  · simpa only [gcTrueRow,Option.toList,List.append_nil,DFA.run_nil] using hy

/-- Literal two-step chain, simultaneously for every pump exponent. -/
theorem gcTrueSplice (n : Nat) :
    Link (gc0U n) (gc0V n) ∧ Link (gc0V n) (gcTrueV n) :=
  ⟨(gc0Family n).1,(gcTrueFamily n).1⟩

/-- Any original Closed/Safe/seed DFA rejects every word in this
    genuine spliced family, including the sources of the apparent
    positive-growth projected cycle. No TailActionRefines hypothesis,
    no assumed observer memory, no finite-length cutoff. -/
theorem gcTrueSource_reject (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (n : Nat) :
    ¬ M.accepts (gc0U n) := by
  intro ha
  have hi := original_accepts_inside_hc M hc hsafe hs
  have hclosed := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hclosed _ ((exact_image M _).2 (Or.inr ⟨_,ha,(gcTrueSplice n).1⟩))
  have hd := hclosed _ ((exact_image M _).2 (Or.inr ⟨_,hb,(gcTrueSplice n).2⟩))
  obtain ⟨_,_,_,hq,huc⟩ := gcTrueFamily n
  exact Bool.false_ne_true (gcTrueDenied_exact.symm.trans
    (long_allowed hcProfile M 0 gcTrueDenied hi ⟨gcTrueV n,by omega,hq,huc,hd⟩))

#print axioms gcTrueN0
#print axioms gcTrueN1
#print axioms gcTrueN2
#print axioms gcTrueN3
#print axioms gcTrueArc0
#print axioms gcTrueArc1
#print axioms gcTrueArc2
#print axioms gcTrueLoop
#print axioms gcTrueArc3
#print axioms gcTrueArcZero
#print axioms gcTrueRow
#print axioms gcTrueFinish
#print axioms gcTrueDenied
#print axioms gcTrueDenied_exact
#print axioms gcTrueV
#print axioms gcTrueTrace
#print axioms gcTrueFamily
#print axioms gcTrueSplice
#print axioms gcTrueSource_reject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
