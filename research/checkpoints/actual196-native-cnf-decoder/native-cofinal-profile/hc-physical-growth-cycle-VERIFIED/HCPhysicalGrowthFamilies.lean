import ActualCofinalGrowth
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
def growthCell0 : FinalCell HCStates := (35098,6)
theorem growthAllowed0 : allowed hcProfile growthCell0=true := by decide +kernel
def growthCell1 : FinalCell HCStates := (392794,0)
theorem growthAllowed1 : allowed hcProfile growthCell1=true := by decide +kernel
def growthCell2 : FinalCell HCStates := (94270,1)
theorem growthAllowed2 : allowed hcProfile growthCell2=true := by decide +kernel
def growthCell3 : FinalCell HCStates := (27278,2)
theorem growthAllowed3 : allowed hcProfile growthCell3=true := by decide +kernel
def growthCell4 : FinalCell HCStates := (335045,3)
theorem growthAllowed4 : allowed hcProfile growthCell4=true := by decide +kernel
def gc0N0 : MixedNode HCStates HCStates := (13,35098,39449)
theorem gc0Arc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gc0N0 9 10 := by decide +kernel
def gc0N1 : MixedNode HCStates HCStates := (13,35098,211902)
theorem gc0Arc1 : MixedArc hcProfile hcProfile gc0N0 gc0N1 9 9 := by decide +kernel
theorem gc0Loop : MixedArc hcProfile hcProfile gc0N1 gc0N1 9 9 := by decide +kernel
def gc0Row : FinishRow := ⟨some 0,0⟩
theorem gc0Finish : gc0Row∈finishRows gc0N1.1.val 6 := by decide +kernel
def gc0U (n : Nat) : Word := ⟨([9,9]++List.replicate n 9)++[],slotCenter 6⟩
def gc0V (n : Nat) : Word := ⟨(([10,9]++List.replicate n 9)++[])++gc0Row.extra.toList,slotCenter 0⟩
theorem gc0Trace (n : Nat) : MixedTrace hcProfile hcProfile gc0N1 (gc0U n).pairs ((([10,9]++List.replicate n 9)++[])) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gc0Arc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gc0Arc1
  have t3 := h3r_repeat_unit t2 gc0Loop n
  simpa only [gc0U,List.append_assoc,List.append_nil] using t3
theorem gc0Family : H3RFamily gc0U gc0V growthCell0 growthCell1 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gc0Trace n) (6 : Fin 11) gc0Row gc0Finish
  exact ⟨hl,hx,rfl,hy,rfl⟩
theorem gc0Len (n : Nat) : (gc0U n).pairs.length=2+n := by
  simp [gc0U] <;> omega
def gc1N0 : MixedNode HCStates HCStates := (36,39449,8702)
theorem gc1Arc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gc1N0 10 1 := by decide +kernel
def gc1N1 : MixedNode HCStates HCStates := (29,220269,26988)
theorem gc1Arc1 : MixedArc hcProfile hcProfile gc1N0 gc1N1 15 7 := by decide +kernel
def gc1N2 : MixedNode HCStates HCStates := (33,211902,26988)
theorem gc1Arc2 : MixedArc hcProfile hcProfile gc1N1 gc1N2 9 5 := by decide +kernel
def gc1N3 : MixedNode HCStates HCStates := (2,392794,94270)
theorem gc1Arc3 : MixedArc hcProfile hcProfile gc1N2 gc1N3 0 10 := by decide +kernel
theorem gc1Loop : MixedArc hcProfile hcProfile gc1N2 gc1N2 9 9 := by decide +kernel
def gc1Row : FinishRow := ⟨none,1⟩
theorem gc1Finish : gc1Row∈finishRows gc1N3.1.val 0 := by decide +kernel
def gc1U (n : Nat) : Word := ⟨([10,15,9]++List.replicate n 9)++[0],slotCenter 0⟩
def gc1V (n : Nat) : Word := ⟨(([1,7,5]++List.replicate n 9)++[10])++gc1Row.extra.toList,slotCenter 1⟩
theorem gc1Trace (n : Nat) : MixedTrace hcProfile hcProfile gc1N3 (gc1U n).pairs ((([1,7,5]++List.replicate n 9)++[10])) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gc1Arc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gc1Arc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 gc1Arc2
  have t4 := h3r_repeat_unit t3 gc1Loop n
  have t5 := mixed_trace_more hcProfile hcProfile t4 gc1Arc3
  simpa only [gc1U,List.append_assoc,List.append_nil] using t5
theorem gc1Family : H3RFamily gc1U gc1V growthCell1 growthCell2 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gc1Trace n) (0 : Fin 11) gc1Row gc1Finish
  exact ⟨hl,hx,rfl,hy,rfl⟩
theorem gc1Len (n : Nat) : (gc1U n).pairs.length=4+n := by
  simp [gc1U] <;> omega
def gc2N0 : MixedNode HCStates HCStates := (1,8702,13052)
theorem gc2Arc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gc2N0 1 2 := by decide +kernel
def gc2N1 : MixedNode HCStates HCStates := (1,14357,14647)
theorem gc2Arc1 : MixedArc hcProfile hcProfile gc2N0 gc2N1 2 4 := by decide +kernel
def gc2N2 : MixedNode HCStates HCStates := (12,26988,90355)
theorem gc2Arc2 : MixedArc hcProfile hcProfile gc2N1 gc2N2 6 13 := by decide +kernel
def gc2N3 : MixedNode HCStates HCStates := (23,94270,27278)
theorem gc2Arc3 : MixedArc hcProfile hcProfile gc2N2 gc2N3 13 6 := by decide +kernel
theorem gc2Loop : MixedArc hcProfile hcProfile gc2N3 gc2N3 9 9 := by decide +kernel
def gc2Row : FinishRow := ⟨none,2⟩
theorem gc2Finish : gc2Row∈finishRows gc2N3.1.val 1 := by decide +kernel
def gc2U (n : Nat) : Word := ⟨([1,2,6,13]++List.replicate n 9)++[],slotCenter 1⟩
def gc2V (n : Nat) : Word := ⟨(([2,4,13,6]++List.replicate n 9)++[])++gc2Row.extra.toList,slotCenter 2⟩
theorem gc2Trace (n : Nat) : MixedTrace hcProfile hcProfile gc2N3 (gc2U n).pairs ((([2,4,13,6]++List.replicate n 9)++[])) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gc2Arc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gc2Arc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 gc2Arc2
  have t4 := mixed_trace_more hcProfile hcProfile t3 gc2Arc3
  have t5 := h3r_repeat_unit t4 gc2Loop n
  simpa only [gc2U,List.append_assoc,List.append_nil] using t5
theorem gc2Family : H3RFamily gc2U gc2V growthCell2 growthCell3 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gc2Trace n) (1 : Fin 11) gc2Row gc2Finish
  exact ⟨hl,hx,rfl,hy,rfl⟩
theorem gc2Len (n : Nat) : (gc2U n).pairs.length=4+n := by
  simp [gc2U] <;> omega
def gc3N0 : MixedNode HCStates HCStates := (1,13052,13343)
theorem gc3Arc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gc3N0 2 4 := by decide +kernel
def gc3N1 : MixedNode HCStates HCStates := (12,14647,76437)
theorem gc3Arc1 : MixedArc hcProfile hcProfile gc3N0 gc3N1 4 9 := by decide +kernel
def gc3N2 : MixedNode HCStates HCStates := (34,90355,76437)
theorem gc3Arc2 : MixedArc hcProfile hcProfile gc3N1 gc3N2 14 9 := by decide +kernel
def gc3N3 : MixedNode HCStates HCStates := (23,334318,76437)
theorem gc3Arc3 : MixedArc hcProfile hcProfile gc3N2 gc3N3 14 9 := by decide +kernel
def gc3N4 : MixedNode HCStates HCStates := (23,334245,76437)
theorem gc3Arc4 : MixedArc hcProfile hcProfile gc3N3 gc3N4 9 9 := by decide +kernel
def gc3N5 : MixedNode HCStates HCStates := (1,338522,76437)
theorem gc3Arc5 : MixedArc hcProfile hcProfile gc3N4 gc3N5 4 9 := by decide +kernel
def gc3N6 : MixedNode HCStates HCStates := (1,27278,91083)
theorem gc3Arc6 : MixedArc hcProfile hcProfile gc3N5 gc3N6 7 14 := by decide +kernel
def gc3N7 : MixedNode HCStates HCStates := (1,27278,335045)
theorem gc3Arc7 : MixedArc hcProfile hcProfile gc3N6 gc3N7 7 14 := by decide +kernel
theorem gc3Loop : MixedArc hcProfile hcProfile gc3N4 gc3N4 9 9 := by decide +kernel
def gc3Row : FinishRow := ⟨none,3⟩
theorem gc3Finish : gc3Row∈finishRows gc3N7.1.val 2 := by decide +kernel
def gc3U (n : Nat) : Word := ⟨([2,4,14,14,9]++List.replicate n 9)++[4,7,7],slotCenter 2⟩
def gc3V (n : Nat) : Word := ⟨(([4,9,9,9,9]++List.replicate n 9)++[9,14,14])++gc3Row.extra.toList,slotCenter 3⟩
theorem gc3Trace (n : Nat) : MixedTrace hcProfile hcProfile gc3N7 (gc3U n).pairs ((([4,9,9,9,9]++List.replicate n 9)++[9,14,14])) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gc3Arc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gc3Arc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 gc3Arc2
  have t4 := mixed_trace_more hcProfile hcProfile t3 gc3Arc3
  have t5 := mixed_trace_more hcProfile hcProfile t4 gc3Arc4
  have t6 := h3r_repeat_unit t5 gc3Loop n
  have t7 := mixed_trace_more hcProfile hcProfile t6 gc3Arc5
  have t8 := mixed_trace_more hcProfile hcProfile t7 gc3Arc6
  have t9 := mixed_trace_more hcProfile hcProfile t8 gc3Arc7
  simpa only [gc3U,List.append_assoc,List.append_nil] using t9
theorem gc3Family : H3RFamily gc3U gc3V growthCell3 growthCell4 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gc3Trace n) (2 : Fin 11) gc3Row gc3Finish
  exact ⟨hl,hx,rfl,hy,rfl⟩
theorem gc3Len (n : Nat) : (gc3U n).pairs.length=8+n := by
  simp [gc3U] <;> omega
def gc4N0 : MixedNode HCStates HCStates := (12,13343,35098)
theorem gc4Arc0 : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) gc4N0 4 9 := by decide +kernel
def gc4N1 : MixedNode HCStates HCStates := (12,76437,35098)
theorem gc4Arc1 : MixedArc hcProfile hcProfile gc4N0 gc4N1 9 9 := by decide +kernel
def gc4N2 : MixedNode HCStates HCStates := (34,91083,35098)
theorem gc4Arc2 : MixedArc hcProfile hcProfile gc4N1 gc4N2 14 9 := by decide +kernel
def gc4N3 : MixedNode HCStates HCStates := (23,335045,35098)
theorem gc4Arc3 : MixedArc hcProfile hcProfile gc4N2 gc4N3 14 9 := by decide +kernel
theorem gc4Loop : MixedArc hcProfile hcProfile gc4N1 gc4N1 9 9 := by decide +kernel
def gc4Row : FinishRow := ⟨none,6⟩
theorem gc4Finish : gc4Row∈finishRows gc4N3.1.val 3 := by decide +kernel
def gc4U (n : Nat) : Word := ⟨([4,9]++List.replicate n 9)++[14,14],slotCenter 3⟩
def gc4V (n : Nat) : Word := ⟨(([9,9]++List.replicate n 9)++[9,9])++gc4Row.extra.toList,slotCenter 6⟩
theorem gc4Trace (n : Nat) : MixedTrace hcProfile hcProfile gc4N3 (gc4U n).pairs ((([9,9]++List.replicate n 9)++[9,9])) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 gc4Arc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 gc4Arc1
  have t3 := h3r_repeat_unit t2 gc4Loop n
  have t4 := mixed_trace_more hcProfile hcProfile t3 gc4Arc2
  have t5 := mixed_trace_more hcProfile hcProfile t4 gc4Arc3
  simpa only [gc4U,List.append_assoc,List.append_nil] using t5
theorem gc4Family : H3RFamily gc4U gc4V growthCell4 growthCell0 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (gc4Trace n) (3 : Fin 11) gc4Row gc4Finish
  exact ⟨hl,hx,rfl,hy,rfl⟩
theorem gc4Len (n : Nat) : (gc4U n).pairs.length=4+n := by
  simp [gc4U] <;> omega
#print axioms growthCell0
#print axioms growthAllowed0
#print axioms growthCell1
#print axioms growthAllowed1
#print axioms growthCell2
#print axioms growthAllowed2
#print axioms growthCell3
#print axioms growthAllowed3
#print axioms growthCell4
#print axioms growthAllowed4
#print axioms gc0N0
#print axioms gc0Arc0
#print axioms gc0N1
#print axioms gc0Arc1
#print axioms gc0Loop
#print axioms gc0Row
#print axioms gc0Finish
#print axioms gc0U
#print axioms gc0V
#print axioms gc0Trace
#print axioms gc0Family
#print axioms gc0Len
#print axioms gc1N0
#print axioms gc1Arc0
#print axioms gc1N1
#print axioms gc1Arc1
#print axioms gc1N2
#print axioms gc1Arc2
#print axioms gc1N3
#print axioms gc1Arc3
#print axioms gc1Loop
#print axioms gc1Row
#print axioms gc1Finish
#print axioms gc1U
#print axioms gc1V
#print axioms gc1Trace
#print axioms gc1Family
#print axioms gc1Len
#print axioms gc2N0
#print axioms gc2Arc0
#print axioms gc2N1
#print axioms gc2Arc1
#print axioms gc2N2
#print axioms gc2Arc2
#print axioms gc2N3
#print axioms gc2Arc3
#print axioms gc2Loop
#print axioms gc2Row
#print axioms gc2Finish
#print axioms gc2U
#print axioms gc2V
#print axioms gc2Trace
#print axioms gc2Family
#print axioms gc2Len
#print axioms gc3N0
#print axioms gc3Arc0
#print axioms gc3N1
#print axioms gc3Arc1
#print axioms gc3N2
#print axioms gc3Arc2
#print axioms gc3N3
#print axioms gc3Arc3
#print axioms gc3N4
#print axioms gc3Arc4
#print axioms gc3N5
#print axioms gc3Arc5
#print axioms gc3N6
#print axioms gc3Arc6
#print axioms gc3N7
#print axioms gc3Arc7
#print axioms gc3Loop
#print axioms gc3Row
#print axioms gc3Finish
#print axioms gc3U
#print axioms gc3V
#print axioms gc3Trace
#print axioms gc3Family
#print axioms gc3Len
#print axioms gc4N0
#print axioms gc4Arc0
#print axioms gc4N1
#print axioms gc4Arc1
#print axioms gc4N2
#print axioms gc4Arc2
#print axioms gc4N3
#print axioms gc4Arc3
#print axioms gc4Loop
#print axioms gc4Row
#print axioms gc4Finish
#print axioms gc4U
#print axioms gc4V
#print axioms gc4Trace
#print axioms gc4Family
#print axioms gc4Len
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
