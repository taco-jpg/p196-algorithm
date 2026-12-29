import H3IncomingArcs
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Exact literal shared-carry full-HC paired graph for one distinct
    predecessor and two fixed targets. No graph completeness claim. -/

def h3iPred : FinalCell HCStates := (295996,0)
def h3iAlt : FinalCell HCStates := (308852,4)
def h3iRow : FinishRow := ⟨none,4⟩

def h3iInInOne (n : Nat) : List Nat := ([10,9,0,0]++List.replicate n 0)++[3]
def h3iOutInOne (n : Nat) : List Nat := ([1,0,10,0]++List.replicate n 0)++[3]
def h3iUInOne (n : Nat) : Word := ⟨h3iInInOne n,slotCenter 0⟩
def h3iVInOne (n : Nat) : Word := ⟨h3iOutInOne n,slotCenter 4⟩
theorem h3i_finInOne : h3iRow∈finishRows h3iNode5.1.val 0 := by decide +kernel
theorem h3i_traceInOne (n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode5 (h3iInInOne n) (h3iOutInOne n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc2
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc3
  have t5 := h3r_repeat_unit t4 h3iArc4 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3iArc5
  simpa only [h3iInInOne,h3iOutInOne,List.append_assoc,List.append_nil] using t6
theorem h3i_familyInOne : H3RFamily h3iUInOne h3iVInOne h3iPred h3X := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3i_traceInOne n) (0 : Fin 11) h3iRow h3i_finInOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3iUInOne,h3iVInOne,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h3iVInOne,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3iInInZero (n : Nat) : List Nat := ([10,2,7,3,0]++List.replicate n 0)++[3]
def h3iOutInZero (n : Nat) : List Nat := ([1,3,9,10,3]++List.replicate n 0)++[3]
def h3iUInZero (n : Nat) : Word := ⟨h3iInInZero n,slotCenter 0⟩
def h3iVInZero (n : Nat) : Word := ⟨h3iOutInZero n,slotCenter 4⟩
theorem h3i_finInZero : h3iRow∈finishRows h3iNode5.1.val 0 := by decide +kernel
theorem h3i_traceInZero (n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode5 (h3iInInZero n) (h3iOutInZero n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc6
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc7
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc8
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3iArc9
  have t6 := h3r_repeat_unit t5 h3iArc4 n
  have t7 := mixed_trace_more hcProfile hcProfile t6 h3iArc5
  simpa only [h3iInInZero,h3iOutInZero,List.append_assoc,List.append_nil] using t7
theorem h3i_familyInZero : H3RFamily h3iUInZero h3iVInZero h3iPred h3X := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3i_traceInZero n) (0 : Fin 11) h3iRow h3i_finInZero
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3iUInZero,h3iVInZero,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h3iVInZero,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3iInAltOne (n : Nat) : List Nat := ([10,18,0,0]++List.replicate n 0)++[3]
def h3iOutAltOne (n : Nat) : List Nat := ([1,10,9,0]++List.replicate n 0)++[3]
def h3iUAltOne (n : Nat) : Word := ⟨h3iInAltOne n,slotCenter 0⟩
def h3iVAltOne (n : Nat) : Word := ⟨h3iOutAltOne n,slotCenter 4⟩
theorem h3i_finAltOne : h3iRow∈finishRows h3iNode13.1.val 0 := by decide +kernel
theorem h3i_traceAltOne (n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode13 (h3iInAltOne n) (h3iOutAltOne n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc11
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc12
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc13
  have t5 := h3r_repeat_unit t4 h3iArc14 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3iArc15
  simpa only [h3iInAltOne,h3iOutAltOne,List.append_assoc,List.append_nil] using t6
theorem h3i_familyAltOne : H3RFamily h3iUAltOne h3iVAltOne h3iPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3i_traceAltOne n) (0 : Fin 11) h3iRow h3i_finAltOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3iUAltOne,h3iVAltOne,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h3iVAltOne,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3iInAltZero (n : Nat) : List Nat := ([10,18,3,0]++List.replicate n 0)++[3]
def h3iOutAltZero (n : Nat) : List Nat := ([1,10,12,3]++List.replicate n 0)++[3]
def h3iUAltZero (n : Nat) : Word := ⟨h3iInAltZero n,slotCenter 0⟩
def h3iVAltZero (n : Nat) : Word := ⟨h3iOutAltZero n,slotCenter 4⟩
theorem h3i_finAltZero : h3iRow∈finishRows h3iNode13.1.val 0 := by decide +kernel
theorem h3i_traceAltZero (n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode13 (h3iInAltZero n) (h3iOutAltZero n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc11
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc16
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc17
  have t5 := h3r_repeat_unit t4 h3iArc14 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3iArc15
  simpa only [h3iInAltZero,h3iOutAltZero,List.append_assoc,List.append_nil] using t6
theorem h3i_familyAltZero : H3RFamily h3iUAltZero h3iVAltZero h3iPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3i_traceAltZero n) (0 : Fin 11) h3iRow h3i_finAltZero
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3iUAltZero,h3iVAltZero,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h3iVAltZero,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

#print axioms h3i_finInOne
#print axioms h3i_traceInOne
#print axioms h3i_familyInOne
#print axioms h3i_finInZero
#print axioms h3i_traceInZero
#print axioms h3i_familyInZero
#print axioms h3i_finAltOne
#print axioms h3i_traceAltOne
#print axioms h3i_familyAltOne
#print axioms h3i_finAltZero
#print axioms h3i_traceAltZero
#print axioms h3i_familyAltZero
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
