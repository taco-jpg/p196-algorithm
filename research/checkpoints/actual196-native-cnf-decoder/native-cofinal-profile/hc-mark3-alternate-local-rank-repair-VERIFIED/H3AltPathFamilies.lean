import H3AltPathArcs
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Literal original full-HC paired edges for the selected alternate
    source and one small downstream local path. Not a full cover. -/

def h3aDeniedZero : FinalCell HCStates := (99037,7)
def h3aCell1 : FinalCell HCStates := (342943,7)
def h3aCell2 : FinalCell HCStates := (95798,3)
def h3aDeniedOne : FinalCell HCStates := (468654,6)

def h3aInGZero (n : Nat) : List Nat := ([1,10,1]++List.replicate n 0)++[]
def h3aOutGZero (n : Nat) : List Nat := ([3,0,3]++List.replicate n 0)++[]
def h3aRowGZero : FinishRow := ⟨none,7⟩
def h3aUGZero (n : Nat) : Word := ⟨h3aInGZero n,slotCenter 4⟩
def h3aVGZero (n : Nat) : Word := ⟨h3aOutGZero n,slotCenter 7⟩
theorem h3a_finGZero : h3aRowGZero∈finishRows h3aN3.1.val 4 := by decide +kernel
theorem h3a_traceGZero (n : Nat) :
    MixedTrace hcProfile hcProfile h3aN3 (h3aInGZero n) (h3aOutGZero n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3aArc2
  have t4 := h3r_repeat_unit t3 h3aArc3 n
  simpa only [h3aInGZero,h3aOutGZero,List.append_assoc,List.append_nil] using t4
theorem h3a_familyGZero : H3RFamily h3aUGZero h3aVGZero h3iAlt h3aDeniedZero := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3a_traceGZero n) (4 : Fin 11) h3aRowGZero h3a_finGZero
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3aUGZero,h3aVGZero,h3aRowGZero,Option.toList,List.append_nil] using hl
  · simpa only [h3aVGZero,h3aRowGZero,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3aInGOne (n : Nat) : List Nat := ([1,10,3]++List.replicate n 4)++[]
def h3aOutGOne (n : Nat) : List Nat := ([3,0,7]++List.replicate n 8)++[]
def h3aRowGOne : FinishRow := ⟨none,7⟩
def h3aUGOne (n : Nat) : Word := ⟨h3aInGOne n,slotCenter 4⟩
def h3aVGOne (n : Nat) : Word := ⟨h3aOutGOne n,slotCenter 7⟩
theorem h3a_finGOne : h3aRowGOne∈finishRows h3aN4.1.val 4 := by decide +kernel
theorem h3a_traceGOne (n : Nat) :
    MixedTrace hcProfile hcProfile h3aN4 (h3aInGOne n) (h3aOutGOne n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3aArc4
  have t4 := h3r_repeat_unit t3 h3aArc5 n
  simpa only [h3aInGOne,h3aOutGOne,List.append_assoc,List.append_nil] using t4
theorem h3a_familyGOne : H3RFamily h3aUGOne h3aVGOne h3iAlt h3aCell1 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3a_traceGOne n) (4 : Fin 11) h3aRowGOne h3a_finGOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3aUGOne,h3aVGOne,h3aRowGOne,Option.toList,List.append_nil] using hl
  · simpa only [h3aVGOne,h3aRowGOne,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3aInNext (n : Nat) : List Nat := ([3,0,7,8]++List.replicate n 8)++[8]
def h3aOutNext (n : Nat) : List Nat := ([6,0,14,16]++List.replicate n 16)++[17]
def h3aRowNext : FinishRow := ⟨none,3⟩
def h3aUNext (n : Nat) : Word := ⟨h3aInNext n,slotCenter 7⟩
def h3aVNext (n : Nat) : Word := ⟨h3aOutNext n,slotCenter 3⟩
theorem h3a_finNext : h3aRowNext∈finishRows h3aN9.1.val 7 := by decide +kernel
theorem h3a_traceNext (n : Nat) :
    MixedTrace hcProfile hcProfile h3aN9 (h3aInNext n) (h3aOutNext n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc6
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc7
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3aArc8
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3aArc9
  have t5 := h3r_repeat_unit t4 h3aArc10 n
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3aArc11
  simpa only [h3aInNext,h3aOutNext,List.append_assoc,List.append_nil] using t6
theorem h3a_familyNext : H3RFamily h3aUNext h3aVNext h3aCell1 h3aCell2 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3a_traceNext n) (7 : Fin 11) h3aRowNext h3a_finNext
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3aUNext,h3aVNext,h3aRowNext,Option.toList,List.append_nil] using hl
  · simpa only [h3aVNext,h3aRowNext,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3aInEven (n : Nat) : List Nat := ([6,5,4]++repeatPair 5 4 n)++[0,10,17]
def h3aOutEven (n : Nat) : List Nat := ([12,10,8]++repeatPair 10 8 n)++[1,1,15]
def h3aRowEven : FinishRow := ⟨none,6⟩
def h3aUEven (n : Nat) : Word := ⟨h3aInEven n,slotCenter 3⟩
def h3aVEven (n : Nat) : Word := ⟨h3aOutEven n,slotCenter 6⟩
theorem h3a_finEven : h3aRowEven∈finishRows h3aN15.1.val 3 := by decide +kernel
theorem h3a_traceEven (n : Nat) :
    MixedTrace hcProfile hcProfile h3aN15 (h3aInEven n) (h3aOutEven n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc12
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc13
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3aArc14
  have t4 := h3r_repeat_pair t3 h3aArc15 h3aArc14 n
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3aArc16
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3aArc17
  have t7 := mixed_trace_more hcProfile hcProfile t6 h3aArc18
  simpa only [h3aInEven,h3aOutEven,List.append_assoc,List.append_nil] using t7
theorem h3a_familyEven : H3RFamily h3aUEven h3aVEven h3aCell2 h3aDeniedOne := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3a_traceEven n) (3 : Fin 11) h3aRowEven h3a_finEven
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3aUEven,h3aVEven,h3aRowEven,Option.toList,List.append_nil] using hl
  · simpa only [h3aVEven,h3aRowEven,Option.toList,List.append_nil,DFA.run_nil] using hy

def h3aInOdd (n : Nat) : List Nat := ([6,5]++repeatPair 4 5 n)++[8,10,17]
def h3aOutOdd (n : Nat) : List Nat := ([12,10]++repeatPair 8 10 n)++[17,1,15]
def h3aRowOdd : FinishRow := ⟨none,6⟩
def h3aUOdd (n : Nat) : Word := ⟨h3aInOdd n,slotCenter 3⟩
def h3aVOdd (n : Nat) : Word := ⟨h3aOutOdd n,slotCenter 6⟩
theorem h3a_finOdd : h3aRowOdd∈finishRows h3aN15.1.val 3 := by decide +kernel
theorem h3a_traceOdd (n : Nat) :
    MixedTrace hcProfile hcProfile h3aN15 (h3aInOdd n) (h3aOutOdd n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc12
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc13
  have t3 := h3r_repeat_pair t2 h3aArc14 h3aArc15 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3aArc19
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3aArc20
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3aArc21
  simpa only [h3aInOdd,h3aOutOdd,List.append_assoc,List.append_nil] using t6
theorem h3a_familyOdd : H3RFamily h3aUOdd h3aVOdd h3aCell2 h3aDeniedOne := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3a_traceOdd n) (3 : Fin 11) h3aRowOdd h3a_finOdd
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3aUOdd,h3aVOdd,h3aRowOdd,Option.toList,List.append_nil] using hl
  · simpa only [h3aVOdd,h3aRowOdd,Option.toList,List.append_nil,DFA.run_nil] using hy

#print axioms h3a_finGZero
#print axioms h3a_traceGZero
#print axioms h3a_familyGZero
#print axioms h3a_finGOne
#print axioms h3a_traceGOne
#print axioms h3a_familyGOne
#print axioms h3a_finNext
#print axioms h3a_traceNext
#print axioms h3a_familyNext
#print axioms h3a_finEven
#print axioms h3a_traceEven
#print axioms h3a_familyEven
#print axioms h3a_finOdd
#print axioms h3a_traceOdd
#print axioms h3a_familyOdd
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
