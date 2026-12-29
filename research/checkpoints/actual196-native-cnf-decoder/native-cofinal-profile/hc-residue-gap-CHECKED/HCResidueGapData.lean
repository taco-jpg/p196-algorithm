import HCResidueRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

abbrev GapNode := Fin 45 × Fin 223 × Fin 223 × Fin 2
def gapAnc : List (Fin 223) := [0,9,10,11,12,13,15,16,17,41,42,43,44,45,46,47,48,49,50,51,52,95]
def gapHeadAnc : List (Fin 29) := [0,2,13]
def gapNodes : List GapNode := [
(0,0,0,0),
(26,11,4,1),
(38,11,4,1),
(4,43,6,0),
(16,43,6,0),
(5,44,6,0),
(17,44,6,0),
(6,45,6,0),
(18,45,6,0),
(7,46,6,0),
(19,46,6,0),
(8,47,18,0),
(20,47,18,0),
(25,10,6,0),
(37,10,6,0),
(26,51,6,0),
(38,51,6,0),
(27,12,6,0),
(39,12,6,0),
(28,13,6,0),
(40,13,6,0),
(29,52,18,0),
(41,52,18,0),
(2,41,6,1),
(14,41,6,1),
(3,42,6,1),
(15,42,6,1),
(4,43,6,1),
(16,43,6,1),
(5,44,6,1),
(17,44,6,1),
(6,45,6,1),
(18,45,6,1),
(7,46,6,1),
(19,46,6,1),
(8,47,6,1),
(20,47,6,1),
(9,48,6,1),
(21,48,6,1),
(24,9,6,1),
(36,9,6,1),
(25,10,6,1),
(37,10,6,1),
(26,51,6,1),
(38,51,6,1),
(27,12,6,1),
(39,12,6,1),
(28,13,6,1),
(40,13,6,1),
(29,52,6,1),
(41,52,6,1),
(30,15,6,1),
(42,15,6,1),
(5,44,18,1),
(17,44,18,1),
(26,51,18,1),
(38,51,18,1),
(33,50,6,1),
(35,50,6,1),
(2,41,6,0),
(14,41,6,0),
(3,42,6,0),
(15,42,6,0),
(8,47,6,0),
(20,47,6,0),
(9,48,6,0),
(21,48,6,0),
(10,49,6,0),
(22,49,6,0),
(11,95,6,0),
(13,95,22,0),
(24,9,6,0),
(36,9,6,0),
(29,52,6,0),
(41,52,6,0),
(30,15,6,0),
(42,15,6,0),
(31,16,6,0),
(43,16,6,0),
(32,17,6,0),
(44,17,6,0),
(33,50,6,0),
(35,50,6,0),
(10,49,6,1),
(22,49,6,1),
(11,95,6,1),
(13,95,22,1),
(31,16,6,1),
(43,16,6,1),
(32,17,6,1),
(44,17,6,1)
]
def gapFlip (p : Fin 2) : Fin 2 := if p=0 then 1 else 0

/-- Direct check of ALL original physical transitions out of an
    invariant node. Native vendor graph merely supplies proposed nodes;
    each original nextState is checked, with no completeness premise. -/
def GapStepGate (a : GapNode) : Prop :=
  ∀ s∈sourceViews a.1.val, ∀ q : Fin 19, ∀ b : Fin 2,
    Transition s q.val (nextState s q.val b.val) →
    (s.started=false → q.val=12) →
    compact.step a.2.1 q.val∈gapAnc →
    ∃ t∈gapNodes, nextState s q.val b.val∈sourceViews t.1.val ∧
      t.2.1=compact.step a.2.1 q.val ∧
      t.2.2.1=compact.step a.2.2.1 (emit s q.val b.val) ∧
      t.2.2.2=gapFlip a.2.2.2
instance gapDecStepGate (a : GapNode) : Decidable (GapStepGate a) := by
  unfold GapStepGate
  infer_instance

/-- Terminal property is checked directly against original Terminal and
    terminalCenter, not only the vendor's declared finish rows. -/
def GapTerminalGate (a : GapNode) : Prop :=
  a.2.1=47 → a.2.2.2=1 →
  ∀ s∈sourceViews a.1.val, Terminal s none →
    compact.final (compact.run a.2.2.1 (terminalExtra s none).toList) (terminalCenter s none)=true
instance gapDecTerminalGate (a : GapNode) : Decidable (GapTerminalGate a) := by
  unfold GapTerminalGate
  infer_instance

theorem gap_initial_mem : ((0,0,0,0) : GapNode)∈gapNodes := by decide +kernel
theorem gap_head_back : ∀ (a : Fin 29) (q : Fin 19),
    fullHead29.step a q.val∈gapHeadAnc → a∈gapHeadAnc := by decide +kernel
theorem gap_first_twelve : ∀ (q : Fin 19),
    compact.step compact.start q.val∈gapAnc →
    fullHead29.step fullHead29.start q.val∈gapHeadAnc → q.val=12 := by decide +kernel
theorem gap_terminal_all : ∀ a∈gapNodes, GapTerminalGate a := by decide +kernel
#print axioms gap_initial_mem
#print axioms gap_head_back
#print axioms gap_first_twelve
#print axioms gap_terminal_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
