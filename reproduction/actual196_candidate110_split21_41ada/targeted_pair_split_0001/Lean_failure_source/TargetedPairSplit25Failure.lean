import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core
import P196.FoldedDFAMonitor.SafetyRows

/-! Exact failed 25-state residual refinement. The original seed and Safety remain,
while the displayed three necessary-negative inputs are still accepted.
The complete requested finite check failed; no Closed or P196 claim is made.
All declarations are UNCOMPILED until the separate Root gate. -/
namespace Agent104.DFASafety.NativeRefinements.TargetedPairSplit25Failure0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def transitions : List (List (Fin 25)) := [
  [1, 2, 2, 2, 3, 23, 5, 1, 5, 6, 7, 8, 5, 9, 5, 10, 5, 9, 8],
  [1, 5, 5, 5, 5, 5, 1, 6, 1, 3, 5, 5, 9, 5, 11, 3, 10, 5, 1],
  [5, 5, 5, 5, 12, 5, 3, 12, 3, 3, 3, 5, 5, 5, 5, 13, 5, 5, 5],
  [5, 5, 5, 5, 5, 5, 5, 3, 6, 5, 5, 14, 9, 5, 5, 5, 5, 5, 1],
  [5, 5, 5, 5, 1, 5, 5, 1, 1, 5, 7, 10, 1, 1, 5, 1, 1, 1, 0],
  [1, 5, 1, 5, 1, 5, 1, 5, 5, 1, 14, 5, 3, 15, 9, 1, 9, 1, 5],
  [11, 3, 5, 11, 5, 5, 5, 5, 1, 3, 1, 10, 1, 5, 5, 10, 9, 1, 1],
  [1, 0, 1, 1, 1, 1, 16, 9, 10, 11, 1, 0, 1, 1, 0, 0, 0, 10, 0],
  [10, 5, 1, 5, 0, 1, 0, 17, 0, 9, 1, 1, 0, 1, 1, 5, 1, 0, 0],
  [10, 17, 10, 10, 15, 5, 18, 0, 10, 19, 10, 1, 1, 3, 1, 1, 1, 1, 1],
  [10, 10, 1, 10, 9, 5, 14, 10, 0, 14, 5, 5, 1, 10, 10, 10, 10, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 0, 1, 20, 1, 20],
  [1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 21, 0, 0, 1, 0, 20, 0, 20],
  [0, 1, 1, 22, 20, 20, 0, 0, 20, 1, 20, 0, 20, 20, 20, 20, 20, 20, 20],
  [0, 0, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 22, 0, 1, 0, 1, 20],
  [20, 1, 1, 1, 0, 20, 10, 10, 0, 14, 1, 1, 1, 1, 1, 1, 1, 1, 20],
  [20, 0, 1, 0, 20, 20, 20, 1, 1, 1, 1, 1, 1, 1, 14, 0, 20, 20, 20],
  [1, 20, 1, 20, 1, 0, 20, 10, 1, 20, 20, 0, 6, 20, 1, 0, 20, 20, 20],
  [20, 20, 20, 1, 20, 20, 20, 1, 0, 0, 20, 0, 20, 1, 0, 1, 20, 0, 0],
  [20, 10, 1, 20, 20, 1, 20, 20, 1, 17, 1, 20, 1, 0, 1, 20, 20, 20, 20],
  [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20],
  [20, 20, 1, 0, 20, 20, 1, 1, 20, 20, 0, 20, 20, 20, 20, 20, 20, 20, 20],
  [20, 1, 15, 20, 20, 20, 20, 1, 20, 20, 0, 20, 0, 20, 20, 20, 20, 20, 20],
  [5, 5, 5, 5, 1, 5, 5, 24, 1, 5, 7, 10, 1, 1, 5, 1, 1, 1, 0],
  [1, 5, 5, 5, 5, 5, 1, 6, 1, 3, 5, 5, 9, 5, 11, 3, 10, 5, 1]
]

def terminals : List (List Bool) := [
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false]
]

def delta (a : Fin 25) (q : Fin 19) : Fin 25 :=
  (transitions.getD a.val []).getD q.val 0

def booleanModel : BooleanDFA 25 where
  positive := by decide
  d a q b := decide (delta a q = b)
  f a c := (terminals.getD a.val []).getD c.val false

def model : DFA 25 := booleanModel.toDFA

theorem one_hot : booleanModel.OneHot := by
  intro a q
  refine ⟨delta a q, ?_, ?_⟩
  · change decide (delta a q = delta a q) = true
    simp
  · intro c hc
    change decide (delta a q = c) = true at hc
    exact (of_decide_eq_true hc).symm

def safetyTable : List (List Bool) := [
  [true, false, false, true],
  [false, true, true, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, true, true, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, false, true, true],
  [false, false, false, true],
  [false, false, true, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, true, false, true]
]

def safetyRows (a : Fin 25) (m : Agent104.DFASafety.MonitorState) : Bool :=
  let slot := match m with | .m0 => 0 | .m1 => 1 | .m2 => 2 | .m3 => 3
  (safetyTable.getD a.val []).getD slot false

theorem safety_rows_checked :
    Agent104.DFASafety.checkSafetyRows booleanModel safetyRows = true := by
  decide +kernel

theorem safe : Agent104.DFASafety.FinitePrefixCertificate.Safe model := by
  exact Agent104.DFASafety.safety_rows_sound booleanModel safetyRows
    safety_rows_checked one_hot

def accepted (w : Word) : Bool := model.final (model.run model.start w.pairs) w.center

def stillAcceptedNegativeInputs : List Word := [
  ⟨[1, 7, 13], none⟩,
  ⟨[2, 15, 7], none⟩,
  ⟨[5, 10, 15], none⟩
]

theorem displayed_finite_obstructions_accepted :
    stillAcceptedNegativeInputs.all accepted = true := by
  decide +kernel

theorem rejects_new_head : ¬ model.accepts ⟨[5, 7], some 18⟩ := by
  unfold DFA.accepts
  decide +kernel

theorem accepts_actual196_seed : model.accepts ⟨[7], some 18⟩ := by
  unfold DFA.accepts
  decide +kernel

#print axioms safe
#print axioms displayed_finite_obstructions_accepted
#print axioms rejects_new_head
#print axioms accepts_actual196_seed
end Agent104.DFASafety.NativeRefinements.TargetedPairSplit25Failure0001
