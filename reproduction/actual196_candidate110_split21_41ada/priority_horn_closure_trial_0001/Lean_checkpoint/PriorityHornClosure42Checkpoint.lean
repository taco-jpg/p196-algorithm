import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core
import P196.FoldedDFAMonitor.SafetyRows

/-! Exact 42-state continuation after the closure-directed Horn trial.
The saved full product still has 3173 closure failures. This checkpoint asserts
only the original seed and Safety, and remains UNCOMPILED. P196 is unresolved. -/
namespace Agent104.DFASafety.NativeRefinements.PriorityHornClosure42Checkpoint
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def transitions : List (List (Fin 42)) := [
  [1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 8, 10, 14],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 7, 3, 3, 8, 5, 8, 15, 16, 7, 8, 11, 5, 5, 11, 17, 5, 3, 11],
  [3, 3, 5, 5, 13, 5, 18, 5, 3, 16, 12, 19, 11, 5, 17, 20, 5, 5, 6],
  [3, 5, 5, 3, 3, 5, 2, 5, 6, 5, 9, 3, 3, 13, 5, 6, 6, 5, 5],
  [3, 5, 6, 5, 6, 3, 6, 5, 6, 5, 11, 3, 17, 21, 11, 5, 5, 19, 5],
  [18, 5, 3, 13, 5, 13, 6, 5, 6, 5, 20, 5, 22, 19, 8, 11, 5, 5, 6],
  [6, 5, 6, 6, 13, 5, 6, 22, 5, 23, 6, 6, 24, 25, 19, 11, 19, 5, 5],
  [5, 13, 3, 18, 5, 13, 5, 5, 3, 5, 11, 5, 8, 3, 19, 26, 11, 6, 13],
  [3, 27, 11, 8, 5, 5, 7, 17, 22, 10, 5, 6, 8, 6, 11, 11, 3, 13, 6],
  [6, 6, 5, 28, 29, 26, 29, 6, 6, 30, 13, 11, 6, 31, 5, 5, 32, 13, 6],
  [3, 14, 11, 11, 14, 28, 33, 21, 33, 5, 5, 13, 13, 13, 33, 13, 6, 8, 14],
  [6, 33, 6, 6, 6, 11, 5, 29, 6, 6, 14, 6, 6, 6, 6, 5, 6, 6, 6],
  [3, 3, 13, 13, 13, 13, 7, 13, 6, 15, 13, 11, 5, 14, 14, 5, 28, 18, 3],
  [5, 33, 6, 23, 19, 5, 11, 33, 13, 19, 6, 14, 6, 6, 15, 6, 33, 13, 6],
  [13, 6, 6, 18, 6, 6, 6, 6, 2, 6, 6, 20, 26, 6, 6, 34, 26, 6, 6],
  [6, 6, 6, 6, 6, 6, 7, 6, 13, 13, 19, 28, 7, 8, 8, 24, 13, 28, 6],
  [13, 6, 13, 26, 21, 6, 6, 6, 19, 18, 33, 5, 5, 6, 6, 6, 6, 21, 6],
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 13, 21, 6, 6, 6, 13, 29, 24, 6, 6],
  [31, 21, 33, 6, 9, 6, 24, 10, 13, 31, 6, 6, 6, 26, 13, 29, 11, 6, 6],
  [6, 6, 6, 6, 34, 30, 6, 6, 21, 24, 21, 6, 11, 13, 35, 26, 6, 6, 13],
  [6, 6, 6, 6, 33, 6, 6, 13, 33, 19, 6, 10, 6, 6, 6, 6, 6, 6, 6],
  [22, 6, 6, 13, 36, 6, 13, 36, 6, 3, 30, 6, 13, 6, 21, 6, 11, 6, 6],
  [6, 18, 6, 6, 18, 13, 6, 6, 6, 6, 13, 6, 6, 18, 6, 6, 6, 6, 6],
  [6, 15, 6, 6, 6, 25, 30, 31, 26, 24, 19, 6, 6, 13, 6, 17, 6, 10, 34],
  [15, 1, 6, 6, 6, 37, 6, 29, 6, 34, 6, 6, 6, 6, 21, 6, 1, 20, 37],
  [6, 35, 21, 8, 33, 6, 18, 6, 11, 37, 6, 10, 13, 6, 6, 6, 21, 6, 17],
  [6, 5, 6, 6, 6, 12, 28, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6],
  [7, 26, 24, 6, 6, 29, 11, 29, 6, 6, 6, 20, 6, 19, 33, 5, 6, 33, 6],
  [14, 6, 6, 7, 6, 21, 35, 6, 6, 13, 13, 35, 19, 6, 6, 37, 6, 6, 6],
  [1, 13, 6, 31, 24, 6, 38, 6, 6, 13, 6, 13, 6, 6, 1, 6, 1, 6, 6],
  [6, 29, 29, 6, 6, 6, 30, 39, 6, 15, 35, 6, 21, 6, 25, 6, 6, 21, 6],
  [1, 36, 40, 1, 1, 6, 32, 16, 32, 6, 1, 6, 1, 6, 1, 1, 1, 1, 1],
  [13, 21, 20, 19, 34, 23, 18, 13, 6, 6, 6, 26, 15, 6, 6, 19, 23, 6, 6],
  [1, 34, 1, 21, 6, 28, 35, 2, 29, 6, 24, 17, 1, 6, 13, 1, 6, 1, 32],
  [15, 33, 6, 24, 6, 1, 6, 6, 21, 25, 41, 21, 1, 34, 29, 6, 1, 1, 1],
  [1, 6, 32, 36, 1, 6, 6, 3, 6, 40, 6, 6, 18, 1, 29, 1, 1, 1, 1],
  [1, 13, 6, 24, 1, 33, 6, 22, 25, 6, 6, 29, 33, 25, 38, 1, 6, 1, 21],
  [1, 33, 1, 1, 1, 1, 6, 22, 1, 9, 26, 35, 1, 31, 1, 1, 13, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 33, 28, 29, 1, 1, 1, 1, 6, 1, 6, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 40, 1, 37, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 33, 34, 21, 1, 1, 37, 1, 7, 1, 1, 1, 1, 1]
]

def terminals : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false],
  [false, true, false, true, false, false, false, false, false, false, true],
  [false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, true, true, false, true, true, false],
  [false, false, false, false, false, true, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, true, false, false, false],
  [false, false, true, true, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false]
]

def delta (a : Fin 42) (q : Fin 19) : Fin 42 :=
  (transitions.getD a.val []).getD q.val 0

def booleanModel : BooleanDFA 42 where
  positive := by decide
  d a q b := decide (delta a q = b)
  f a c := (terminals.getD a.val []).getD c.val false

def model : DFA 42 := booleanModel.toDFA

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
  [false, true, false, true],
  [false, true, false, true],
  [false, true, true, true],
  [false, true, false, true],
  [false, true, true, true],
  [false, true, true, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, true, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, true, true, true],
  [false, false, true, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, true, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, false, false, true]
]

def safetyRows (a : Fin 42) (m : Agent104.DFASafety.MonitorState) : Bool :=
  let slot := match m with | .m0 => 0 | .m1 => 1 | .m2 => 2 | .m3 => 3
  (safetyTable.getD a.val []).getD slot false

theorem safety_rows_checked :
    Agent104.DFASafety.checkSafetyRows booleanModel safetyRows = true := by
  decide +kernel

theorem safe : Agent104.DFASafety.FinitePrefixCertificate.Safe model := by
  exact Agent104.DFASafety.safety_rows_sound booleanModel safetyRows
    safety_rows_checked one_hot

theorem accepts_actual196_seed : model.accepts ⟨[7], some 18⟩ := by
  unfold DFA.accepts
  decide +kernel

#print axioms safe
#print axioms accepts_actual196_seed
end Agent104.DFASafety.NativeRefinements.PriorityHornClosure42Checkpoint
