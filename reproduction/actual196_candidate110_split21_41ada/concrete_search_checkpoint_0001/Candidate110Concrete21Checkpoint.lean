import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core
import P196.FoldedDFAMonitor.SafetyRows

/-! A concrete 21-state search checkpoint, not an invariant certificate.
The fixed machine accepts the actual196 seed and the retained finite positives,
rejects the finite negatives, and has a concrete global safety certificate.
Its original all-width closure fails at the exact displayed successor.
All theorem bodies below remain UNCOMPILED until the separate Root gate.
Previously accepted lower-bound and sample proofs are not reproduced. -/
namespace Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def transitions : List (List (Fin 21)) := [
  [14, 16, 12, 12, 15, 11, 18, 9, 8, 13, 12, 9, 1, 5, 8, 17, 3, 17, 1],
  [0, 20, 17, 10, 20, 10, 7, 3, 1, 7, 1, 1, 1, 13, 0, 14, 19, 19, 3],
  [2, 16, 12, 0, 1, 3, 8, 7, 17, 10, 1, 8, 0, 7, 0, 6, 17, 19, 19],
  [4, 3, 19, 9, 20, 1, 16, 14, 4, 0, 3, 10, 16, 19, 7, 3, 4, 19, 17],
  [13, 0, 12, 8, 16, 0, 13, 14, 4, 15, 7, 0, 19, 4, 1, 10, 10, 7, 10],
  [19, 2, 16, 4, 16, 0, 16, 20, 10, 18, 18, 1, 7, 19, 16, 10, 19, 10, 3],
  [1, 1, 10, 0, 20, 19, 10, 3, 7, 11, 1, 4, 19, 7, 15, 14, 0, 2, 3],
  [7, 10, 16, 6, 2, 10, 2, 8, 1, 10, 20, 19, 2, 12, 19, 8, 17, 10, 10],
  [13, 8, 4, 8, 11, 8, 13, 8, 13, 4, 7, 19, 2, 13, 5, 7, 20, 7, 0],
  [4, 4, 16, 16, 9, 18, 0, 4, 4, 15, 19, 14, 2, 16, 20, 9, 10, 2, 2],
  [19, 20, 16, 0, 10, 2, 10, 17, 20, 11, 1, 4, 7, 20, 6, 14, 18, 16, 0],
  [16, 4, 4, 9, 9, 9, 12, 18, 4, 9, 17, 20, 1, 6, 7, 1, 2, 1, 2],
  [14, 14, 12, 9, 8, 18, 14, 9, 9, 18, 17, 18, 0, 8, 13, 7, 15, 3, 2],
  [18, 4, 13, 4, 11, 9, 15, 18, 4, 14, 6, 0, 1, 2, 15, 18, 5, 8, 18],
  [4, 18, 18, 8, 0, 8, 13, 18, 4, 8, 1, 1, 19, 15, 2, 4, 7, 8, 19],
  [9, 14, 4, 11, 9, 18, 11, 0, 9, 11, 15, 2, 1, 8, 1, 1, 5, 7, 2],
  [16, 9, 11, 12, 4, 0, 9, 8, 4, 4, 1, 8, 7, 7, 13, 3, 14, 9, 6],
  [10, 16, 3, 18, 16, 8, 17, 10, 10, 20, 16, 8, 7, 20, 3, 10, 20, 19, 17],
  [0, 9, 14, 18, 4, 4, 15, 11, 9, 18, 1, 1, 1, 10, 7, 9, 2, 1, 1],
  [19, 19, 18, 7, 8, 18, 20, 17, 0, 1, 20, 17, 8, 17, 10, 5, 7, 1, 0],
  [1, 1, 9, 0, 19, 19, 5, 13, 5, 11, 15, 4, 19, 7, 5, 14, 0, 2, 3]
]

def terminals : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, true, false],
  [false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, false, false, false]
]

def delta (a : Fin 21) (q : Fin 19) : Fin 21 :=
  (transitions.getD a.val []).getD q.val 0

def booleanModel : BooleanDFA 21 where
  positive := by decide
  d a q b := decide (delta a q = b)
  f a c := (terminals.getD a.val []).getD c.val false

def model : DFA 21 := booleanModel.toDFA

theorem one_hot : booleanModel.OneHot := by
  intro a q
  refine ⟨delta a q, ?_, ?_⟩
  · change decide (delta a q = delta a q) = true
    simp
  · intro c hc
    change decide (delta a q = c) = true at hc
    exact (of_decide_eq_true hc).symm

def safetyTable : List (List Bool) := [
  [true, true, true, true],
  [false, false, true, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, true, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, true, true, true],
  [false, false, false, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, true, true, true],
  [false, true, true, true],
  [false, true, false, true],
  [false, true, false, true],
  [false, false, false, true],
  [false, true, true, true],
  [false, false, false, true],
  [false, false, false, true]
]

def safetyRows (a : Fin 21) (m : Agent104.DFASafety.MonitorState) : Bool :=
  let slot := match m with | .m0 => 0 | .m1 => 1 | .m2 => 2 | .m3 => 3
  (safetyTable.getD a.val []).getD slot false

theorem safety_rows_checked :
    Agent104.DFASafety.checkSafetyRows booleanModel safetyRows = true := by
  decide +kernel

theorem safe : Agent104.DFASafety.FinitePrefixCertificate.Safe model := by
  exact Agent104.DFASafety.safety_rows_sound booleanModel safetyRows
    safety_rows_checked one_hot

def positiveSamples : List Word := [
  ⟨[7], some 18⟩,
  ⟨[15], some 16⟩,
  ⟨[6, 13], none⟩,
  ⟨[13, 7], none⟩,
  ⟨[4, 11], some 14⟩,
  ⟨[9, 3], some 10⟩,
  ⟨[18, 7], some 0⟩,
  ⟨[9, 16, 7], none⟩,
  ⟨[10, 6, 14], some 14⟩,
  ⟨[1, 7, 11, 10], none⟩,
  ⟨[2, 15, 3, 2], none⟩,
  ⟨[5, 10, 7, 4], none⟩,
  ⟨[11, 0, 15, 8], none⟩,
  ⟨[2, 2, 6, 14], some 16⟩,
  ⟨[4, 4, 13, 9], some 14⟩,
  ⟨[8, 9, 7, 0], some 10⟩,
  ⟨[16, 18, 14, 1], some 0⟩,
  ⟨[7, 16, 14, 6, 1], none⟩,
  ⟨[15, 13, 9, 13, 2], none⟩,
  ⟨[6, 10, 4, 4, 6], some 4⟩
]

def negativeSamples : List Word := [
  ⟨[2, 15, 2], none⟩,
  ⟨[1, 7, 11, 2], none⟩,
  ⟨[1, 7, 2], none⟩,
  ⟨[10, 6, 2], none⟩,
  ⟨[10, 2], none⟩,
  ⟨[18, 2], none⟩,
  ⟨[2], none⟩,
  ⟨[9, 3, 2], none⟩,
  ⟨[9, 2], none⟩,
  ⟨[2, 15, 3], some 0⟩,
  ⟨[4, 2], none⟩,
  ⟨[6, 2], none⟩,
  ⟨[7, 2], none⟩,
  ⟨[15, 2], none⟩,
  ⟨[1, 2], none⟩,
  ⟨[2, 15, 3], some 14⟩,
  ⟨[2, 15, 3, 7], none⟩,
  ⟨[5, 2], none⟩,
  ⟨[2, 15, 3], none⟩,
  ⟨[1, 7, 11, 3, 2], none⟩,
  ⟨[1, 7, 3, 2], none⟩,
  ⟨[10, 6, 3, 2], none⟩,
  ⟨[10, 3, 2], none⟩,
  ⟨[2, 15, 7], some 0⟩,
  ⟨[3, 2], none⟩,
  ⟨[9, 3, 3, 2], none⟩,
  ⟨[2, 15], some 0⟩,
  ⟨[4, 3, 2], none⟩,
  ⟨[6, 3, 2], none⟩,
  ⟨[7, 3, 2], none⟩,
  ⟨[15, 3, 2], none⟩,
  ⟨[1, 3, 2], none⟩,
  ⟨[2, 15], some 14⟩,
  ⟨[9, 16, 3, 2], none⟩,
  ⟨[5, 3, 2], none⟩,
  ⟨[2, 15], none⟩,
  ⟨[1, 7, 10], none⟩,
  ⟨[10, 6, 10], none⟩,
  ⟨[10, 10], none⟩,
  ⟨[18, 10], none⟩,
  ⟨[10], none⟩,
  ⟨[1, 7, 11], some 10⟩,
  ⟨[9, 10], none⟩,
  ⟨[1, 7, 11], some 0⟩,
  ⟨[4, 10], none⟩,
  ⟨[6, 10], none⟩,
  ⟨[7, 10], none⟩,
  ⟨[15, 10], none⟩,
  ⟨[1, 10], none⟩,
  ⟨[1, 7, 11], some 14⟩,
  ⟨[1, 7, 11, 7], none⟩,
  ⟨[5, 10], none⟩,
  ⟨[2, 15, 3, 2, 10], none⟩,
  ⟨[10, 6, 11, 10], none⟩,
  ⟨[10, 11, 10], none⟩,
  ⟨[1, 7, 7], some 0⟩,
  ⟨[11, 10], none⟩,
  ⟨[1, 7], some 10⟩,
  ⟨[9, 11, 10], none⟩,
  ⟨[1, 7], some 0⟩,
  ⟨[4, 11, 10], none⟩,
  ⟨[6, 11, 10], none⟩,
  ⟨[7, 11, 10], none⟩,
  ⟨[15, 11, 10], none⟩,
  ⟨[1, 11, 10], none⟩,
  ⟨[1, 7], some 14⟩,
  ⟨[1, 7, 7], none⟩,
  ⟨[5, 11, 10], none⟩,
  ⟨[1, 7], none⟩,
  ⟨[10, 14], some 14⟩,
  ⟨[10, 6, 7], some 0⟩,
  ⟨[10, 6, 1, 7, 11, 10], none⟩,
  ⟨[10, 6], some 10⟩,
  ⟨[10, 6, 3], some 10⟩,
  ⟨[10, 6], some 0⟩,
  ⟨[10, 6, 11], some 14⟩,
  ⟨[6, 14], some 14⟩,
  ⟨[7, 14], some 14⟩,
  ⟨[15, 14], some 14⟩,
  ⟨[1, 14], some 14⟩,
  ⟨[10, 6], some 14⟩,
  ⟨[9, 16, 14], some 14⟩,
  ⟨[5, 14], some 14⟩,
  ⟨[10, 6], none⟩,
  ⟨[10, 7], some 0⟩,
  ⟨[10, 4, 11], some 14⟩,
  ⟨[10], some 10⟩,
  ⟨[10, 3], some 10⟩,
  ⟨[10], some 0⟩,
  ⟨[10, 11], some 14⟩,
  ⟨[10, 13], none⟩,
  ⟨[10], some 18⟩,
  ⟨[10], some 16⟩,
  ⟨[10, 7, 11, 10], none⟩,
  ⟨[10], some 14⟩,
  ⟨[10, 7], none⟩,
  ⟨[5, 6, 14], some 14⟩,
  ⟨[7], some 0⟩,
  ⟨[9, 3, 7], some 0⟩,
  ⟨[9, 7], some 0⟩,
  ⟨[18], some 0⟩,
  ⟨[4, 7], some 0⟩,
  ⟨[6, 7], some 0⟩,
  ⟨[7, 7], some 0⟩,
  ⟨[15, 7], some 0⟩,
  ⟨[18], some 14⟩,
  ⟨[18, 7], none⟩,
  ⟨[5, 7], some 0⟩,
  ⟨[18], none⟩,
  ⟨[], some 10⟩,
  ⟨[3], some 10⟩,
  ⟨[18, 7, 7], some 18⟩,
  ⟨[11], some 14⟩,
  ⟨[13], none⟩,
  ⟨[], some 18⟩,
  ⟨[], some 16⟩,
  ⟨[1, 10, 6, 14], some 14⟩,
  ⟨[], some 14⟩,
  ⟨[7], none⟩,
  ⟨[5, 15], some 16⟩,
  ⟨[2, 15, 3, 2, 7], some 18⟩,
  ⟨[9], some 10⟩,
  ⟨[9, 3], some 0⟩,
  ⟨[4], some 10⟩,
  ⟨[6], some 10⟩,
  ⟨[7], some 10⟩,
  ⟨[15], some 10⟩,
  ⟨[1], some 10⟩,
  ⟨[10, 6, 14], some 10⟩,
  ⟨[9, 3, 7], none⟩,
  ⟨[5], some 10⟩,
  ⟨[9, 3], none⟩,
  ⟨[9], some 0⟩,
  ⟨[4, 3], some 10⟩,
  ⟨[9, 13], none⟩,
  ⟨[9], some 18⟩,
  ⟨[15, 3], some 10⟩,
  ⟨[1, 3], some 10⟩,
  ⟨[9], some 14⟩,
  ⟨[9, 7], none⟩,
  ⟨[5, 3], some 10⟩,
  ⟨[9], none⟩,
  ⟨[4], some 0⟩,
  ⟨[6], some 0⟩,
  ⟨[15], some 0⟩,
  ⟨[1], some 0⟩,
  ⟨[18, 7], some 14⟩,
  ⟨[18, 7, 7], none⟩,
  ⟨[5], some 0⟩,
  ⟨[4, 13], none⟩,
  ⟨[7, 11], some 14⟩,
  ⟨[15, 11], some 14⟩,
  ⟨[1, 11], some 14⟩,
  ⟨[4], some 14⟩,
  ⟨[4, 7], none⟩,
  ⟨[5, 11], some 14⟩,
  ⟨[4], none⟩,
  ⟨[6], some 18⟩,
  ⟨[6], some 16⟩,
  ⟨[1, 13], none⟩,
  ⟨[6], some 14⟩,
  ⟨[6, 7], none⟩,
  ⟨[5, 13], none⟩,
  ⟨[6], none⟩,
  ⟨[7], some 16⟩,
  ⟨[7, 7, 11, 10], none⟩,
  ⟨[7], some 14⟩,
  ⟨[7, 7], none⟩,
  ⟨[5], some 18⟩,
  ⟨[1], some 16⟩,
  ⟨[15], some 14⟩,
  ⟨[9, 16], some 16⟩,
  ⟨[5], some 16⟩,
  ⟨[2, 15, 3, 2], some 16⟩,
  ⟨[1], some 14⟩,
  ⟨[5, 7, 11, 10], none⟩,
  ⟨[1], none⟩,
  ⟨[9, 16], some 14⟩,
  ⟨[5], some 14⟩,
  ⟨[2, 15, 3, 2], some 14⟩,
  ⟨[5, 7], none⟩,
  ⟨[2, 15, 3, 2, 7], none⟩,
  ⟨[5], none⟩,
  ⟨[6, 13, 2], none⟩,
  ⟨[6, 13, 10], none⟩,
  ⟨[6, 13, 7], some 18⟩,
  ⟨[15], none⟩,
  ⟨[10, 6, 14], none⟩,
  ⟨[6, 13, 7], none⟩,
  ⟨[4, 11, 2], none⟩,
  ⟨[4, 11, 3, 2], none⟩,
  ⟨[4, 11, 11, 10], none⟩,
  ⟨[4, 11, 14], some 14⟩,
  ⟨[4, 11], some 10⟩,
  ⟨[4, 11, 3], some 10⟩,
  ⟨[4, 11], some 0⟩,
  ⟨[4, 11, 13], none⟩,
  ⟨[4, 11], none⟩,
  ⟨[13, 2], none⟩,
  ⟨[13, 3, 2], none⟩,
  ⟨[13, 10], none⟩,
  ⟨[13, 14], some 14⟩,
  ⟨[13, 6, 14], some 14⟩,
  ⟨[13], some 0⟩,
  ⟨[13], some 16⟩,
  ⟨[13], some 14⟩,
  ⟨[2, 15, 3], some 4⟩,
  ⟨[2, 15], some 4⟩,
  ⟨[1, 7, 11], some 4⟩,
  ⟨[1, 7], some 4⟩,
  ⟨[10, 6], some 4⟩,
  ⟨[10], some 4⟩,
  ⟨[18], some 4⟩,
  ⟨[], some 4⟩,
  ⟨[9, 3], some 4⟩,
  ⟨[9], some 4⟩,
  ⟨[4], some 4⟩,
  ⟨[6], some 4⟩,
  ⟨[7], some 4⟩,
  ⟨[15], some 4⟩,
  ⟨[1], some 4⟩,
  ⟨[4, 11], some 4⟩,
  ⟨[9, 16], some 4⟩,
  ⟨[5], some 4⟩,
  ⟨[6, 13], some 4⟩,
  ⟨[13, 11], none⟩,
  ⟨[6, 14], some 18⟩,
  ⟨[15, 6], some 18⟩,
  ⟨[9, 14, 1], some 18⟩
]

def finiteEdges : List (Word × Word) := [
  (⟨[18, 7], some 4⟩, ⟨[9, 16, 11], none⟩),
  (⟨[10, 3, 7], some 18⟩, ⟨[1, 4, 10, 16], none⟩),
  (⟨[2], some 16⟩, ⟨[5], some 12⟩),
  (⟨[4], some 16⟩, ⟨[9], some 12⟩),
  (⟨[8], some 14⟩, ⟨[17], some 8⟩),
  (⟨[12], some 0⟩, ⟨[3, 3], none⟩),
  (⟨[12], some 4⟩, ⟨[3, 7], none⟩),
  (⟨[12], none⟩, ⟨[3], some 6⟩),
  (⟨[12], some 14⟩, ⟨[3, 8], none⟩),
  (⟨[14], some 16⟩, ⟨[5, 12], none⟩),
  (⟨[16], none⟩, ⟨[7], some 14⟩),
  (⟨[17], some 0⟩, ⟨[8, 8], none⟩),
  (⟨[1, 4], some 18⟩, ⟨[2, 9], some 16⟩),
  (⟨[1, 8], some 18⟩, ⟨[2, 17], some 16⟩),
  (⟨[1, 13], some 16⟩, ⟨[3, 7], some 14⟩),
  (⟨[1, 14], some 16⟩, ⟨[3, 9], some 14⟩),
  (⟨[1, 17], some 0⟩, ⟨[3, 14], some 2⟩),
  (⟨[1, 17], some 4⟩, ⟨[3, 14], some 10⟩),
  (⟨[1, 17], none⟩, ⟨[3, 15], none⟩),
  (⟨[1, 17], some 14⟩, ⟨[3, 15], some 10⟩),
  (⟨[2, 1], some 16⟩, ⟨[4, 3], some 12⟩),
  (⟨[2, 3], some 14⟩, ⟨[4, 7], some 8⟩),
  (⟨[2, 6], some 14⟩, ⟨[4, 13], some 8⟩),
  (⟨[2, 11], some 14⟩, ⟨[5, 3], some 10⟩),
  (⟨[2, 16], some 18⟩, ⟨[5, 13], some 18⟩),
  (⟨[3, 2], some 10⟩, ⟨[6, 5], some 0⟩),
  (⟨[3, 9], some 18⟩, ⟨[7, 9], some 16⟩),
  (⟨[3, 10], some 16⟩, ⟨[7, 1], some 14⟩),
  (⟨[3, 15], some 18⟩, ⟨[7, 11], some 18⟩),
  (⟨[4, 2], some 18⟩, ⟨[8, 5], some 16⟩),
  (⟨[4, 3], some 14⟩, ⟨[8, 7], some 8⟩),
  (⟨[4, 5], some 16⟩, ⟨[8, 11], some 12⟩),
  (⟨[4, 16], some 18⟩, ⟨[9, 13], some 18⟩),
  (⟨[4, 17], some 0⟩, ⟨[9, 14], some 2⟩),
  (⟨[4, 17], some 4⟩, ⟨[9, 14], some 10⟩),
  (⟨[4, 17], none⟩, ⟨[9, 15], none⟩),
  (⟨[4, 17], some 14⟩, ⟨[9, 15], some 10⟩),
  (⟨[5, 1], some 18⟩, ⟨[10, 3], some 16⟩),
  (⟨[5, 8], some 18⟩, ⟨[10, 17], some 16⟩),
  (⟨[5, 9], some 18⟩, ⟨[11, 9], some 16⟩),
  (⟨[5, 10], some 16⟩, ⟨[11, 1], some 14⟩),
  (⟨[6, 1], some 10⟩, ⟨[12, 3], some 0⟩),
  (⟨[6, 3], some 16⟩, ⟨[12, 7], some 12⟩),
  (⟨[6, 14], none⟩, ⟨[13, 9], none⟩),
  (⟨[6, 17], some 0⟩, ⟨[13, 14], some 2⟩),
  (⟨[6, 17], some 4⟩, ⟨[13, 14], some 10⟩),
  (⟨[6, 17], none⟩, ⟨[13, 15], none⟩),
  (⟨[7, 10], some 0⟩, ⟨[15, 0], some 2⟩),
  (⟨[7, 11], some 16⟩, ⟨[15, 3], some 14⟩),
  (⟨[7, 14], none⟩, ⟨[15, 9], none⟩),
  (⟨[7, 16], some 14⟩, ⟨[15, 13], some 10⟩),
  (⟨[8, 9], some 18⟩, ⟨[17, 9], some 16⟩)
]

def accepted (w : Word) : Bool := model.final (model.run model.start w.pairs) w.center

def sampleCheck : Bool :=
  positiveSamples.all accepted && negativeSamples.all (fun w => !(accepted w)) &&
    finiteEdges.all (fun e => boolImplies (accepted e.1) (accepted e.2))

theorem finite_sample_check : sampleCheck = true := by
  decide +kernel

theorem sample_counts :
    positiveSamples.length = 20 ∧ negativeSamples.length = 229 ∧
    finiteEdges.length = 52 := by
  decide +kernel

/-- Only newly extracted physical edges; historical input edge proofs are reused. -/
def newPhysicalEdges : List (Word × Word) := [
  (⟨[2], some 16⟩, ⟨[5], some 12⟩),
  (⟨[4], some 16⟩, ⟨[9], some 12⟩),
  (⟨[8], some 14⟩, ⟨[17], some 8⟩),
  (⟨[12], some 0⟩, ⟨[3, 3], none⟩),
  (⟨[12], some 4⟩, ⟨[3, 7], none⟩),
  (⟨[12], none⟩, ⟨[3], some 6⟩),
  (⟨[12], some 14⟩, ⟨[3, 8], none⟩),
  (⟨[14], some 16⟩, ⟨[5, 12], none⟩),
  (⟨[16], none⟩, ⟨[7], some 14⟩),
  (⟨[17], some 0⟩, ⟨[8, 8], none⟩),
  (⟨[1, 4], some 18⟩, ⟨[2, 9], some 16⟩),
  (⟨[1, 8], some 18⟩, ⟨[2, 17], some 16⟩),
  (⟨[1, 13], some 16⟩, ⟨[3, 7], some 14⟩),
  (⟨[1, 14], some 16⟩, ⟨[3, 9], some 14⟩),
  (⟨[1, 17], some 0⟩, ⟨[3, 14], some 2⟩),
  (⟨[1, 17], some 4⟩, ⟨[3, 14], some 10⟩),
  (⟨[1, 17], none⟩, ⟨[3, 15], none⟩),
  (⟨[1, 17], some 14⟩, ⟨[3, 15], some 10⟩),
  (⟨[2, 1], some 16⟩, ⟨[4, 3], some 12⟩),
  (⟨[2, 3], some 14⟩, ⟨[4, 7], some 8⟩),
  (⟨[2, 6], some 14⟩, ⟨[4, 13], some 8⟩),
  (⟨[2, 11], some 14⟩, ⟨[5, 3], some 10⟩),
  (⟨[2, 16], some 18⟩, ⟨[5, 13], some 18⟩),
  (⟨[3, 2], some 10⟩, ⟨[6, 5], some 0⟩),
  (⟨[3, 9], some 18⟩, ⟨[7, 9], some 16⟩),
  (⟨[3, 10], some 16⟩, ⟨[7, 1], some 14⟩),
  (⟨[3, 15], some 18⟩, ⟨[7, 11], some 18⟩),
  (⟨[4, 2], some 18⟩, ⟨[8, 5], some 16⟩),
  (⟨[4, 3], some 14⟩, ⟨[8, 7], some 8⟩),
  (⟨[4, 5], some 16⟩, ⟨[8, 11], some 12⟩),
  (⟨[4, 16], some 18⟩, ⟨[9, 13], some 18⟩),
  (⟨[4, 17], some 0⟩, ⟨[9, 14], some 2⟩),
  (⟨[4, 17], some 4⟩, ⟨[9, 14], some 10⟩),
  (⟨[4, 17], none⟩, ⟨[9, 15], none⟩),
  (⟨[4, 17], some 14⟩, ⟨[9, 15], some 10⟩),
  (⟨[5, 1], some 18⟩, ⟨[10, 3], some 16⟩),
  (⟨[5, 8], some 18⟩, ⟨[10, 17], some 16⟩),
  (⟨[5, 9], some 18⟩, ⟨[11, 9], some 16⟩),
  (⟨[5, 10], some 16⟩, ⟨[11, 1], some 14⟩),
  (⟨[6, 1], some 10⟩, ⟨[12, 3], some 0⟩),
  (⟨[6, 3], some 16⟩, ⟨[12, 7], some 12⟩),
  (⟨[6, 14], none⟩, ⟨[13, 9], none⟩),
  (⟨[6, 17], some 0⟩, ⟨[13, 14], some 2⟩),
  (⟨[6, 17], some 4⟩, ⟨[13, 14], some 10⟩),
  (⟨[6, 17], none⟩, ⟨[13, 15], none⟩),
  (⟨[7, 10], some 0⟩, ⟨[15, 0], some 2⟩),
  (⟨[7, 11], some 16⟩, ⟨[15, 3], some 14⟩),
  (⟨[7, 14], none⟩, ⟨[15, 9], none⟩),
  (⟨[7, 16], some 14⟩, ⟨[15, 13], some 10⟩),
  (⟨[8, 9], some 18⟩, ⟨[17, 9], some 16⟩),
  (⟨[9], some 12⟩, ⟨[10, 2], none⟩),
  (⟨[11], some 18⟩, ⟨[2, 11], none⟩),
  (⟨[16], some 0⟩, ⟨[7, 7], none⟩),
  (⟨[17], some 16⟩, ⟨[8, 15], none⟩),
  (⟨[1, 1], some 18⟩, ⟨[2, 3], some 16⟩),
  (⟨[1, 4], some 10⟩, ⟨[2, 9], some 0⟩),
  (⟨[1, 4], some 14⟩, ⟨[2, 9], some 8⟩),
  (⟨[1, 6], some 18⟩, ⟨[2, 13], some 16⟩),
  (⟨[1, 8], some 14⟩, ⟨[2, 17], some 8⟩),
  (⟨[1, 14], some 12⟩, ⟨[3, 9], some 6⟩),
  (⟨[1, 15], some 0⟩, ⟨[3, 10], some 2⟩),
  (⟨[1, 17], some 18⟩, ⟨[3, 15], some 18⟩),
  (⟨[2, 3], some 18⟩, ⟨[4, 7], some 16⟩),
  (⟨[2, 7], some 18⟩, ⟨[4, 15], some 16⟩),
  (⟨[2, 8], some 18⟩, ⟨[4, 17], some 16⟩),
  (⟨[2, 14], some 12⟩, ⟨[5, 9], some 6⟩),
  (⟨[2, 16], some 16⟩, ⟨[5, 13], some 14⟩),
  (⟨[2, 17], some 0⟩, ⟨[5, 14], some 2⟩),
  (⟨[2, 18], some 14⟩, ⟨[5, 17], some 10⟩),
  (⟨[2, 18], some 16⟩, ⟨[5, 17], some 14⟩),
  (⟨[3, 3], some 18⟩, ⟨[6, 7], some 16⟩),
  (⟨[3, 14], some 12⟩, ⟨[7, 9], some 6⟩),
  (⟨[3, 16], some 16⟩, ⟨[7, 13], some 14⟩),
  (⟨[3, 17], some 0⟩, ⟨[7, 14], some 2⟩),
  (⟨[3, 18], some 14⟩, ⟨[7, 17], some 10⟩),
  (⟨[4, 2], some 10⟩, ⟨[8, 5], some 0⟩),
  (⟨[4, 2], some 14⟩, ⟨[8, 5], some 8⟩),
  (⟨[4, 4], some 18⟩, ⟨[8, 9], some 16⟩),
  (⟨[4, 18], some 14⟩, ⟨[9, 17], some 10⟩),
  (⟨[4, 18], some 16⟩, ⟨[9, 17], some 14⟩),
  (⟨[5, 1], some 10⟩, ⟨[10, 3], some 0⟩),
  (⟨[5, 1], some 14⟩, ⟨[10, 3], some 8⟩),
  (⟨[5, 4], some 18⟩, ⟨[10, 9], some 16⟩),
  (⟨[5, 11], some 4⟩, ⟨[11, 2], some 10⟩),
  (⟨[5, 11], none⟩, ⟨[11, 3], none⟩),
  (⟨[5, 16], some 14⟩, ⟨[11, 13], some 10⟩),
  (⟨[5, 16], some 16⟩, ⟨[11, 13], some 14⟩),
  (⟨[6, 1], some 18⟩, ⟨[12, 3], some 16⟩),
  (⟨[6, 4], some 10⟩, ⟨[12, 9], some 0⟩),
  (⟨[6, 4], some 14⟩, ⟨[12, 9], some 8⟩),
  (⟨[6, 5], some 10⟩, ⟨[12, 11], some 0⟩),
  (⟨[6, 5], some 14⟩, ⟨[12, 11], some 8⟩),
  (⟨[6, 8], some 18⟩, ⟨[12, 17], some 16⟩),
  (⟨[6, 15], some 18⟩, ⟨[13, 11], some 18⟩),
  (⟨[6, 16], some 14⟩, ⟨[13, 13], some 10⟩),
  (⟨[6, 16], some 16⟩, ⟨[13, 13], some 14⟩),
  (⟨[7, 9], some 16⟩, ⟨[15, 9], some 12⟩),
  (⟨[7, 14], some 4⟩, ⟨[15, 8], some 10⟩),
  (⟨[7, 15], some 18⟩, ⟨[15, 11], some 18⟩),
  (⟨[7, 17], some 14⟩, ⟨[15, 15], some 10⟩),
  (⟨[7, 17], some 16⟩, ⟨[15, 15], some 14⟩),
  (⟨[8, 0], some 12⟩, ⟨[16, 1], some 4⟩),
  (⟨[8, 6], some 12⟩, ⟨[16, 13], some 4⟩),
  (⟨[8, 9], some 10⟩, ⟨[17, 9], some 0⟩),
  (⟨[8, 9], some 14⟩, ⟨[17, 9], some 8⟩),
  (⟨[8, 13], some 12⟩, ⟨[17, 7], some 6⟩),
  (⟨[8, 16], some 4⟩, ⟨[17, 12], some 10⟩),
  (⟨[9, 1], some 10⟩, ⟨[18, 3], some 0⟩),
  (⟨[9, 1], some 14⟩, ⟨[18, 3], some 8⟩),
  (⟨[9, 2], some 12⟩, ⟨[18, 5], some 4⟩),
  (⟨[9, 8], some 10⟩, ⟨[18, 17], some 0⟩),
  (⟨[9, 8], some 14⟩, ⟨[18, 17], some 8⟩),
  (⟨[9, 13], some 14⟩, ⟨[10, 3, 9], none⟩),
  (⟨[9, 13], some 16⟩, ⟨[10, 3, 11], none⟩),
  (⟨[9, 14], some 16⟩, ⟨[10, 4, 12], none⟩),
  (⟨[10, 3], some 18⟩, ⟨[1, 4, 12], none⟩),
  (⟨[10, 8], some 18⟩, ⟨[1, 9, 17], none⟩),
  (⟨[10, 10], some 16⟩, ⟨[1, 2, 8], none⟩),
  (⟨[10, 14], some 12⟩, ⟨[1, 6, 8], none⟩),
  (⟨[10, 16], some 16⟩, ⟨[1, 8, 14], none⟩),
  (⟨[10, 18], some 14⟩, ⟨[1, 10, 14], none⟩),
  (⟨[10, 18], some 16⟩, ⟨[1, 10, 16], none⟩),
  (⟨[11, 0], some 10⟩, ⟨[2, 2, 1], none⟩),
  (⟨[11, 0], some 14⟩, ⟨[2, 2, 5], none⟩),
  (⟨[11, 1], some 10⟩, ⟨[2, 3, 2], none⟩),
  (⟨[11, 1], some 14⟩, ⟨[2, 3, 6], none⟩),
  (⟨[11, 4], some 18⟩, ⟨[2, 6, 13], none⟩),
  (⟨[11, 7], some 10⟩, ⟨[2, 9, 8], none⟩),
  (⟨[11, 7], some 14⟩, ⟨[2, 9, 12], none⟩),
  (⟨[11, 9], some 16⟩, ⟨[2, 2, 7], none⟩),
  (⟨[11, 12], some 14⟩, ⟨[2, 5, 8], none⟩),
  (⟨[11, 12], some 16⟩, ⟨[2, 5, 10], none⟩),
  (⟨[11, 14], some 4⟩, ⟨[2, 7, 9], none⟩),
  (⟨[11, 14], none⟩, ⟨[2, 7], some 10⟩),
  (⟨[11, 15], some 18⟩, ⟨[2, 8, 15], none⟩),
  (⟨[11, 16], none⟩, ⟨[2, 9], some 14⟩),
  (⟨[11, 18], some 14⟩, ⟨[2, 11, 14], none⟩),
  (⟨[11, 18], some 16⟩, ⟨[2, 11, 16], none⟩),
  (⟨[12, 1], none⟩, ⟨[3, 4], some 2⟩),
  (⟨[12, 1], some 4⟩, ⟨[3, 4, 5], none⟩),
  (⟨[12, 2], some 16⟩, ⟨[3, 5, 9], none⟩),
  (⟨[12, 3], none⟩, ⟨[3, 6], some 6⟩),
  (⟨[12, 4], none⟩, ⟨[3, 7], some 8⟩),
  (⟨[12, 4], some 4⟩, ⟨[3, 7, 8], none⟩),
  (⟨[12, 5], none⟩, ⟨[3, 8], some 10⟩),
  (⟨[12, 18], some 0⟩, ⟨[3, 12, 9], none⟩),
  (⟨[13, 1], some 16⟩, ⟨[4, 5, 8], none⟩),
  (⟨[13, 3], some 10⟩, ⟨[4, 7, 4], none⟩),
  (⟨[13, 3], some 14⟩, ⟨[4, 7, 8], none⟩),
  (⟨[13, 8], none⟩, ⟨[4, 12], some 16⟩)
]

theorem new_physical_edges_checked :
    newPhysicalEdges.all (fun e => decide (Ready e.1) &&
      decide (stepWord e.1 = e.2)) = true := by
  decide +kernel

def closureInput : Word := ⟨[11], some 18⟩
def closureOutput : Word := ⟨[2, 11], none⟩

theorem closure_input_ready : Ready closureInput := by
  decide +kernel

theorem closure_input_successor : stepWord closureInput = closureOutput := by
  decide +kernel

theorem accepts_closure_input : model.accepts closureInput := by
  unfold DFA.accepts
  decide +kernel

theorem rejects_closure_output : ¬ model.accepts closureOutput := by
  unfold DFA.accepts
  decide +kernel

theorem accepts_actual196_seed : model.accepts ⟨[7], some 18⟩ := by
  unfold DFA.accepts
  decide +kernel

theorem not_closed : ¬ Agent104.DFASafety.FinitePrefixCertificate.Closed model := by
  intro hclosed
  have hnext := ready_step_accepted model hclosed closure_input_ready accepts_closure_input
  rw [closure_input_successor] at hnext
  exact rejects_closure_output hnext

#print axioms safe
#print axioms finite_sample_check
#print axioms new_physical_edges_checked
#print axioms accepts_actual196_seed
#print axioms not_closed
end Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint
