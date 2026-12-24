import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-! Exact saved candidate 110, with an explicit failure of full-word closure.
Source JSON SHA-256: 02bc4d19e9ec4bbc68e4c8b3017114ad9dac2d94099516f890aab93190620013
Model SHA-256: 761f6066210a05e2ba7c1f44eff02ec39ca6806a17f1e8b172a83f8cf64ea681
All 380 transitions and 220 terminal bits are retained. The original model
stores ordinary center digits; this interface converts even coefficient
centers by q / 2, with none in slot 0 and some 0 in slot 1.
No orbit-membership or invariant-witness claim is made. -/
namespace Agent104.DFASafety.NativeRefinements.Candidate110Model
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def transitions : List (List (Fin 20)) := [
  [0, 15, 18, 18, 11, 18, 12, 13, 12, 9, 6, 2, 7, 17, 2, 14, 17, 17, 7],
  [0, 19, 19, 10, 1, 10, 2, 1, 1, 17, 1, 1, 1, 3, 0, 14, 4, 19, 3],
  [2, 16, 10, 1, 6, 3, 6, 1, 17, 14, 1, 8, 0, 0, 0, 5, 17, 19, 19],
  [4, 3, 0, 9, 0, 1, 16, 0, 4, 0, 19, 19, 16, 19, 3, 3, 4, 19, 19],
  [4, 14, 14, 8, 16, 0, 14, 14, 4, 4, 7, 3, 19, 3, 3, 8, 10, 7, 10],
  [5, 13, 16, 4, 16, 0, 18, 3, 8, 2, 18, 1, 7, 19, 16, 8, 19, 10, 3],
  [1, 1, 17, 0, 6, 19, 5, 6, 5, 17, 1, 4, 19, 7, 5, 14, 0, 2, 3],
  [7, 3, 16, 3, 8, 10, 3, 10, 1, 19, 10, 19, 2, 1, 0, 8, 17, 10, 10],
  [8, 8, 9, 13, 4, 8, 13, 4, 4, 9, 5, 17, 2, 17, 5, 5, 9, 7, 0],
  [4, 4, 16, 8, 9, 18, 4, 4, 4, 0, 1, 5, 2, 5, 5, 4, 17, 2, 2],
  [19, 2, 16, 0, 19, 2, 4, 1, 0, 10, 1, 4, 7, 19, 19, 14, 18, 16, 0],
  [4, 4, 9, 11, 9, 9, 4, 4, 4, 9, 1, 16, 1, 2, 1, 1, 2, 1, 2],
  [4, 4, 4, 15, 9, 18, 4, 9, 9, 11, 2, 1, 0, 3, 13, 1, 16, 15, 2],
  [4, 4, 4, 12, 9, 9, 11, 11, 4, 9, 2, 9, 1, 17, 1, 18, 1, 8, 18],
  [4, 13, 4, 4, 4, 8, 13, 16, 4, 11, 8, 4, 19, 1, 10, 19, 2, 8, 19],
  [9, 4, 4, 12, 9, 18, 4, 4, 9, 11, 4, 4, 1, 2, 6, 1, 1, 7, 2],
  [8, 9, 4, 12, 8, 0, 8, 13, 4, 4, 1, 8, 7, 17, 19, 3, 1, 9, 6],
  [2, 16, 10, 19, 16, 8, 17, 19, 10, 1, 4, 8, 7, 19, 19, 10, 19, 19, 17],
  [4, 9, 4, 4, 4, 4, 9, 11, 9, 18, 6, 1, 1, 2, 2, 2, 2, 1, 1],
  [19, 1, 18, 7, 8, 18, 16, 6, 0, 1, 2, 17, 8, 17, 16, 5, 7, 1, 0]
]

def terminals : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, true, true, false, true, true, false, true, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false],
  [true, true, true, false, false, false, true, false, false, false, false]
]

/-- The saved model on the original coefficient-word DFA interface.
Values outside its finite alphabet receive fixed defaults; admissible words
use symbols at most 18 and even center coefficients at most 18. -/
def model : DFA 20 where
  positive := by decide
  step a q := ((transitions.getD a.val []).getD q 0)
  final a c :=
    let row := terminals.getD a.val []
    match c with
    | none => row.getD 0 false
    | some q => if q ≤ 18 ∧ q % 2 = 0 then row.getD (q / 2 + 1) false else false

def inputWord : Word := ⟨[6, 14], some 18⟩
def successorWord : Word := ⟨[13, 9], some 18⟩

theorem input_ready : Ready inputWord := by
  decide +kernel

theorem input_successor : stepWord inputWord = successorWord := by
  decide +kernel

theorem input_state : model.run model.start inputWord.pairs = (13 : Fin 20) := by
  decide +kernel

theorem successor_state : model.run model.start successorWord.pairs = (1 : Fin 20) := by
  decide +kernel

theorem accepts_input : model.accepts inputWord := by
  unfold DFA.accepts
  decide +kernel

theorem rejects_successor : ¬ model.accepts successorWord := by
  unfold DFA.accepts
  decide +kernel

theorem accepts_actual196_seed : model.accepts ⟨[7], some 18⟩ := by
  unfold DFA.accepts
  decide +kernel

/-- This candidate fails the original all-admissible-word closure condition. -/
theorem not_closed : ¬ Closed model := by
  intro hclosed
  have hnext := ready_step_accepted model hclosed input_ready accepts_input
  rw [input_successor] at hnext
  exact rejects_successor hnext

#print axioms input_ready
#print axioms input_successor
#print axioms input_state
#print axioms successor_state
#print axioms accepts_input
#print axioms rejects_successor
#print axioms accepts_actual196_seed
#print axioms not_closed
end Agent104.DFASafety.NativeRefinements.Candidate110Model
