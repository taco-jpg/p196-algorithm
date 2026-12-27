import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
A seven-transition obstruction for concrete 21-state repairs of Candidate110.

The return word [10,3] reaches the start state. Therefore [10,3,7] reaches
the same state as the original folded seed [7], without fixing the seed
transition. Its exact full-word successor and the forbidden word [1,1]
reach the same state under five further transition equalities.

Only these seven cells are constrained. Every other transition, including
the seed transition and every transition involving state 20, and every
final bit may vary. This is a necessary repair clause, not a proof that no
21-state invariant exists and not a resolution of P196.

This source is pending its first Lean compilation.
-/
namespace Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def seed : Word := ⟨[7], some 18⟩
def obstructionInput : Word := ⟨[10, 3, 7], some 18⟩
def obstructionOutput : Word := ⟨[1, 4, 10, 16], none⟩
def forbiddenWord : Word := ⟨[1, 1], none⟩

/-- The new exact full-word implication and forbidden endpoint. -/
theorem word_checks :
    Ready obstructionInput ∧
    stepWord obstructionInput = obstructionOutput ∧
    Ready forbiddenWord ∧ FiniteBad forbiddenWord := by
  decide +kernel

/-- The seven cells actually used; the transition on seed symbol 7 is free. -/
def SevenCells (M : DFA 21) : Prop :=
  M.step M.start 10 = 6 ∧
  M.step 6 3 = M.start ∧
  M.step M.start 1 = 15 ∧
  M.step 15 4 = 9 ∧
  M.step 9 10 = 1 ∧
  M.step 1 16 = 4 ∧
  M.step 15 1 = 4

/-- Closedness, safety and the original folded seed exclude this pattern. -/
theorem no_invariant_preserving_seven_cells (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts seed) :
    ¬ SevenCells M := by
  rintro ⟨h010, h63, h01, h154, h910, h116, h151⟩
  have hinput : M.accepts obstructionInput := by
    change M.final (M.step (M.step (M.step M.start 10) 3) 7)
      (some 18) = true
    rw [h010, h63]
    exact hseed
  have hout := ready_step_accepted M hc word_checks.1 hinput
  rw [word_checks.2.1] at hout
  change M.final
    (M.step (M.step (M.step (M.step M.start 1) 4) 10) 16) none = true at hout
  rw [h01, h154, h910, h116] at hout
  have hbad : M.accepts forbiddenWord := by
    change M.final (M.step (M.step M.start 1) 1) none = true
    rw [h01, h151]
    exact hout
  exact ready_bad_rejected M hs word_checks.2.2.1 word_checks.2.2.2 hbad

/-- A concrete learned clause for any 21-state repair; no final-bit literal
or assumption about an unused transition is required. -/
theorem seven_cell_repair_clause (M : DFA 21)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts seed) :
    M.step M.start 10 ≠ 6 ∨
    M.step 6 3 ≠ M.start ∨
    M.step M.start 1 ≠ 15 ∨
    M.step 15 4 ≠ 9 ∨
    M.step 9 10 ≠ 1 ∨
    M.step 1 16 ≠ 4 ∨
    M.step 15 1 ≠ 4 := by
  exact
    if h010 : M.step M.start 10 = 6 then
      if h63 : M.step 6 3 = M.start then
        if h01 : M.step M.start 1 = 15 then
          if h154 : M.step 15 4 = 9 then
            if h910 : M.step 9 10 = 1 then
              if h116 : M.step 1 16 = 4 then
                if h151 : M.step 15 1 = 4 then
                  False.elim (no_invariant_preserving_seven_cells M hc hs hseed
                    ⟨h010, h63, h01, h154, h910, h116, h151⟩)
                else
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h151))))))
              else
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116)))))
            else
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h910))))
          else
            Or.inr (Or.inr (Or.inr (Or.inl h154)))
        else
          Or.inr (Or.inr (Or.inl h01))
      else
        Or.inr (Or.inl h63)
    else
      Or.inl h010

#print axioms word_checks
#print axioms no_invariant_preserving_seven_cells
#print axioms seven_cell_repair_clause

end Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction
