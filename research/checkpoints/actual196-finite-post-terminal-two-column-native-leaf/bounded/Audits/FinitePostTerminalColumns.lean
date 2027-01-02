import P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
import Lean.PrivateName

namespace FinitePostTerminalColumnsAudit
open P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
set_option autoImplicit false
set_option Elab.async false

macro "postTerminalOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
  let owner := `P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

example (values low high : List Nat) : State := State.mk values low high
example (state : State) (final : Nat) : Candidate := Candidate.mk state final
example (values low : List Nat) : List Nat := carryList values low
example (s : State) (k value incomingHigh : Nat) : Nat :=
  emitted s k value incomingHigh
example (s : State) (fuel k value : Nat) (values highs : List Nat) :
    List Candidate := descend s fuel k value values highs
example (s : State) : List Candidate := columns s
example : State := terminalState
example : List Candidate := firstColumns
example : List Candidate := secondColumns
example (c : Candidate) : Prop := FirstProfile c
example (c : Candidate) : Prop := SecondProfile c

example (c : Candidate) :
    FirstProfile c ↔
      (c.state.values=[5,9,9,0,1,8,15,12,5] ∧ c.final=11) := by rfl
example (c : Candidate) :
    SecondProfile c ↔
    (((c.state.values=[9,15,11,3,7,8,16,14,10] ∧ c.final=0) ∨
      (c.state.values=[9,15,11,4,8,9,18,17,15] ∧ c.final=11)) ∧
     c.state.values.getD 0 0=9 ∧ c.state.low.getD 0 0=0 ∧
     c.state.high.getD 0 0=1 ∧ c.state.high.getD 1 0=1) := by rfl

theorem audited_first_checked :
    firstColumns.all (fun c => decide (FirstProfile c))=true :=
  postTerminalOwn[first_checked]

theorem audited_second_checked :
    secondColumns.all (fun c => decide (SecondProfile c))=true :=
  postTerminalOwn[second_checked]

example (c : Candidate) (member : c ∈ firstColumns) :
    FirstProfile c := first_column_profile c member
example (c : Candidate) (member : c ∈ secondColumns) :
    SecondProfile c := second_column_profile c member
example :
    firstColumns.length=8 ∧ secondColumns.length=6 :=
  exact_candidate_counts

abbrev audited_state_mk (values low high : List Nat) : State :=
  State.mk values low high

abbrev audited_candidate_mk (state : State) (final : Nat) : Candidate :=
  Candidate.mk state final

example : (audited_state_mk : List Nat → List Nat → List Nat → State) =
    State.mk := rfl
example : (audited_candidate_mk : State → Nat → Candidate) =
    Candidate.mk := rfl

#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State
#check FinitePostTerminalColumnsAudit.audited_state_mk
#print axioms FinitePostTerminalColumnsAudit.audited_state_mk
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.values
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.values
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.low
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.low
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.high
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.State.high
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate
#check FinitePostTerminalColumnsAudit.audited_candidate_mk
#print axioms FinitePostTerminalColumnsAudit.audited_candidate_mk
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate.state
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate.state
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate.final
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.Candidate.final
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.carryList
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.carryList
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.emitted
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.emitted
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.descend
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.descend
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.columns
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.columns
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.terminalState
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.terminalState
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.firstColumns
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.firstColumns
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.secondColumns
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.secondColumns
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.FirstProfile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.FirstProfile
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.SecondProfile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.SecondProfile
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.first_column_profile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.first_column_profile
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.second_column_profile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.second_column_profile
#check P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.exact_candidate_counts
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.exact_candidate_counts
#check audited_first_checked
#print axioms audited_first_checked
#check audited_second_checked
#print axioms audited_second_checked
end FinitePostTerminalColumnsAudit
