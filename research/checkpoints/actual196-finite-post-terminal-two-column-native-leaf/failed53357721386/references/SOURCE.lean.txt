import P196.Agent104P620Witness.PrefixInverse

/-!
SOURCE_ONLY_UNCOMPILED.
A finite two-column certificate for the original carry/lowDigit equations
after the exact terminal window. This does not assert full-row realization.
The bridge from complete Admissible rows to this enumeration is separate;
Receiver's whole-row argument additionally uses the original neutral-nine
boundary theorem and intrinsically supplied room.
-/
namespace P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

structure State where
  values : List Nat
  low : List Nat
  high : List Nat
  deriving DecidableEq

structure Candidate where
  state : State
  final : Nat
  deriving DecidableEq

def carryList (values low : List Nat) : List Nat :=
  (values.zip low).map fun p => carry p.1 p.2

def emitted (s : State) (k value incomingHigh : Nat) : Nat :=
  lowDigit value (s.low.getD k 0) +
    if k=0 ∨ k=4 ∨ k=5 then
      lowDigit (s.values.getD k 0) (s.high.getD k 0)
    else lowDigit value incomingHigh

def descend (s : State) :
    Nat → Nat → Nat → List Nat → List Nat → List Candidate
  | 0, _, _, _, _ => []
  | fuel+1, k, value, values, highs =>
    if value<19 then
      (List.range 2).flatMap fun z =>
        if carry value z = s.high.getD k 0 then
          let vs := values++[value]
          let hs := highs++[z]
          let outputValue := emitted s k value z
          if fuel=0 then
            if outputValue=0 ∨ outputValue=11 then
              [{state := {values := vs, low := carryList vs s.low, high := hs},
                final := outputValue}]
            else []
          else descend s fuel (k+1) outputValue vs hs
        else []
    else []

def columns (s : State) : List Candidate :=
  (List.range 19).flatMap fun q => descend s 9 0 q [] []

def terminalState : State :=
  { values := [4,7,16,13,7,7,10,2,5],
    low := [0,0,1,1,0,0,1,0,0],
    high := [0,1,1,0,0,0,1,1,0] }

def firstColumns : List Candidate := columns terminalState
def secondColumns : List Candidate :=
  firstColumns.flatMap fun c => columns c.state

def FirstProfile (c : Candidate) : Prop :=
  c.state.values=[5,9,9,0,1,8,15,12,5] ∧ c.final=11

def SecondProfile (c : Candidate) : Prop :=
  ((c.state.values=[9,15,11,3,7,8,16,14,10] ∧ c.final=0) ∨
   (c.state.values=[9,15,11,4,8,9,18,17,15] ∧ c.final=11)) ∧
  c.state.values.getD 0 0=9 ∧
  c.state.low.getD 0 0=0 ∧
  c.state.high.getD 0 0=1 ∧
  c.state.high.getD 1 0=1

instance (c : Candidate) : Decidable (FirstProfile c) := by
  unfold FirstProfile
  infer_instance

instance (c : Candidate) : Decidable (SecondProfile c) := by
  unfold SecondProfile
  infer_instance

private theorem first_checked :
    firstColumns.all (fun c => decide (FirstProfile c))=true := by
  decide

private theorem second_checked :
    secondColumns.all (fun c => decide (SecondProfile c))=true := by
  decide

theorem first_column_profile (c : Candidate) (member : c ∈ firstColumns) :
    FirstProfile c := by
  exact of_decide_eq_true (List.all_eq_true.mp first_checked c member)

theorem second_column_profile (c : Candidate) (member : c ∈ secondColumns) :
    SecondProfile c := by
  exact of_decide_eq_true (List.all_eq_true.mp second_checked c member)

theorem exact_candidate_counts :
    firstColumns.length=8 ∧ secondColumns.length=6 := by
  decide

#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.first_column_profile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.second_column_profile
#print axioms P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns.exact_candidate_counts

end P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns
