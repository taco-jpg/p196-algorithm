import P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge

/-! Literal same-36 depth11 Nat witness from the preserved original result.
The closed Checks proposition covers the original 2709 records. The proof
uses kernel evaluation, not an external SAT verdict or BV equivalence.
This proves consistency of the finite necessary conditions only. It does
not assert a physical reverse-add realization or an occurrence from 196. -/
namespace UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness
open Query22DepthElevenFiniteBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Each row has thirteen successive A/L/H triples. -/
private def sourceRows : List (List Nat) :=
  [[3, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 18, 0, 1, 1, 0, 0, 3, 0, 0, 4, 0, 0, 2, 1, 0, 2, 0, 0],
   [4, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 12, 1, 1, 10, 0, 1, 4, 0, 0, 7, 0, 0, 6, 0, 0, 5, 0, 0, 0, 0, 0],
   [0, 0, 0, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 5, 0, 0, 1, 1, 0, 9, 1, 0, 14, 1, 1, 12, 1, 1, 10, 1, 1, 0, 0, 0],
   [3, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 11, 0, 1, 6, 1, 0, 11, 0, 1, 4, 0, 0, 8, 0, 0, 4, 0, 0, 2, 1, 0, 0, 0, 0],
   [3, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 0, 1, 2, 1, 0, 14, 0, 1, 2, 1, 0, 9, 1, 0, 16, 0, 1, 8, 0, 0, 5, 0, 0, 2, 0, 0],
   [4, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 12, 0, 1, 6, 1, 0, 15, 1, 1, 13, 0, 1, 7, 1, 0, 0, 0, 0],
   [4, 0, 0, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 4, 1, 0, 14, 1, 1, 11, 0, 1, 7, 1, 0, 16, 1, 1, 7, 0, 0],
   [4, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 10, 0, 1, 9, 0, 1, 7, 1, 0, 9, 1, 0, 14, 1, 1, 15, 0, 1, 0, 0, 0],
   [4, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 9, 1, 0, 16, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 2, 0, 0],
   [3, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 5, 1, 0, 11, 0, 1, 6, 0, 0, 7, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 0, 0],
   [3, 0, 0, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 1, 0, 11, 0, 1, 2, 1, 0, 13, 1, 1, 14, 0, 1, 0, 0, 0, 4, 1, 0, 10, 1, 1, 6, 0, 0],
   [4, 0, 1, 12, 0, 1, 4, 0, 0, 8, 1, 0, 10, 0, 1, 4, 0, 0, 6, 0, 0, 9, 0, 0, 5, 0, 0, 4, 0, 0, 5, 0, 0, 8, 0, 0, 0, 0, 0],
   [4, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 18, 1, 1, 10, 0, 1, 8, 1, 0, 10, 1, 1, 16, 0, 1, 9, 0, 0],
   [8, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 12, 1, 1, 10, 0, 1, 9, 0, 1, 9, 0, 1, 8, 0, 0, 6, 1, 0, 0, 0, 0],
   [3, 0, 1, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 5, 0, 0, 1, 1, 0, 9, 1, 0, 9, 1, 0, 17, 1, 1, 13, 0, 1, 1, 0, 0],
   [8, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 11, 0, 1, 6, 1, 0, 11, 0, 1, 9, 0, 1, 7, 1, 0, 12, 0, 1, 5, 1, 0, 0, 0, 0],
   [3, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 0, 1, 2, 1, 0, 14, 0, 1, 2, 1, 0, 9, 1, 0, 16, 0, 1, 4, 1, 0, 12, 0, 1, 8, 0, 0],
   [3, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 12, 0, 1, 6, 1, 0, 11, 0, 1, 7, 1, 0, 11, 0, 1, 0, 0, 0],
   [3, 0, 1, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 4, 1, 0, 14, 0, 1, 2, 1, 0, 16, 0, 1, 2, 0, 0, 7, 0, 0],
   [4, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 10, 0, 1, 9, 0, 1, 7, 1, 0, 9, 1, 0, 9, 1, 0, 9, 1, 0, 0, 0, 0],
   [4, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 9, 1, 0, 16, 1, 1, 9, 1, 1, 9, 1, 1, 9, 1, 1, 8, 0, 0],
   [4, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 5, 1, 0, 11, 0, 1, 6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 1, 0, 9, 1, 0, 0, 0, 0],
   [4, 0, 1, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 1, 0, 11, 0, 1, 2, 1, 0, 13, 1, 1, 14, 0, 1, 0, 0, 0, 1, 0, 0, 9, 0, 0, 4, 0, 0],
   [3, 0, 1, 12, 0, 1, 4, 0, 0, 8, 1, 0, 10, 0, 1, 4, 0, 0, 6, 0, 0, 9, 0, 0, 5, 0, 0, 1, 1, 0, 10, 1, 1, 13, 1, 1, 0, 0, 0],
   [3, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 18, 1, 1, 10, 0, 1, 3, 0, 0, 1, 0, 0, 8, 0, 0, 7, 0, 0],
   [3, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 12, 1, 1, 10, 0, 1, 4, 0, 0, 4, 1, 0, 9, 1, 0, 15, 1, 1, 0, 0, 0],
   [3, 0, 1, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 5, 0, 0, 1, 1, 0, 9, 1, 0, 9, 1, 0, 9, 1, 0, 11, 1, 1, 8, 0, 0],
   [8, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 11, 0, 1, 6, 1, 0, 11, 0, 1, 9, 0, 1, 9, 0, 1, 1, 1, 0, 11, 0, 1, 0, 0, 0],
   [4, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 0, 1, 2, 1, 0, 14, 0, 1, 2, 0, 0, 9, 0, 0, 9, 0, 0, 4, 0, 0, 2, 0, 0, 2, 0, 0],
   [4, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 11, 1, 1, 18, 1, 1, 13, 0, 1, 6, 0, 0, 4, 0, 0, 0, 0, 0],
   [0, 0, 1, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 3, 1, 0, 18, 0, 1, 7, 1, 0, 13, 0, 1, 8, 0, 0, 8, 0, 0],
   [3, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 9, 1, 1, 12, 1, 1, 16, 1, 1, 11, 1, 1, 12, 1, 1, 16, 0, 1, 0, 0, 0],
   [4, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 6, 1, 0, 14, 0, 1, 4, 0, 0, 6, 1, 0, 13, 0, 1, 8, 0, 0],
   [3, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 6, 1, 0, 11, 1, 1, 9, 1, 1, 10, 1, 1, 10, 1, 1, 12, 0, 1, 0, 0, 0],
   [8, 0, 1, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 0, 0, 8, 1, 0, 13, 0, 1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 5, 0, 0, 8, 0, 0]]

private def terminalRow : List Nat :=
  [12, 4, 8, 16, 12, 7, 3, 2, 4, 7, 13]

/-- Exactly the assignment order of the existing finite bridge. -/
def witness : Assignment := fun n =>
  if n.val < 1365 then
    (sourceRows.getD (n.val / 39) []).getD (n.val % 39) 0
  else terminalRow.getD (n.val - 1365) 0

/-- Kernel-checked evaluation of every original finite predicate record. -/
theorem witness_checks : Checks witness := by
  unfold Checks
  decide +kernel

theorem witness_observed_rules :
    Query22ThirdObservedLapTenthRules.Rules (A witness) (L witness) (H witness) ∧
    Query22ShiftedTenthBoundary.Boundary (A witness) (L witness) (H witness) ∧
    Query22ThirdObservedLapTenthRules.Values (A witness) ∧
    Query22ThirdObservedLapTenthRules.Inlets (L witness) :=
  checked_records_to_observed_rules witness_checks

/-- These finite necessary conditions have a model on the same arrays. -/
theorem observed_rules_are_consistent :
    ∃ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapTenthRules.Rules a l h ∧
      Query22ShiftedTenthBoundary.Boundary a l h ∧
      Query22ThirdObservedLapTenthRules.Values a ∧
      Query22ThirdObservedLapTenthRules.Inlets l :=
  ⟨A witness, L witness, H witness, witness_observed_rules⟩

theorem witness_selected_branch :
    A witness 14 11 = 13 ∧ L witness 12 10 = 1 ∧
    L witness 18 7 = 1 ∧ L witness 18 8 = 0 ∧ L witness 9 9 = 0 := by
  decide +kernel

end UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness

#print axioms UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness.witness_checks
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness.witness_observed_rules
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness.observed_rules_are_consistent
#print axioms UniformSixRelaxationProbe.Query22DepthElevenLiteralWitness.witness_selected_branch
