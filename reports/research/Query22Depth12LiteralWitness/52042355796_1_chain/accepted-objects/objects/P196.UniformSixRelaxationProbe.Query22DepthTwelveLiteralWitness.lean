import P196.UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate

/-! Literal same-thirty-six-row depth-twelve Nat witness.
The complete original assignment is preserved in its finite coordinate order.
The proof requests kernel evaluation of Checks; it has no external solver,
bitvector equivalence, physical realization, or actual196 occurrence premise. -/
namespace UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness
open Query22DepthTwelveFinitePredicate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Each source row has fourteen successive A/L/H triples. -/
private def sourceRows : List (List Nat) :=
  [[3, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 18, 1, 1, 10, 0, 1, 3, 0, 0, 4, 0, 0, 2, 0, 0, 3, 1, 0, 2, 0, 0],
   [3, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 12, 1, 1, 10, 0, 1, 4, 0, 0, 7, 0, 0, 6, 0, 0, 5, 0, 0, 6, 0, 0, 0, 0, 0],
   [3, 0, 0, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 5, 0, 0, 1, 1, 0, 9, 1, 0, 14, 1, 1, 12, 1, 1, 10, 1, 1, 12, 1, 1, 8, 0, 0],
   [4, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 11, 0, 1, 6, 1, 0, 11, 0, 1, 4, 0, 0, 8, 0, 0, 4, 0, 0, 4, 1, 0, 12, 0, 1, 0, 0, 0],
   [3, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 0, 1, 2, 1, 0, 14, 0, 1, 2, 1, 0, 9, 1, 0, 16, 0, 1, 8, 0, 0, 9, 0, 0, 4, 1, 0, 4, 0, 0],
   [3, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 12, 0, 1, 6, 1, 0, 15, 1, 1, 17, 1, 1, 13, 0, 1, 9, 0, 1, 0, 0, 0],
   [3, 0, 1, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 4, 1, 0, 14, 1, 1, 11, 1, 1, 16, 0, 1, 7, 0, 0, 9, 0, 0, 0, 0, 0],
   [4, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 10, 0, 1, 9, 0, 1, 7, 1, 0, 9, 1, 0, 14, 1, 1, 16, 0, 1, 9, 0, 1, 0, 0, 0],
   [4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 9, 1, 0, 16, 1, 1, 9, 1, 1, 9, 1, 1, 13, 0, 1, 9, 0, 1, 0, 0, 0],
   [4, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 5, 1, 0, 11, 0, 1, 6, 0, 0, 7, 0, 0, 0, 0, 0, 4, 0, 0, 3, 1, 0, 10, 0, 1, 0, 0, 0],
   [3, 0, 1, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 1, 0, 11, 0, 1, 2, 1, 0, 13, 1, 1, 14, 0, 1, 0, 0, 0, 8, 0, 0, 7, 0, 0, 0, 0, 0, 9, 0, 0],
   [0, 0, 1, 12, 0, 1, 4, 0, 0, 8, 1, 0, 10, 0, 1, 4, 0, 0, 6, 0, 0, 9, 0, 0, 5, 0, 0, 8, 1, 0, 15, 0, 1, 7, 1, 0, 9, 1, 0, 0, 0, 0],
   [4, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 18, 1, 1, 10, 1, 1, 17, 1, 1, 10, 1, 1, 16, 0, 1, 9, 0, 1, 9, 0, 0],
   [3, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 12, 1, 1, 10, 0, 1, 9, 0, 1, 9, 0, 1, 8, 0, 0, 6, 0, 0, 9, 0, 0, 0, 0, 0],
   [3, 0, 1, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 5, 0, 0, 1, 1, 0, 9, 1, 0, 9, 1, 0, 17, 1, 1, 12, 1, 1, 18, 1, 1, 9, 0, 0],
   [3, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 11, 0, 1, 6, 1, 0, 11, 0, 1, 9, 0, 1, 7, 1, 0, 11, 1, 1, 12, 0, 1, 9, 0, 1, 0, 0, 0],
   [3, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 0, 1, 2, 1, 0, 14, 0, 1, 2, 1, 0, 9, 1, 0, 16, 0, 1, 3, 0, 0, 5, 0, 0, 9, 0, 0, 8, 0, 0],
   [0, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 12, 0, 1, 6, 1, 0, 10, 0, 1, 8, 1, 0, 14, 1, 1, 17, 0, 1, 0, 0, 0],
   [3, 0, 0, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 4, 1, 0, 14, 0, 1, 0, 1, 0, 18, 1, 1, 9, 1, 1, 15, 0, 1, 9, 0, 0],
   [3, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 10, 0, 1, 9, 0, 1, 5, 0, 0, 9, 0, 0, 9, 0, 0, 6, 0, 0, 5, 1, 0, 0, 0, 0],
   [4, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 9, 1, 0, 11, 1, 1, 18, 1, 1, 18, 1, 1, 12, 1, 1, 11, 0, 1, 8, 0, 0],
   [8, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 5, 1, 0, 11, 0, 1, 1, 1, 0, 11, 1, 1, 18, 1, 1, 12, 0, 1, 5, 1, 0, 10, 0, 1, 0, 0, 0],
   [8, 0, 0, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 1, 0, 11, 0, 1, 2, 0, 0, 4, 0, 0, 3, 1, 0, 18, 0, 1, 5, 1, 0, 12, 0, 1, 0, 1, 0, 9, 0, 0],
   [4, 0, 1, 12, 0, 1, 4, 0, 0, 8, 1, 0, 10, 0, 1, 4, 0, 0, 6, 0, 0, 7, 1, 0, 12, 1, 1, 14, 0, 1, 8, 0, 0, 3, 1, 0, 10, 1, 1, 0, 0, 0],
   [4, 0, 0, 5, 1, 0, 9, 1, 0, 17, 0, 1, 0, 1, 0, 9, 1, 0, 12, 1, 1, 15, 0, 1, 5, 1, 0, 9, 1, 0, 17, 0, 1, 7, 0, 0, 1, 0, 0, 0, 0, 0],
   [4, 0, 1, 15, 0, 1, 7, 0, 0, 8, 1, 0, 10, 0, 1, 2, 1, 0, 9, 1, 0, 11, 1, 1, 15, 0, 1, 7, 1, 0, 15, 0, 1, 8, 0, 0, 1, 0, 0, 0, 0, 0],
   [8, 0, 1, 11, 1, 1, 15, 1, 1, 17, 0, 1, 0, 0, 0, 6, 0, 0, 9, 0, 0, 3, 1, 0, 11, 1, 1, 16, 1, 1, 10, 1, 1, 17, 0, 1, 2, 0, 0, 9, 0, 0],
   [4, 0, 0, 8, 1, 0, 14, 0, 1, 8, 0, 0, 6, 1, 0, 15, 1, 1, 12, 0, 1, 5, 0, 0, 9, 0, 0, 8, 1, 0, 9, 1, 0, 10, 1, 1, 11, 1, 1, 0, 0, 0],
   [3, 0, 0, 17, 0, 1, 8, 1, 0, 17, 1, 1, 13, 1, 1, 11, 0, 1, 5, 1, 0, 11, 1, 1, 18, 1, 1, 17, 0, 1, 9, 0, 1, 1, 0, 0, 4, 0, 0, 5, 0, 0],
   [4, 0, 1, 16, 1, 1, 16, 1, 1, 12, 0, 1, 6, 0, 0, 7, 0, 0, 7, 1, 0, 11, 1, 1, 17, 0, 1, 7, 1, 0, 11, 0, 1, 5, 0, 0, 9, 0, 0, 0, 0, 0],
   [3, 0, 1, 14, 1, 1, 14, 0, 1, 5, 1, 0, 13, 1, 1, 14, 1, 1, 15, 0, 1, 3, 1, 0, 15, 1, 1, 16, 0, 1, 2, 1, 0, 11, 1, 1, 18, 0, 1, 2, 0, 0],
   [3, 0, 1, 10, 1, 1, 10, 1, 1, 9, 1, 1, 9, 1, 1, 11, 1, 1, 9, 1, 1, 9, 1, 1, 13, 0, 1, 9, 0, 1, 4, 1, 0, 11, 1, 1, 11, 0, 1, 0, 0, 0],
   [3, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 9, 1, 0, 10, 0, 1, 3, 0, 0, 3, 0, 0, 1, 0, 0],
   [4, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 7, 1, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 6, 0, 0, 4, 1, 0, 0, 0, 0],
   [3, 0, 1, 8, 0, 0, 4, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0, 0, 1, 0, 15, 1, 1, 14, 0, 1, 1, 0, 0, 8, 1, 0, 12, 1, 1, 9, 1, 1, 9, 0, 0]]

private def terminalRow : List Nat :=
  [12, 4, 8, 16, 8, 6, 11, 6, 9, 11, 3, 0]

/-- Exact Fin1482 order:1470 source cells followed by12 terminal coefficients. -/
def witness : Assignment := fun n =>
  if n.val < 1470 then
    (sourceRows.getD (n.val / 42) []).getD (n.val % 42) 0
  else terminalRow.getD (n.val - 1470) 0

/-- Direct kernel evaluation of the complete original Nat predicate. -/
theorem witness_checks : Checks witness := by
  decide +kernel

theorem witness_problem : Problem witness :=
  (checks_iff_problem witness).mp witness_checks

theorem witness_observed_rules :
    Query22ThirdObservedLapTenthRules.Rules (A witness) (L witness) (H witness) ∧
    Query22ShiftedTenthBoundary.Boundary (A witness) (L witness) (H witness) ∧
    Query22ThirdObservedLapTenthRules.Values (A witness) ∧
    Query22ThirdObservedLapTenthRules.Inlets (L witness) :=
  checked_to_observed_rules witness_checks

/-- Consistency of the complete depth-twelve necessary-condition problem. -/
theorem depth_twelve_problem_is_consistent :
    ∃ a l h : Nat → Nat → Nat,
      Query22DepthElevenFiniteBridge.Pointwise a l h 34 12 ∧
      Query22ThirdObservedLapTenthRules.Values a ∧
      Query22ThirdObservedLapTenthRules.Inlets l :=
  ⟨A witness, L witness, H witness, witness_problem⟩

theorem witness_selected_branch :
    A witness 14 11 = 12 ∧ L witness 12 10 = 1 ∧
    L witness 18 7 = 1 ∧ L witness 18 8 = 0 ∧
    L witness 9 9 = 0 ∧ L witness 15 10 = 1 := by
  decide +kernel

end UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness

#print axioms UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness.witness_checks
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness.witness_problem
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness.witness_observed_rules
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness.depth_twelve_problem_is_consistent
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveLiteralWitness.witness_selected_branch
