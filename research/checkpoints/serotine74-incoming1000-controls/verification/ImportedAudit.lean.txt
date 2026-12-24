import P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls

example (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    orbit (seed c) j = traceValue c j := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.trace c j hj

example (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    Canonical (orbit (seed c) j) (digits (orbit (seed c) j)) (traceWidth c j) := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.canonical_trace c j hj

example (c : Fin 3) (j : Nat) (hj : j < 5) :
    carry (columnSum (digits (orbit (seed c) j)) (traceWidth c j))
      (traceWidth c j) = traceCarry c j := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.carry_clock c j hj

example (c : Fin 3) :
    Palindrome (orbit (seed c) 5) ∧
      ∀ j, j < 5 → ¬ Palindrome (orbit (seed c) j) := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.first_hit c

example (c : Fin 3) :
    Canonical (orbit (seed c) 2) (digits (orbit (seed c) 2)) (traceWidth c 2) ∧
      (List.range (traceWidth c 2)).map (fun i =>
        columnSum (digits (orbit (seed c) 2)) (traceWidth c 2) i) = postFrame c := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.postgrowth_full_frame c

example (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    orbit (seed c) j % 99 = traceResidue j ∧
      orbit (seed c) j % 99 = orbit 196 (comparisonTime c+j) % 99 ∧
      orbit (seed c) j % 11 = 0 ∧
      orbit (seed c) j % 11 = orbit 196 (comparisonTime c+j) % 11 ∧
      orbit (seed c) j % 9 = orbit 196 (comparisonTime c+j) % 9 := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.residue_matches c j hj

example (c : Fin 3) (j : Nat) (hj : j ≤ 5) :
    comparisonTime c+j+11 ≤ 4*traceWidth c j ∧
      2*traceWidth c j ≤ comparisonTime c+j+7 := P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.width_bounds c j hj

#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.trace
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.canonical_trace
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.carry_clock
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.first_hit
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.postgrowth_full_frame
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.residue_matches
#print axioms P196.Actual196NongrowthAdjacency.Incoming1000PredecessorControls.width_bounds
