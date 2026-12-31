import P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open Actual196TwoFourteenPZeroAZeroGrowing
open P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths
set_option autoImplicit false
set_option Elab.async false

example
    (t L u : Nat) (d : Nat → Nat) (history : IncomingHistory t L u d) :
    OneTenHighGrowingPrevious t L 0 10 d := by
  exact P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.incoming_history_preserves_high_history t L u d history

example
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,10,10+u])
    (history : OneTenHighGrowingPrevious t L 0 10 d) :
    OneTenHighGrowingPrevious t L 0 10 d ∧ IncomingHistory t L u d := by
  exact P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.refine_supplied_terminal_incoming t L u d hL hu word history

example
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,10,10+u]) :
    OneTenHighGrowingPrevious t L 0 10 d ∧ IncomingHistory t L u d := by
  exact P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.actual_one_ten_seventeen_ten_incoming t L u d hL hu can word

example (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] :=
  bzeroIncomingPrivate[extend_four] q a b c u word

#print axioms P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.incoming_history_preserves_high_history
#print axioms P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.refine_supplied_terminal_incoming
#print axioms P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths.actual_one_ten_seventeen_ten_incoming

open SevenColumn.Certificate Agent124.CodeCert
example : lookupC Agent124.FwdW3.fset (wordCode [5,9,8])=some 0 := by
  decide
