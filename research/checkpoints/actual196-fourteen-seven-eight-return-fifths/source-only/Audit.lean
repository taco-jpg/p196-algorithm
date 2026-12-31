import P196.Actual196NongrowthAdjacency.FourteenSevenEightReturnFifths
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn Actual196FourteenSevenEightReturn
open P196.Actual196NongrowthAdjacency.FourteenSevenEightReturnFifths
set_option autoImplicit false

example
    (t L u : Nat) (d : Nat → Nat)
    (history : TenEighteenFifthHistory t L u d) :
    TenEighteenToFourteenHistory t L 1 u 1 d :=
  ten_eighteen_fifths_forgets t L u d history

#print axioms ten_eighteen_fifths_forgets

example
    (t L u : Nat) (d : Nat → Nat)
    (word : wordPrefix (columnSum d L) 5=[10,18,9*u,12,9])
    (parent : TenEighteenToFourteenHistory t L 1 u 1 d) :
    TenEighteenToFourteenHistory t L 1 u 1 d ∧
      TenEighteenFifthHistory t L u d :=
  refine_supplied_ten_eighteen_fifths t L u d word parent

#print axioms refine_supplied_ten_eighteen_fifths

example
    (t L u : Nat) (d : Nat → Nat)
    (history : TenEighteenFifthHistory t L u d) :
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      H=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] :=
  ten_eighteen_fifths_terminal t L u d history

#print axioms ten_eighteen_fifths_terminal

example
    (t L : Nat) (d : Nat → Nat)
    (parent : FourteenSevenEightReturnHistory t L 1 18 d) :
    FourteenSevenEightReturnHistory t L 1 18 d ∧
    ∃ f H, Canonical (orbit 196 (t-12)) f H ∧ H+3=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] :=
  refine_supplied_fourteen_seven_eight_return_fifths t L d parent

#print axioms refine_supplied_fourteen_seven_eight_return_fifths

example
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,7,8,15,18]) :
    ∃ f H, Canonical (orbit 196 (t-12)) f H ∧ H+3=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] :=
  actual_fourteen_seven_eight_fifteen_eighteen_terminal_fifths t L d hL can word

#print axioms actual_fourteen_seven_eight_fifteen_eighteen_terminal_fifths
