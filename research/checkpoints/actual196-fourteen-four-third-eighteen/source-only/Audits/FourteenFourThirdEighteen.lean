import P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 2=[14,4]) :
    wordPrefix (columnSum d W) 3=[14,4,18] := by
  exact P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual_fourteen_four_extension t W d can word

example
    (t W x : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,4,x])
    (different : x≠18) : False := by
  exact P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual_fourteen_four_non_eighteen_impossible t W x d can word different

#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual_fourteen_four_extension
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual_fourteen_four_non_eighteen_impossible
