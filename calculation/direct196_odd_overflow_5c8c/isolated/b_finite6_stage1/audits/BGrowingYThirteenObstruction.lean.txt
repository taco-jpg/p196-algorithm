import P196.Direct196Overflow.BGrowingYThirteenObstruction

set_option autoImplicit false
set_option Elab.async false
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BGrowingYThirteenObstruction

#check (finite_thirteen_growing_y_prefix_empty :
  firstFive 0 0=[] ∧ firstFive 0 1=[] ∧
  firstFive 1 0=[] ∧ firstFive 1 1=[])
#check (growing_y_thirteen_five_columns_impossible :
  ∀ (p q : Nat) (_hp : p≤1) (_hq : q≤1)
    (a b c d e : List Nat × List State)
    (_h0 : a∈productStep (thirteenInitial p q) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0)
    (_h3 : d∈productStep c.2 0)
    (_h4 : e∈productStep d.2 0), False)

#print axioms Direct196Overflow.BGrowingYThirteenObstruction.finite_thirteen_growing_y_prefix_empty
#print axioms Direct196Overflow.BGrowingYThirteenObstruction.growing_y_thirteen_five_columns_impossible
