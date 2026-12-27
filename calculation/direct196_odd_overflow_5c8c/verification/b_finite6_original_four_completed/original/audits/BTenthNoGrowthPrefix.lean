import P196.Direct196Overflow.BTenthNoGrowthPrefix

set_option autoImplicit false
set_option Elab.async false
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BTenthNoGrowthPrefix

#check (finite_allowed_ninth_tenth_prefix_empty :
  firstFour 0 0 1=[] ∧ firstFour 0 1 0=[] ∧
  firstFour 1 0 0=[] ∧ firstFour 1 1 0=[])
#check (growing_tenth_four_columns_impossible :
  ∀ (w y x : Nat) (_hw : w≤1) (_hy : y≤1)
    (_hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (_h0 : a∈productStep (tenthInitial w y x) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0)
    (_h3 : d∈productStep c.2 0), False)

#print axioms Direct196Overflow.BTenthNoGrowthPrefix.finite_allowed_ninth_tenth_prefix_empty
#print axioms Direct196Overflow.BTenthNoGrowthPrefix.growing_tenth_four_columns_impossible
