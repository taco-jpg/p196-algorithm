import P196.Direct196Overflow.BNinthGrowthRelation

set_option autoImplicit false
set_option Elab.async false
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BNinthGrowthRelation

#check (finite_forbidden_ninth_prefixes :
  firstThree 0 0 0=[] ∧ firstThree 0 1 1=[] ∧
  firstThree 1 0 1=[] ∧ firstThree 1 1 1=[])
#check (literal_ninth_growth_rule :
  ∀ (w y x : Nat) (_hw : w≤1) (_hy : y≤1) (_hx : x≤1)
    (a b c : List Nat × List State)
    (_h0 : a∈productStep (ninthInitial w y x) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0),
    (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
#check (ninth_growth_complement :
  ∀ (w y x : Nat) (_hw : w≤1) (_hy : y≤1) (_hx : x≤1)
    (_hy_le : y≤w) (a b c : List Nat × List State)
    (_h0 : a∈productStep (ninthInitial w y x) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0), w+x=1)

#print axioms Direct196Overflow.BNinthGrowthRelation.finite_forbidden_ninth_prefixes
#print axioms Direct196Overflow.BNinthGrowthRelation.literal_ninth_growth_rule
#print axioms Direct196Overflow.BNinthGrowthRelation.ninth_growth_complement
