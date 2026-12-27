import P196.Direct196Overflow.BEleventhGrowthRelation

set_option autoImplicit false
set_option Elab.async false
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BEleventhGrowthRelation

#check (finite_forbidden_eleventh_prefixes :
  firstFour 0 0 1 1=[] ∧ firstFour 0 1 0 1=[] ∧
  firstFour 1 0 0 0=[] ∧ firstFour 1 1 0 1=[])
#check (literal_eleventh_growth_rule :
  ∀ (w y x u : Nat) (_hw : w≤1) (_hy : y≤1) (_hu : u≤1)
    (_hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (_h0 : a∈productStep (eleventhInitial w y x u) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0)
    (_h3 : d∈productStep c.2 0), u=w-y)
#check (eleventh_growth_balance :
  ∀ (w y x u : Nat) (_hw : w≤1) (_hy : y≤1) (_hu : u≤1)
    (_hy_le : y≤w)
    (_hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (_h0 : a∈productStep (eleventhInitial w y x u) 11)
    (_h1 : b∈productStep a.2 11)
    (_h2 : c∈productStep b.2 0)
    (_h3 : d∈productStep c.2 0), y+u=w)

#print axioms Direct196Overflow.BEleventhGrowthRelation.finite_forbidden_eleventh_prefixes
#print axioms Direct196Overflow.BEleventhGrowthRelation.literal_eleventh_growth_rule
#print axioms Direct196Overflow.BEleventhGrowthRelation.eleventh_growth_balance
