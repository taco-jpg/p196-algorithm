import P196.Actual196NongrowthAdjacency.FreshFourteenZeroEighteenReturn
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroEighteenReturn.ImportedAudit
open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthRestriction
open P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn
set_option autoImplicit false
set_option Elab.async false

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0) (eighteen : ActualColumns r 3=18) :
    ZeroEighteenData b s r W L Q B :=
  refine_supplied_zero_eighteen_return b s r W L Q B ports rows event zero eighteen

example (b s r W L : Nat) (Q B : Nat → Nat) :
    ZeroEighteenData b s r W L Q B = (FreshFourteenSmallFourthPortsData b s r W ∧
  ReturnRows (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
  ReturnInteriorAt (ActualWidth r) W
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2 ∧
  ZeroFourthCarryRestriction b s r ∧
  ActualColumns b 3=0 ∧ ActualColumns r 3=18 ∧ ActualColumns r 2=9 ∧
  carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
  carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
  carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
  carry (ActualColumns (s+3)) (ActualWidth r-4)=1 ∧
  EighteenReturnTrace L (ActualColumns (r+1)) (ActualColumns (r+2)) Q B) := rfl

#check refine_supplied_zero_eighteen_return
#print axioms refine_supplied_zero_eighteen_return
#check ZeroEighteenData
#print axioms ZeroEighteenData
end P196.Actual196NongrowthAdjacency.FreshFourteenZeroEighteenReturn.ImportedAudit
