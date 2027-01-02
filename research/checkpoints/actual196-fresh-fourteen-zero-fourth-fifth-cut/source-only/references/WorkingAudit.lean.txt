import P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut.ImportedAudit
open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
set_option autoImplicit false
set_option Elab.async false

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (eOne : carry (ActualColumns (s+1)) (ActualWidth r-4)=1)
    (kOne : carry (ActualColumns (s+2)) (ActualWidth r-4)=1) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 :=
  zero_fourth_next_reflected_pair b s r W ports zero eOne kOne

#check zero_fourth_next_reflected_pair
#print axioms zero_fourth_next_reflected_pair

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns r 3≤17 :=
  zero_fourth_source_fourth_upper b s r W ports zero

#check zero_fourth_source_fourth_upper
#print axioms zero_fourth_source_fourth_upper

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut.ImportedAudit
