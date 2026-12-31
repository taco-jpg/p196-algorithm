import P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory
set_option autoImplicit false

example
    (t L K X : Nat) (d e : Nat → Nat)
    (history : NongrowingHistory t L K X d e) :
    SameNongrowingFour t L K d e :=
  nongrowing_history_preserves_same t L K X d e history

example
    (t L K X : Nat) (d e : Nat → Nat) (hL : 5≤L)
    (history : SameNongrowingFour t L K d e)
    (word : wordPrefix (columnSum d L) 5=[5,9,4,0,X])
    (choice : X=9 ∨ X=14) : NongrowingHistory t L K X d e :=
  same_nongrowing_fifth_earlier_history t L K X d e hL history word choice

example (t L Y : Nat) (d : Nat → Nat) :
    FromTwoFourteenHistory t L Y d = (
  TwoFourteenElevenNineHighFifth.IncomingHistory t L Y d ∧
  ∃ e K Z,
    SameNongrowingFourStep t L d e K [2,14,11,9] [1,7,5,9] ∧
    ((Y=14 ∧ Z=17) ∨ (Y=16 ∧ Z=18)) ∧
    wordPrefix (columnSum e K) 5=[1,7,5,9,Z] ∧
    DecimalDigits.carry (columnSum e K) (K-5)=0 ∧
    OneSevenFiveNineHighFifth.GrowingHistory (t-1) K Z e ∧
    ∃ f J V,
      Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 5≤J ∧
      nextWidth (columnSum f J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f J) J=1 ∧
      OverflowTail [7,5,9] (segment (columnSum f J) 1 3) 10 1 1 ∧
      DecimalDigits.carry (columnSum f J) 4=1 ∧
      DecimalDigits.carry (columnSum f J) (J-4)=0 ∧
      ((Z=17 ∧ V=7) ∨ (Z=18 ∧ V=8)) ∧
      wordPrefix (columnSum f J) 5=[10,15,9,9,V] ∧
      TenFifteenNineNineExactHistory.EarlierHistory ((t-1)-1) J V f) := rfl

example (t L K X : Nat) (d e : Nat → Nat) :
    NongrowingHistory t L K X d e = (
  SameNongrowingFour t L K d e ∧
  wordPrefix (columnSum d L) 5=[5,9,4,0,X] ∧ (X=9 ∨ X=14) ∧
  ∃ Y,
    wordPrefix (columnSum e K) 5=[2,14,11,9,Y] ∧
    ((X=9 ∧ Y=14 ∧ DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
     (X=14 ∧ Y=16 ∧ DecimalDigits.carry (columnSum e K) (K-5)=1)) ∧
    FromTwoFourteenHistory (t-1) K Y e) := rfl

#print FromTwoFourteenHistory
#print NongrowingHistory
#print SameNongrowingFour
#print SameNongrowingFourStep
#print TwoFourteenElevenNineHighFifth.IncomingHistory
#print OneSevenFiveNineHighFifth.GrowingHistory
#print TenFifteenNineNineExactHistory.EarlierHistory
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory.nongrowing_history_preserves_same
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory.same_nongrowing_fifth_earlier_history
