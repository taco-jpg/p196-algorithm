import P196.Actual196SixTwelveFourteenNineGrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196SixTwelveFourteenNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196SixTwelveFourteenNineGrowingContinuation

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,9]) :
    (0<t ∧ 7≤L ∧ wordPrefix (columnSum d L) 4=[6,12,14,9] ∧
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[3,6,7,4] ∧
      NoOverflow [6,12,14,9] (wordPrefix (columnSum e K) 4) 0 0) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[15,6,17,10] ∧
      OverflowTail [12,14,9] (segment (columnSum e K) 1 3) 15 1 1 ∧
      ∃ (n : Nat) (f : Nat → Nat) (J : Nat),
        n<2 ∧ SevenColumn.carry 6 1=0 ∧ SevenColumn.carry 17 0=1 ∧
        SevenColumn.carry 10 1=1 ∧ SevenColumn.carry 10 n=1 ∧
        6≤J ∧ (t-1)-1<t-1 ∧
        SameNongrowingFourStep (t-1) K e f J [15,6,17,10] [7,13,8,5]))) ∧
  (0<t ∧ 7≤L ∧ wordPrefix (columnSum d L) 4=[6,12,14,9] ∧
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[3,6,7,4] ∧
      NoOverflow [6,12,14,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      (0<(t-1) ∧ 6≤(K) ∧ wordPrefix (columnSum (e) (K)) 4=[3,6,7,4] ∧
    ∃ (eThree : Nat → Nat) (KThree aThree bThree cThree nThree : Nat),
    Canonical (orbit 196 ((t-1)-1)) eThree KThree ∧ 5≤KThree ∧ (t-1)-1<(t-1) ∧
    KThree+1=(K) ∧ nextWidth (columnSum eThree KThree) KThree=(K) ∧
    (∀ i, i<(K) → nextColumns (columnSum eThree KThree) KThree i=columnSum (e) (K) i) ∧
    DecimalDigits.carry (columnSum eThree KThree) KThree=1 ∧
    aThree<2 ∧ bThree<2 ∧ cThree<2 ∧ nThree<2 ∧ cThree≤bThree ∧
    wordPrefix (columnSum eThree KThree) 4=[12,3+9*aThree,4+9*bThree,9*cThree] ∧
    OverflowTail [6,7,4] (segment (columnSum eThree KThree) 1 3) 12 1 1 ∧
    SevenColumn.carry (3+9*aThree) 1=aThree ∧
    SevenColumn.carry (4+9*bThree) aThree=bThree ∧
    SevenColumn.carry (9*cThree) bThree=cThree ∧
    SevenColumn.carry (9*cThree) nThree=cThree)) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[15,6,17,10] ∧
      OverflowTail [12,14,9] (segment (columnSum e K) 1 3) 15 1 1 ∧
      ∃ (n : Nat) (f : Nat → Nat) (J : Nat),
        n<2 ∧ SevenColumn.carry 6 1=0 ∧ SevenColumn.carry 17 0=1 ∧
        SevenColumn.carry 10 1=1 ∧ SevenColumn.carry 10 n=1 ∧
        6≤J ∧ (t-1)-1<t-1 ∧
        SameNongrowingFourStep (t-1) K e f J [15,6,17,10] [7,13,8,5] ∧
        (0<((t-1)-1) ∧ 6≤(J) ∧ wordPrefix (columnSum (f) (J)) 4=[7,13,8,5] ∧
    ∃ (eSeven : Nat → Nat) (KSeven aSeven bSeven cSeven nSeven : Nat),
    Canonical (orbit 196 (((t-1)-1)-1)) eSeven KSeven ∧ 5≤KSeven ∧ ((t-1)-1)-1<((t-1)-1) ∧
    KSeven+1=(J) ∧ nextWidth (columnSum eSeven KSeven) KSeven=(J) ∧
    (∀ i, i<(J) → nextColumns (columnSum eSeven KSeven) KSeven i=columnSum (f) (J) i) ∧
    DecimalDigits.carry (columnSum eSeven KSeven) KSeven=1 ∧
    aSeven<2 ∧ bSeven<2 ∧ cSeven<2 ∧ nSeven<2 ∧
    wordPrefix (columnSum eSeven KSeven) 4=[16,6+9*aSeven,2+9*bSeven,3+9*cSeven] ∧
    OverflowTail [13,8,5] (segment (columnSum eSeven KSeven) 1 3) 16 1 1 ∧
    SevenColumn.carry (6+9*aSeven) 1=aSeven ∧
    SevenColumn.carry (2+9*bSeven) aSeven=bSeven ∧
    SevenColumn.carry (3+9*cSeven) bSeven=cSeven ∧
    SevenColumn.carry (3+9*cSeven) nSeven=cSeven)))) := by
  exact Actual196SixTwelveFourteenNineGrowingContinuation.actual_six_twelve_fourteen_nine_growing_continuation t L d hL hd hp

#check @Actual196SixTwelveFourteenNineGrowingContinuation.actual_six_twelve_fourteen_nine_growing_continuation
#print axioms Actual196SixTwelveFourteenNineGrowingContinuation.actual_six_twelve_fourteen_nine_growing_continuation

#check @Actual196SixTwelveFourteenNineGrowingContinuation.actual_six_twelve_fourteen_nine_growing_continuation
