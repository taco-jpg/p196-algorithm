import P196.Actual196HighFourthThirteenSeventeenSharp

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthSelectedGenuineFifth
open Actual196HighFourthThirteenSeventeenSharp

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthThirteenSeventeenSharp.same_chain_lower_sixth_pairs
example
    (t L H K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L) (hH : H=13 ∨ H=17)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9]) :
    SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5) := by
  exact @Actual196HighFourthThirteenSeventeenSharp.same_chain_lower_sixth_pairs
    t L H K d a b c e f hL hH hp ha hb hc he hKL hmap hgrow hep hf
#print axioms Actual196HighFourthThirteenSeventeenSharp.same_chain_lower_sixth_pairs

#check @Actual196HighFourthThirteenSeventeenSharp.same_actual_lower_sixth_growing
example
    (t K J H : Nat) (f q : Nat → Nat)
    (hK : 6≤K)
    (hselected : SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5))
    (hq : Canonical (orbit 196 (t-1)) q J)
    (hqw : nextWidth (columnSum q J) J=K)
    (hqmap : ∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i)
    (hqgrow : DecimalDigits.carry (columnSum q J) J=1)
    (hfp : wordPrefix (columnSum f K) 4=[5,14,9,9]) :
    GenuineLowerSixthPorts H K J f q := by
  exact @Actual196HighFourthThirteenSeventeenSharp.same_actual_lower_sixth_growing
    t K J H f q hK hselected hq hqw hqmap hqgrow hfp
#print axioms Actual196HighFourthThirteenSeventeenSharp.same_actual_lower_sixth_growing


#check @Actual196HighFourthThirteenSeventeenSharp.same_chain_lower_sixth_pairs
#check @Actual196HighFourthThirteenSeventeenSharp.same_actual_lower_sixth_growing
