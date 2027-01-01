import P196.Actual196HighFourthEighteenSharp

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

open Actual196HighFourthEighteenSharp

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenSharp.same_chain_eighteen_sharp
example
    (t L K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9]) :
    (columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
    (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7)) := by
  exact @Actual196HighFourthEighteenSharp.same_chain_eighteen_sharp
    t L K d a b c e f hL hp ha hb hc he hKL hmap hgrow hep hf
#print axioms Actual196HighFourthEighteenSharp.same_chain_eighteen_sharp

#check @Actual196HighFourthEighteenSharp.same_chain_eighteen_genuine_sharp
example
    (t L K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9])
    (q : Nat → Nat) (J : Nat)
    (hq : Canonical (orbit 196 (t-1-1-1-1-1-1)) q J)
    (hqw : nextWidth (columnSum q J) J=K)
    (hqmap : ∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i)
    (hqgrow : DecimalDigits.carry (columnSum q J) J=1) :
    ((columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
     (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7))) ∧
    5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
    DecimalDigits.carry (columnSum q J) 5=
      DecimalDigits.carry (columnSum q J) (J-4) ∧
    ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
        columnSum q J 4=4 ∧ columnSum f K 4=13) ∨
     (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
        (columnSum q J 4=13 ∨ columnSum q J 4=18) ∧
        columnSum f K 4=columnSum q J 4)) := by
  exact @Actual196HighFourthEighteenSharp.same_chain_eighteen_genuine_sharp
    t L K d a b c e f hL hp ha hb hc he hKL hmap hgrow hep hf q J hq hqw hqmap hqgrow
#print axioms Actual196HighFourthEighteenSharp.same_chain_eighteen_genuine_sharp

#check @Actual196HighFourthEighteenSharp.refine_sixteen_twelve_eighteen_guarded
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d) :
    SixteenTwelveEighteenGuardedAncestors t L H d := by
  exact @Actual196HighFourthEighteenSharp.refine_sixteen_twelve_eighteen_guarded
    t L H d old
#print axioms Actual196HighFourthEighteenSharp.refine_sixteen_twelve_eighteen_guarded

#check @Actual196HighFourthEighteenSharp.refine_high_fourth_eighteen_guarded
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthGrowingFifthPortHistory t L b p d) :
    HighFourthEighteenGuardedHistory t L b p d := by
  exact @Actual196HighFourthEighteenSharp.refine_high_fourth_eighteen_guarded
    t L b p d old
#print axioms Actual196HighFourthEighteenSharp.refine_high_fourth_eighteen_guarded

#check @Actual196HighFourthEighteenSharp.actual_fifteen_zero_seven_high_fourth_eighteen_guarded
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthEighteenGuardedHistory t L b p d := by
  exact @Actual196HighFourthEighteenSharp.actual_fifteen_zero_seven_high_fourth_eighteen_guarded
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthEighteenSharp.actual_fifteen_zero_seven_high_fourth_eighteen_guarded


#check @Actual196HighFourthEighteenSharp.same_chain_eighteen_sharp
#check @Actual196HighFourthEighteenSharp.same_chain_eighteen_genuine_sharp
#check @Actual196HighFourthEighteenSharp.refine_sixteen_twelve_eighteen_guarded
#check @Actual196HighFourthEighteenSharp.refine_high_fourth_eighteen_guarded
#check @Actual196HighFourthEighteenSharp.actual_fifteen_zero_seven_high_fourth_eighteen_guarded
