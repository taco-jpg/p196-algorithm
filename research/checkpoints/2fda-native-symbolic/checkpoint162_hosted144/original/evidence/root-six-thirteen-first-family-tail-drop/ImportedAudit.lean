import P196.Actual196SixThirteenFirstFamilyTailDrop

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh
open Actual196SixThirteenOneNineFirstFamily

open Actual196SixThirteenFirstFamilyTailDrop
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenFirstFamilyTailDrop.six_six_small_sixth_seventh_bound
example
    (S T : Nat) (hS2 : 2≤S) (hS9 : S≤9) (s : List Nat)
    (h : OverflowTail [6,3,8,6,S,T] s 15 1 1) : S≤T+2 := by
  exact @Actual196SixThirteenFirstFamilyTailDrop.six_six_small_sixth_seventh_bound S T hS2 hS9 s h
#print axioms Actual196SixThirteenFirstFamilyTailDrop.six_six_small_sixth_seventh_bound

#check @Actual196SixThirteenFirstFamilyTailDrop.actual_six_six_small_sixth_seventh_bound
example
    (t L S T : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hS2 : 2≤S) (hS9 : S≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,6,3,8,6,S,T]) : S≤T+2 := by
  exact @Actual196SixThirteenFirstFamilyTailDrop.actual_six_six_small_sixth_seventh_bound t L S T d hL hS2 hS9 hd hp
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_six_six_small_sixth_seventh_bound

#check @Actual196SixThirteenFirstFamilyTailDrop.actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,10,5]) : False := by
  exact @Actual196SixThirteenFirstFamilyTailDrop.actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible t L d hL hd hp
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible

#check @Actual196SixThirteenFirstFamilyTailDrop.actual_first_family_lower_head_tail_bits
example
    (t L n b c : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hn : n<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=
      [12,12,6,16,12,1+9*b,5+n+9*c]) :
    b=0 ∨ n=1 ∨ c=1 := by
  exact @Actual196SixThirteenFirstFamilyTailDrop.actual_first_family_lower_head_tail_bits t L n b c d hL hn hb hc hd hp
#print axioms Actual196SixThirteenFirstFamilyTailDrop.actual_first_family_lower_head_tail_bits


#check @Actual196SixThirteenFirstFamilyTailDrop.six_six_small_sixth_seventh_bound
#check @Actual196SixThirteenFirstFamilyTailDrop.actual_six_six_small_sixth_seventh_bound
#check @Actual196SixThirteenFirstFamilyTailDrop.actual_twelve_twelve_six_sixteen_twelve_ten_five_impossible
#check @Actual196SixThirteenFirstFamilyTailDrop.actual_first_family_lower_head_tail_bits
