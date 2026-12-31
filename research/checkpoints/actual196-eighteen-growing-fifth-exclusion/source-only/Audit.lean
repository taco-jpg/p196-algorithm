import P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF
open Actual196FourteenSourceEighteenBranch Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenOneGrowing
open Actual196FourteenSourceEighteenOneGrowingContinuation
open Actual196FourteenSourceEighteenOneNongrowing
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceEighteenNongrowingReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenEighteenDescent
open P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
set_option autoImplicit false

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[15,3,6,0]) :
    columnSum d L 4≤4 :=
  actual_fifteen_three_six_zero_fifth_upper t L d hL can word

#print axioms actual_fifteen_three_six_zero_fifth_upper

example
    (t K H r : Nat) (e f : Nat → Nat) (hK : 5≤K)
    (eCan : Canonical (orbit 196 t) e K)
    (fCan : Canonical (orbit 196 (t-1)) f H)
    (join : H+1=K)
    (ports : EighteenBranchNongrowingPorts (columnSum e K) K r 1)
    (map : ∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i)
    (alternatives : SixNineNineGrowingCases (columnSum f H) H r 1) : False :=
  supplied_six_nine_nine_growing_impossible t K H r e f hK eCan fCan join ports map alternatives

#print axioms supplied_six_nine_nine_growing_impossible

example
    (t L r : Nat) (d : Nat → Nat) (hL : 5≤L)
    (parent : TwelveEighteenOnePrehistory t L r d) :
    TwelveEighteenOnePrehistory t L r d ∧ EarlierFourteen t L :=
  twelve_eighteen_one_prehistory_earlier t L r d hL parent

#print axioms twelve_eighteen_one_prehistory_earlier

example
    (t L r c : Nat) (d : Nat → Nat) (hL : 5≤L) (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,18,18,2+2*r+9*c]) :
    EarlierFourteen t L :=
  actual_twelve_eighteen_earlier_fourteen t L r c d hL hr hc can word

#print axioms actual_twelve_eighteen_earlier_fourteen

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzone : z = 1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ SixteenStepReturn t L :=
  seven_step_eighteen_strict_return t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzone

#print axioms seven_step_eighteen_strict_return

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      (SixteenStepReturn t L ∨ p=0 ∨ (p=1 ∧ z=0 ∧ r=1)) :=
  seven_step_return_or_two_residuals t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history

#print axioms seven_step_return_or_two_residuals
