import P196.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Direct196Overflow.BTenNineZeroFourHistory
open Direct196Overflow.BSixteenEightFourZeroFifth
open Direct196Overflow.BSixteenEightFourZeroExactFifth
open Direct196Overflow.BNineNineTenGrowingExclusion
open Direct196Overflow.BSixteenEightFourZeroSeventh
open Direct196Overflow.BSixteenEightFourZeroSeventhRestricted
open Direct196Overflow.BSixteenEightFourZeroFiveCases
open Direct196Overflow.BFourNineFifteenFiveSixteenImpossible
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Direct196Overflow.BSixteenEightFourZeroLateThreeCases


open Direct196Overflow.BSixteenEightFourZeroLateOneCase

open Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenHistory

example
    (t n : Nat) (d : Nat → Nat) (late : 109≤t)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0])
    (selected : (4≤columnSum d n 4 ∧ columnSum d n 4≤9) ∨
                (13≤columnSum d n 4 ∧ columnSum d n 4≤18)) :
    SelectedCallerLateOneCaseAt t n d :=
  Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenHistory.actual_selected_caller_late_one_case t n d late can head selected

example (t n : Nat) (d : Nat → Nat) :
  SelectedCallerLateOneCaseAt t n d = (FiveCaseLowBranchAt t n d ∧
  ∃ (u v w : Nat → Nat) (R J b h : Nat),
    Canonical (orbit 196 (t-4)) u n ∧ OneZeroTenFourEarlierAt (t-4) n u ∧
    carry (columnSum u n) (n-4)=1 ∧
    Canonical (orbit 196 (t-5)) v R ∧ TenNineZeroFourEarlierAt (t-5) R v ∧
    R+1=n ∧ nextWidth (columnSum v R) R=n ∧ carry (columnSum v R) R=1 ∧
    (∀ i,i<n → nextColumns (columnSum v R) R i=columnSum u n i) ∧
    Canonical (orbit 196 (t-6)) w J ∧ Admissible J (columnSum w J) ∧
    8≤J ∧ J+1=R ∧ nextWidth (columnSum w J) J=R ∧ carry (columnSum w J) J=1 ∧
    (∀ i,i<R → nextColumns (columnSum w J) J i=columnSum v R i) ∧
    b<2 ∧ h<2 ∧ wordPrefix (columnSum w J) 4=[9,9,10,3+9*b] ∧
    carry (columnSum w J) 4=b ∧ carry (columnSum w J) (J-4)=h ∧
    5≤columnSum v R 4 ∧ columnSum v R 4≤9 ∧
    columnSum w J 4=columnSum v R 4-3+9*h ∧ carry (columnSum w J) 5=h ∧
    columnSum v R 4=6 ∧ columnSum u n 4=10 ∧
    carry (columnSum v R) (R-4)=0 ∧
    wordPrefix (columnSum u n) 5=[1,0,10,4,10] ∧
    wordPrefix (columnSum v R) 5=[10,9,0,4,6] ∧
    wordPrefix (columnSum w J) 5=[9,9,10,3+9*b,3+9*h] ∧
    NineNineTenEarlierAt (t-6) J b w ∧
    ∃ (x : Nat → Nat) (e : Nat),
      Canonical (orbit 196 (t-7)) x J ∧ Admissible J (columnSum x J) ∧
      nextWidth (columnSum x J) J=J ∧
      (∀ i,i<J → nextColumns (columnSum x J) J i=columnSum w J i) ∧
      carry (columnSum x J) J=0 ∧
      NoOverflow [9,9,10,3+9*b] (wordPrefix (columnSum x J) 4) 0 0 ∧
      e<2 ∧ wordPrefix (columnSum x J) 4=[4,9+5*e,15-e,1+4*b+10*e] ∧
      wordPrefix (fun i => carry (columnSum x J) (i+1)) 4=[0,e,1,e] ∧
      wordPrefix (fun i => carry (columnSum x J) (J-(i+1))) 4=[1,1,e,b] ∧
      wordPrefix (columnSum x J) 5=
        [4,9+5*e,15-e,1+4*b+10*e,10*b+(3+9*h-e)/2] ∧
      carry (columnSum x J) 5=b ∧
      carry (columnSum x J) (J-5)=(3+9*h-e)%2 ∧
      wordPrefix (fun i => carry (columnSum x J) (i+1)) 5=[0,e,1,e,b] ∧
      wordPrefix (fun i => carry (columnSum x J) (J-(i+1))) 5=
        [1,1,e,b,(3+9*h-e)%2] ∧
      actualState J (columnSum x J) 5=⟨0,b,(3+9*h-e)%2,-1,true⟩ ∧
      b+e+h≤2 ∧
      1≤b+e ∧
      b+h≤1 ∧
      b+e=1 ∧
      b=1 ∧ e=0 ∧ h=0 ∧
      columnSum x J 5≠13) := rfl

#print axioms Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenHistory.actual_selected_caller_late_one_case
#print axioms Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenHistory.SelectedCallerLateOneCaseAt
