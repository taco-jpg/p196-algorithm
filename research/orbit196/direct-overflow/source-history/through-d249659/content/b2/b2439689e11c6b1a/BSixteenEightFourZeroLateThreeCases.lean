import P196.Direct196Overflow.BSixteenEightFourZeroFourCases
import P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded

/-! SOURCE_ONLY_UNCOMPILED. Preserve the complete SAME four-case history.
The selected actual X is at t-7; its own guard102 gives entrance109. -/
namespace Direct196Overflow.BSixteenEightFourZeroLateThreeCases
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
open Direct196Overflow.BSixteenEightFourZeroFourCases

def LateThreeCaseLowBranchAt (t n : Nat) (d : Nat → Nat) : Prop :=
  FiveCaseLowBranchAt t n d ∧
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
      b+e=1

theorem actual_sixteen_eight_four_zero_late_three_cases
    (t n : Nat) (d : Nat → Nat) (late : 109≤t)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    LateThreeCaseLowBranchAt t n d := by
  have parent := actual_sixteen_eight_four_zero_four_cases t n d can head
  unfold FourCaseLowBranchAt at parent
  rcases parent with ⟨prior,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,lowX5,farX5,lowsX5,farsX5,cutX5,priorBit,lowerBit,upperBit⟩
  have exactBit : b+e=1 := by
    by_contra hn
    have b1 : b=1 := by omega
    have e1 : e=1 := by omega
    have h0 : h=0 := by omega
    have bad : wordPrefix (columnSum x J) 5=[4,14,14,15,11] := by
      simpa only [b1,e1,h0] using headX5
    exact
      _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible
        (t-7) J x (by omega) (by omega) canX bad
  exact ⟨prior,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,lowX5,farX5,lowsX5,farsX5,cutX5,priorBit,lowerBit,upperBit,exactBit⟩

end Direct196Overflow.BSixteenEightFourZeroLateThreeCases
#print axioms Direct196Overflow.BSixteenEightFourZeroLateThreeCases.actual_sixteen_eight_four_zero_late_three_cases
#print axioms Direct196Overflow.BSixteenEightFourZeroLateThreeCases.LateThreeCaseLowBranchAt
