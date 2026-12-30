import Lean
import P196.Direct196Overflow.BSixteenEightFourZeroSeventh
import P196.Direct196Overflow.BFourFourteenFourteenFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole same seventh history and remove only the b=e=h=1 branch.
-/
namespace Direct196Overflow.BSixteenEightFourZeroSeventhRestricted
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Direct196Overflow.BTenNineZeroFourHistory
open Direct196Overflow.BSixteenEightFourZeroFifth
open Direct196Overflow.BSixteenEightFourZeroExactFifth
open Direct196Overflow.BNineNineTenGrowingExclusion
open Direct196Overflow.BSixteenEightFourZeroSeventh
open Direct196Overflow.BFourFourteenFourteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

def RestrictedLowBranchSeventhAt (t n : Nat) (d : Nat → Nat) : Prop :=
  LowBranchSeventhAt t n d ∧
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
      b+e+h≤2

theorem actual_sixteen_eight_four_zero_seventh_restricted
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    RestrictedLowBranchSeventhAt t n d := by
  have parent := actual_sixteen_eight_four_zero_seventh_history t n d can head
  have parentKeep := parent
  obtain ⟨_old,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,lowX5,farX5,lowsX5,farsX5,cutX5⟩ := parent
  have restricted : b+e+h≤2 := by
    by_cases bound : b+e+h≤2
    · exact bound
    · have b1 : b=1 := by omega
      have e1 : e=1 := by omega
      have h1 : h=1 := by omega
      have bad : wordPrefix (columnSum x J) 5=[4,14,14,15,15] := by
        simpa only [b1,e1,h1] using headX5
      exact False.elim
        (actual_four_fourteen_fourteen_fifteen_fifteen_impossible
          (t-7) J x (by omega) canX bad)
  exact ⟨parentKeep,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,lowX5,farX5,lowsX5,farsX5,cutX5,restricted⟩

end Direct196Overflow.BSixteenEightFourZeroSeventhRestricted
#print axioms Direct196Overflow.BSixteenEightFourZeroSeventhRestricted.actual_sixteen_eight_four_zero_seventh_restricted
#print axioms Direct196Overflow.BSixteenEightFourZeroSeventhRestricted.RestrictedLowBranchSeventhAt
