import P196.Direct196Overflow.BSixteenEightFourZeroCase100SeventhThreeTwelve
import P196.Direct196Overflow.BCase100SelectedSevenPrefixReturn
import P196.Direct196Overflow.BSixteenEightFourZeroSelectedNineFourteenEight
import P196.Direct196Overflow.SelectedXSeventhSevenPhysical
import P196.Direct196Overflow.SelectedXLowSeventhPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete supplied late case100 ancestry on the same actual rows.
The selected original D fifth domain, neutral-nine port and thirteenth-column
port remain explicit and are retained in the result. The four flat links are
projected from the original history, then joined to its selected U by canonical
uniqueness. No predecessor is reselected and no generic16840 exclusion is claimed.
-/
namespace Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes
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

def LateSelectedSevenPrefixesAt (t n : Nat) (d : Nat → Nat) : Prop :=
  ((4≤columnSum d n 4 ∧ columnSum d n 4≤9) ∨
   (13≤columnSum d n 4 ∧ columnSum d n 4≤18)) ∧
  (columnSum d n 4=9 → carry (columnSum d n) (n-5)=0) ∧
  (columnSum d n 4=13 → columnSum d n 5=5 ∨ columnSum d n 5=14) ∧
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
      (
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
      b=1 ∧ e=0 ∧ h=0
      ) ∧
      _root_.Direct196Overflow.BCase100SelectedSevenPrefixReturn.FourNineFifteenFiveElevenSelectedSevenAt (t-7) J x

theorem actual_sixteen_eight_four_zero_selected_seven_prefixes
    (t n : Nat) (d : Nat → Nat) (late : 109≤t)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0])
    (selected : (4≤columnSum d n 4 ∧ columnSum d n 4≤9) ∨
                (13≤columnSum d n 4 ∧ columnSum d n 4≤18))
    (neutral : columnSum d n 4=9 → carry (columnSum d n) (n-5)=0)
    (selectedPort : columnSum d n 4=13 →
      columnSum d n 5=5 ∨ columnSum d n 5=14) :
    LateSelectedSevenPrefixesAt t n d := by
  have original :=
    _root_.Direct196Overflow.BSixteenEightFourZeroCase100SeventhThreeTwelve.actual_sixteen_eight_four_zero_late_seventh_three_twelve
      t n d late can head
  unfold _root_.Direct196Overflow.BSixteenEightFourZeroCase100SeventhThreeTwelve.LateOneCaseSeventhThreeTwelveAt at original
  rcases original with ⟨prior,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,wholeXBody,originalHistory⟩
  have xFields := wholeXBody
  rcases xFields with ⟨canX,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,lowX5,farX5,lowsX5,farsX5,cutX5,priorBit,lowerBit,upperBit,exactBit,
    b1,e0,h0⟩
  have base : SixteenEightFourZeroEarlierAt t n d := prior.1.1.1.1.1
  obtain ⟨_can0,_head0,_room0,_clock0,r1,r2,r3,r4,h1,h2,h3,h4,_history4⟩ := base
  obtain ⟨_can1,ad1,_next1,maps1,zero1,_no1,head1,_lows1,_fars1,_cuts1⟩ := h1
  obtain ⟨_can2,ad2,_next2,maps2,zero2,_no2,head2,_lows2,_fars2,_cuts2⟩ := h2
  obtain ⟨_can3,ad3,_next3,maps3,zero3,_no3,head3,_lows3,_fars3,_cuts3⟩ := h3
  obtain ⟨can4,ad4,_next4,maps4,zero4,_no4,_head4,_lows4,_fars4,_cuts4⟩ := h4
  have can4' : Canonical (orbit 196 (t-4)) r4 n := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using can4
  have digits := (SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2
  have columnsSame : ∀ i,i<n → columnSum r4 n i=columnSum u n i := by
    intro i fit
    unfold columnSum reflected
    rw [digits i fit,digits (n-1-i) (by omega)]
  have mapsV4 : ∀ i,i<n → nextColumns (columnSum v R) R i=columnSum r4 n i := by
    intro i fit
    exact (mapsV i fit).trans (columnsSame i fit).symm
  have sameFive : wordPrefix (columnSum r4 n) 5=wordPrefix (columnSum u n) 5 := by
    change [columnSum r4 n 0,columnSum r4 n 1,columnSum r4 n 2,
      columnSum r4 n 3,columnSum r4 n 4] =
      [columnSum u n 0,columnSum u n 1,columnSum u n 2,
       columnSum u n 3,columnSum u n 4]
    rw [columnsSame 0 (by omega),columnsSame 1 (by omega),
      columnsSame 2 (by omega),columnsSame 3 (by omega),columnsSame 4 (by omega)]
  have head4Five : wordPrefix (columnSum r4 n) 5=[1,0,10,4,10] :=
    sameFive.trans headU5
  have wFive : wordPrefix (columnSum w J) 5=[9,9,10,12,3] := by
    simpa only [b1,h0] using headW5
  have adV : Admissible R (columnSum v R) := canonical_admissible _ _ _ canV
  have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have widthRJ : R=J+1 := by omega
  have widthNJ : n=J+2 := by omega
  have selectedFar5 : carry (columnSum x J) (J-5)=1 := by
    simpa only [e0,h0] using farX5
  have banNineFourteenEight :
      wordPrefix (columnSum x J) 8=[4,9,15,5,11,9,14,8] → False := by
    intro xHead
    exact
      _root_.Direct196Overflow.BSixteenEightFourZeroSelectedNineFourteenEight.selected_caller_nine_fourteen_eight_impossible
        J (columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)
        (columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)
        roomJ adX adW
        (by simpa only [←widthRJ] using adV)
        (by simpa only [←widthNJ] using ad4)
        (by simpa only [←widthNJ] using ad3)
        (by simpa only [←widthNJ] using ad2)
        (by simpa only [←widthNJ] using ad1)
        (by simpa only [←widthNJ] using adD)
        zeroX oneW
        (by simpa only [←widthRJ] using oneV)
        (by simpa only [←widthNJ] using zero4)
        (by simpa only [←widthNJ] using zero3)
        (by simpa only [←widthNJ] using zero2)
        (by simpa only [←widthNJ] using zero1)
        mapsX
        (by simpa only [←widthRJ] using mapsW)
        (by simpa only [←widthNJ,←widthRJ] using mapsV4)
        (by simpa only [←widthNJ] using maps4)
        (by simpa only [←widthNJ] using maps3)
        (by simpa only [←widthNJ] using maps2)
        (by simpa only [←widthNJ] using maps1)
        xHead wFive headV5 head4Five head3 head2 head1
        selected (by simpa only [←widthNJ] using neutral)
  have banFifteenSeven :
      wordPrefix (columnSum x J) 7=[4,9,15,5,11,15,7] →
        7≤columnSum x J 7 → False := by
    intro xHead xEighth
    exact
      _root_.Direct196Overflow.SelectedXSeventhSevenPhysical.selected_thirteen_port_x_fifteen_seven_impossible
        J (columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)
        (columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)
        roomJ adX adW
        (by simpa only [←widthRJ] using adV)
        (by simpa only [←widthNJ] using ad4)
        (by simpa only [←widthNJ] using ad3)
        (by simpa only [←widthNJ] using ad2)
        (by simpa only [←widthNJ] using ad1)
        zeroX oneW
        (by simpa only [←widthRJ] using oneV)
        (by simpa only [←widthNJ] using zero4)
        (by simpa only [←widthNJ] using zero3)
        (by simpa only [←widthNJ] using zero2)
        (by simpa only [←widthNJ] using zero1)
        mapsX
        (by simpa only [←widthRJ] using mapsW)
        (by simpa only [←widthNJ,←widthRJ] using mapsV4)
        (by simpa only [←widthNJ] using maps4)
        (by simpa only [←widthNJ] using maps3)
        (by simpa only [←widthNJ] using maps2)
        (by simpa only [←widthNJ] using maps1)
        xHead xEighth wFive headV5 head4Five head3 head2 head1 selectedPort
  have banFifteenLow :
      wordPrefix (columnSum x J) 6=[4,9,15,5,11,15] →
        3≤columnSum x J 6 → columnSum x J 6≤5 →
        3≤columnSum x J 7 → False := by
    intro xHead xLower xUpper xEighth
    exact
      _root_.Direct196Overflow.SelectedXLowSeventhPhysical.selected_thirteen_port_x_fifteen_low_seventh_impossible
        J (columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)
        (columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)
        roomJ adX adW
        (by simpa only [←widthRJ] using adV)
        (by simpa only [←widthNJ] using ad4)
        (by simpa only [←widthNJ] using ad3)
        (by simpa only [←widthNJ] using ad2)
        (by simpa only [←widthNJ] using ad1)
        zeroX oneW
        (by simpa only [←widthRJ] using oneV)
        (by simpa only [←widthNJ] using zero4)
        (by simpa only [←widthNJ] using zero3)
        (by simpa only [←widthNJ] using zero2)
        (by simpa only [←widthNJ] using zero1)
        mapsX
        (by simpa only [←widthRJ] using mapsW)
        (by simpa only [←widthNJ,←widthRJ] using mapsV4)
        (by simpa only [←widthNJ] using maps4)
        (by simpa only [←widthNJ] using maps3)
        (by simpa only [←widthNJ] using maps2)
        (by simpa only [←widthNJ] using maps1)
        xHead xLower xUpper xEighth wFive headV5 head4Five head3 head2 head1 selectedPort
  have selectedHistory :=
    _root_.Direct196Overflow.BCase100SelectedSevenPrefixReturn.refine_four_nine_fifteen_five_eleven_selected_seven
      (t-7) J x selectedFar5 banNineFourteenEight banFifteenSeven banFifteenLow originalHistory
  exact ⟨selected,neutral,selectedPort,prior,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierW,
    x,e,wholeXBody,selectedHistory⟩

end Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes
#print axioms Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes.actual_sixteen_eight_four_zero_selected_seven_prefixes
#print axioms Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes.LateSelectedSevenPrefixesAt
