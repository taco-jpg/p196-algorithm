import Lean
import P196.Direct196Overflow.BSixteenEightFourZeroExactFifth
import P196.Direct196Overflow.BNineNineTenGrowingExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Append the SAME actual seventh predecessor to the complete exact-fifth history.
Both older nongrowing e cases and both original b/h cases remain explicit.
-/
namespace Direct196Overflow.BSixteenEightFourZeroSeventh
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open _root_.Direct196Overflow.BTenNineZeroFourHistory
open _root_.Direct196Overflow.BSixteenEightFourZeroFifth
open _root_.Direct196Overflow.BSixteenEightFourZeroExactFifth
open _root_.Direct196Overflow.BNineNineTenGrowingExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "acceptedSeventh16840Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def LowBranchSeventhAt (t n : Nat) (d : Nat → Nat) : Prop :=
  ExactLowBranchFifthsAt t n d ∧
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
      actualState J (columnSum x J) 5=⟨0,b,(3+9*h-e)%2,-1,true⟩

theorem actual_sixteen_eight_four_zero_seventh_history
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    LowBranchSeventhAt t n d := by
  have parent := actual_sixteen_eight_four_zero_exact_fifths t n d can head
  have parentKeep := parent
  obtain ⟨_old,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5⟩ := parent
  have earlier := actual_nine_nine_ten_three_twelve_nongrowing_history
    (t-6) J b w bbit canW headW
  have earlierKeep := earlier
  obtain ⟨_bbit,_canW,_headW,_roomW,_clockW,x,e,canX,adX,nextX,mapsX,
    zeroX,rawX,ebit,headX,lowsX,farsX⟩ := earlier
  have canX7 : Canonical (orbit 196 (t-7)) x J := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canX
  let q := columnSum x J
  change Admissible J q at adX
  change nextWidth q J=J at nextX
  change ∀ i,i<J → nextColumns q J i=columnSum w J i at mapsX
  change carry q J=0 at zeroX
  change wordPrefix q 4=[4,9+5*e,15-e,1+4*b+10*e] at headX
  change wordPrefix (fun i => carry q (i+1)) 4=[0,e,1,e] at lowsX
  change wordPrefix (fun i => carry q (J-(i+1))) 4=[1,1,e,b] at farsX
  have low4 : carry q 4=e :=
    congrArg (fun xs : List Nat => xs.getD 3 0) lowsX
  have far4 : carry q (J-4)=b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) farsX
  have w4 : columnSum w J 4=3+9*h :=
    congrArg (fun xs : List Nat => xs.getD 4 0) headW5
  have image4 : nextColumns q J 4=3+9*h := (mapsX 4 (by omega)).trans w4
  have cell := acceptedSeventh16840Ten[ng_cell] q J 4 e b (3+9*h)
    adX (by omega) zeroX low4 far4 image4
  obtain ⟨fifth,far5,low5⟩ := acceptedSeventh16840Ten[ng_old_inverse]
    (q 4) e b (3+9*h) (carry q 5) (carry q (J-5)) cell
    (by omega) (by omega) (by omega) ebit
  have headX5 : wordPrefix q 5=[4,9+5*e,15-e,1+4*b+10*e,10*b+(3+9*h-e)/2] := by
    change wordPrefix q 4 ++ [q 4]=[4,9+5*e,15-e,1+4*b+10*e,10*b+(3+9*h-e)/2]
    rw [headX,fifth]
  have lows5 : wordPrefix (fun i => carry q (i+1)) 5=[0,e,1,e,b] := by
    change wordPrefix (fun i => carry q (i+1)) 4 ++ [carry q 5]=[0,e,1,e,b]
    rw [lowsX,low5]
  have fars5 : wordPrefix (fun i => carry q (J-(i+1))) 5=[1,1,e,b,(3+9*h-e)%2] := by
    change wordPrefix (fun i => carry q (J-(i+1))) 4 ++ [carry q (J-5)]=[1,1,e,b,(3+9*h-e)%2]
    rw [farsX,far5]
  have cut5 : actualState J q 5=⟨0,b,(3+9*h-e)%2,-1,true⟩ :=
    acceptedSeventh16840Ten[nongrowing_next_cut] q J 4 b ((3+9*h-e)%2) zeroX low5 far5
  exact ⟨parentKeep,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5,earlierKeep,
    x,e,canX7,adX,nextX,mapsX,zeroX,rawX,ebit,headX,lowsX,farsX,
    headX5,low5,far5,lows5,fars5,cut5⟩

end Direct196Overflow.BSixteenEightFourZeroSeventh
#print axioms Direct196Overflow.BSixteenEightFourZeroSeventh.actual_sixteen_eight_four_zero_seventh_history
#print axioms Direct196Overflow.BSixteenEightFourZeroSeventh.LowBranchSeventhAt
