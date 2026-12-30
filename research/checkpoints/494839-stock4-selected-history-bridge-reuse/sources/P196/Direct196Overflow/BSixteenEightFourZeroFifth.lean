import Lean
import P196.Direct196Overflow.BTenNineZeroFourHistory

/-! SOURCE_ONLY_UNCOMPILED.
Couple the SAME two growing fifth columns to the outgoing nongrowing far cut.
The original actual low16840 history is retained whole.
-/
namespace Direct196Overflow.BSixteenEightFourZeroFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Direct196Overflow.BTenNineZeroFourHistory
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction (growing_source_balance)
open SevenColumn (lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "accepted16840FifthTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem shared_fifth_interval (u v w b h f g : Nat)
    (bb : b<2) (hb : h<2) (fb : f<2) (gb : g<2)
    (lower : 9≤u)
    (imageU : u=v%10+4+f)
    (imageV : v=(w+b)%10+(3+9*b+h)%10)
    (reverseV : f=(v+g)/10) : 5≤v ∧ v≤9 := by
  have upper : v≤13 := by omega
  constructor <;> omega

def LowBranchFifthsAt (t n : Nat) (d : Nat → Nat) : Prop :=
  SixteenEightFourZeroEarlierAt t n d ∧ 10≤n ∧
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
    columnSum w J 4=columnSum v R 4-3+9*h ∧ carry (columnSum w J) 5=h

theorem actual_sixteen_eight_four_zero_shared_fifths
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    LowBranchFifthsAt t n d := by
  have parent := previous_sixteen_eight_four_zero t n d can head
  have parentKeep := parent
  obtain ⟨_can,_head,roomN,_clock,r1,r2,r3,u,_h1,_h2,_h3,h4,historyU⟩ := parent
  have historyUKeep := historyU
  have adU : Admissible n (columnSum u n) := h4.2.1
  have uFar4 : carry (columnSum u n) (n-4)=1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) h4.2.2.2.2.2.2.2.2.1
  obtain ⟨canU,_headU,_roomU,_clockU,v,R,f,canV,adV,roomR,widthV,nextV,mapsV,
    oneV,fbit,_tailV,headV,_lV1,_fV1,_lV2,_fV2,_lV3,_fV3,lowV4,farV4,
    _cutV1,_cutV2,_cutV3,_cutV4,historyVRaw⟩ := historyU
  have canV5 : Canonical (orbit 196 (t-5)) v R := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canV
  have historyV : TenNineZeroFourEarlierAt (t-5) R v := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using historyVRaw
  have historyVKeep := historyV
  obtain ⟨_canV,_headV,_roomV,_clockV,w,J,b,h,canW,adW,roomJ,_clockW,
    widthW,nextW,mapsW,oneW,bbit,hbit,_tailW,headW,
    _lowW1,_farW1,_lowW2,_farW2,_lowW3,_farW3,lowW4,farW4,
    _cutW1,_cutW2,_cutW3,_cutW4,_seven,_eight⟩ := historyV
  have canW6 : Canonical (orbit 196 (t-6)) w J := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canW
  let p := columnSum u n
  let q := columnSum v R
  let r := columnSum w J
  change Admissible n p at adU
  change Admissible R q at adV
  change Admissible J r at adW
  change carry p (n-4)=1 at uFar4
  change carry q R=1 at oneV
  change carry q 4=0 at lowV4
  change carry q (R-4)=f at farV4
  change wordPrefix q 4=[10,9,0,4] at headV
  change ∀ i,i<n → nextColumns q R i=p i at mapsV
  change carry r J=1 at oneW
  change carry r 4=b at lowW4
  change carry r (J-4)=h at farW4
  change wordPrefix r 4=[9,9,10,3+9*b] at headW
  change ∀ i,i<R → nextColumns r J i=q i at mapsW
  have sourceV3 : q 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) headV
  have sourceW2 : r 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) headW
  have sourceW3 : r 3=3+9*b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) headW
  have uReverse := (folded_carry_transition p n 4 (by omega) adU.2.2.2.1).2
  rw [uFar4] at uReverse
  have uBit := carry_bounded p n adU.2.2.1 (n-1-4) (by omega)
  have uLower : 9≤p 4 := by omega
  have imageV4 : nextColumns q R 4=p 4 := mapsV 4 (by omega)
  have emissionV := accepted16840FifthTen[growing_emission]
    q R 4 adV (by decide) (by omega) oneV
  rw [imageV4,lowV4,sourceV3,farV4] at emissionV
  have emitU : p 4=q 4%10+4+f := by omega
  have imageW4 : nextColumns r J 4=q 4 := mapsW 4 (by omega)
  have emissionW := accepted16840FifthTen[growing_emission]
    r J 4 adW (by decide) (by omega) oneW
  rw [imageW4,lowW4,sourceW3,farW4] at emissionW
  have emitV : q 4=(r 4+b)%10+(3+9*b+h)%10 := emissionW
  let g := carry q (R-1-4)
  have gbit : g<2 := by
    have hh := carry_bounded q R adV.2.2.1 (R-1-4) (by omega)
    omega
  have vReverse : f=(q 4+g)/10 := by
    have hh := (folded_carry_transition q R 4 (by omega) adV.2.2.2.1).2
    rw [farV4] at hh
    exact hh
  obtain ⟨lower,upper⟩ := shared_fifth_interval (p 4) (q 4) (r 4) b h f g
    bbit hbit fbit gbit uLower emitU emitV vReverse
  let z := carry r (J-5)
  have zbit : z<2 := by
    have hh := carry_bounded r J adW.2.2.1 (J-5) (Nat.sub_le J 5)
    omega
  have sourceBound : r 4<19 := by
    have hh := adW.2.2.1 4 (by omega)
    omega
  have previous : SevenColumn.carry (3+9*b) h=b := by
    change (3+9*b+h)/10=b
    omega
  have back : SevenColumn.carry (r 4) z=h := by
    have hh := (folded_carry_transition r J 4 (by omega) adW.2.2.2.1).2
    rw [farW4,show J-1-4=J-5 by omega] at hh
    exact hh.symm
  have balance : 3+(q 4-3)=lowDigit (r 4) b+lowDigit (3+9*b) h := by
    rw [show 3+(q 4-3)=q 4 by omega]
    exact emissionW
  obtain ⟨fifth,stepCarry⟩ := growing_source_balance 3 (q 4-3) b (r 4) h z
    (by omega) (by omega) bbit sourceBound hbit zbit previous balance back
  have low5 : carry r 5=h := by
    change (r 4+carry r 4)/10=h
    rw [lowW4]
    exact stepCarry
  have roomJ8 : 8≤J := by
    by_cases wide : 8≤J
    · exact wide
    · have seven : J=7 := by omega
      have reflection := adW.2.2.2.1 2 (by omega)
      rw [show J-1-2=4 by omega,sourceW2] at reflection
      omega
  exact ⟨parentKeep,by omega,u,v,w,R,J,b,h,canU,historyUKeep,uFar4,
    canV5,historyVKeep,widthV,nextV,oneV,mapsV,canW6,adW,roomJ8,widthW,nextW,
    oneW,mapsW,bbit,hbit,headW,lowW4,farW4,lower,upper,fifth,low5⟩

end Direct196Overflow.BSixteenEightFourZeroFifth
#print axioms Direct196Overflow.BSixteenEightFourZeroFifth.actual_sixteen_eight_four_zero_shared_fifths
#print axioms Direct196Overflow.BSixteenEightFourZeroFifth.LowBranchFifthsAt
