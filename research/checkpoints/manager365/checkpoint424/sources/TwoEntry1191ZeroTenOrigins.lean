import P196.Direct196Nongrowth.TwoEntry1191ZeroTenFourth
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
The original nine/fourteen/eleven origin disjunction is inspected on the
SAME terminal ten row. The existing public eleven endpoint is reused.
The nine/fourteen calculations use their genuine growing/flat cells;
the incompatible TenEntrySecond interface is never supplied or assumed.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroTenOrigins

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven

open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/- Eight literal original actual-row/width suppliers. -/
private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_second_room (t : Nat) : 1<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_third_room (t : Nat) (positive : 0<t) :
    2<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_reflected_second (t : Nat) :
    ActualHigh t=
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))/10 := by
  have admissible := actual_admissible t
  exact (folded_carry_transition (ActualColumns t) (ActualWidth t)
    1 (actual_second_room t) admissible.2.2.2.1).2

private theorem width_growing (t : Nat) (hg : ActualGrowth t = 1) :
    ActualWidth (t+1) = ActualWidth t + 1 := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t + 1
  change carry (ActualColumns t) (ActualWidth t) = 1 at hg
  simp only [nextWidth, hg, Nat.one_ne_zero, if_false]

private theorem width_nongrowing (t : Nat) (hg : ActualGrowth t = 0) :
    ActualWidth (t+1) = ActualWidth t := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t
  change carry (ActualColumns t) (ActualWidth t) = 0 at hg
  simp only [nextWidth, hg, if_true]

private theorem actual_flat_head (t : Nat)
    (flat : ActualGrowth t=0) (small : ActualHead t≤9) :
    ActualHead (t+1)=2*ActualHead t+ActualHigh t := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have low : carry Q 1=0 := by
    change (ActualHead t+0)/10=0
    omega
  have final : carry Q W=0 := flat
  have initial : carry Q 0=0 := rfl
  have raw := next_column_no_overflow Q W 0 admissible.1
    admissible.2.2.2.1 flat
  have equation : ActualHead (t+1)+10*carry Q 1=
      2*ActualHead t+ActualHigh t := by
    simpa only [Nat.zero_add,Nat.sub_zero,initial,final,Nat.add_zero] using raw
  simpa only [low,Nat.mul_zero,Nat.add_zero] using equation

private theorem actual_growing_cell (s i : Nat)
    (positive : 0<i) (room : i<ActualWidth s)
    (growing : ActualGrowth s=1) :
    ActualColumns (s+1) i=
      (ActualColumns s i+carry (ActualColumns s) i)%10+
      (ActualColumns s (i-1)+
        carry (ActualColumns s) (ActualWidth s-i))%10 := by
  have ad := actual_admissible s
  have previous : i-1<ActualWidth s := by omega
  have index : i-1+1=i := by omega
  have reflected : ActualWidth s-1-(i-1)=ActualWidth s-i := by omega
  have delayed := folded_delay_update (ActualColumns s) (ActualWidth s)
    (i-1) previous ad.2.2.2.1
  rw [index,reflected] at delayed
  change nextColumns (ActualColumns s) (ActualWidth s) i=_
  rw [folded_emission_overflow (ActualColumns s) (ActualWidth s)
    i room growing,delayed]

private theorem actual_flat_cell (s i : Nat)
    (room : i<ActualWidth s) (flat : ActualGrowth s=0) :
    ActualColumns (s+1) i=
      (ActualColumns s i+carry (ActualColumns s) i)%10+
      (ActualColumns s i+
        carry (ActualColumns s) (ActualWidth s-1-i))%10 := by
  have ad := actual_admissible s
  exact folded_emission_no_overflow (ActualColumns s) (ActualWidth s)
    i room ad.2.2.2.1 flat

private theorem scalar_nine_endpoint
    (x y a b u v : Nat)
    (xBound : x≤18) (yBound : y≤18)
    (aBit : a≤1) (bBit : b≤1)
    (high : (x+a)/10=1) (adjacent : a=(y+b)/10)
    (second : u=x%10)
    (third : v=(y+x/10)%10+(x+a)%10)
    (terminal : (u=6 ∧ v=1) ∨ (u=6 ∧ v=10) ∨ (u=15 ∧ v=1)) :
    x=16 ∧ u=6 ∧ v=10 ∧
    ((y=3 ∧ a=0) ∨ (y=12 ∧ a=1)) := by
  have sourceSecond : x=16 := by omega
  have endSecond : u=6 := by omega
  have endThird : v=10 := by omega
  have modes : (y=3 ∧ a=0) ∨ (y=12 ∧ a=1) := by omega
  exact ⟨sourceSecond,endSecond,endThird,modes⟩

def NineTenSevenOriginAt (s : Nat) : Prop :=
  ActualHead s=9 ∧ ActualGrowth s=1 ∧
  ActualWidth (s+1)=ActualWidth s+1 ∧ 5≤ActualWidth s ∧
  Admissible (ActualWidth s) (ActualColumns s) ∧
  Admissible (ActualWidth (s+1)) (ActualColumns (s+1)) ∧
  ActualColumns (s+1) 1=6 ∧ ActualColumns (s+1) 2=10 ∧
  ActualColumns (s+1) 3=6 ∧ ActualColumns s 1=16 ∧
  carry (ActualColumns s) 1=0 ∧ carry (ActualColumns s) 2=1 ∧
  ActualHigh s=1 ∧
  carry (ActualColumns s) 3=
    carry (ActualColumns s) (ActualWidth s-1-1) ∧
  carry (ActualColumns s) 4=
    carry (ActualColumns s) (ActualWidth s-1-2) ∧
  ((ActualColumns s 2=3 ∧
      carry (ActualColumns s) (ActualWidth s-1-1)=0) ∨
   (ActualColumns s 2=12 ∧
      carry (ActualColumns s) (ActualWidth s-1-1)=1)) ∧
  ((ActualColumns s 3=3 ∧
      carry (ActualColumns s) (ActualWidth s-1-2)=0) ∨
   (ActualColumns s 3=12 ∧
      carry (ActualColumns s) (ActualWidth s-1-2)=1)) ∧
  carry (ActualColumns s) (ActualWidth s-1-3)≤1

theorem same_nine_ten_seven_origin
    (s : Nat) (head : ActualHead s=9) (growing : ActualGrowth s=1)
    (terminal :
      (ActualColumns (s+1) 1=6 ∧ ActualColumns (s+1) 2=1) ∨
      (ActualColumns (s+1) 1=6 ∧ ActualColumns (s+1) 2=10) ∨
      (ActualColumns (s+1) 1=15 ∧ ActualColumns (s+1) 2=1))
    (fourth : ActualColumns (s+1) 3=6 ∨ ActualColumns (s+1) 3=15) :
    NineTenSevenOriginAt s := by
  let U := ActualColumns s
  let F := ActualColumns (s+1)
  let K := ActualWidth s
  let N := ActualWidth (s+1)
  have uAd : Admissible K U := actual_admissible s
  have fAd : Admissible N F := actual_admissible (s+1)
  have headU : U 0=9 := head
  have width : N=K+1 := width_growing s growing
  have positive : 0<s := by
    by_cases zero : s=0
    · subst s
      change (7 : Nat)=9 at head
      omega
    · omega
  have thirdRoom : 2<K := actual_third_room s positive
  have secondRoom : 1<K := by omega
  have lowOne : carry U 1=0 := by
    change (ActualHead s+0)/10=0
    rw [head]
  have highBit : ActualHigh s≤1 :=
    carry_bounded U K uAd.2.2.1 (K-1) (by omega)
  have headReflected := (folded_carry_transition U K 0 uAd.1
    uAd.2.2.2.1).2
  have high : ActualHigh s=1 := by
    change carry U K=(U 0+carry U (K-1))/10 at headReflected
    change carry U K=1 at growing
    change carry U (K-1)≤1 at highBit
    change carry U (K-1)=1
    omega
  let a := carry U (K-1-1)
  let b := carry U (K-1-2)
  have aBit : a≤1 := carry_bounded U K uAd.2.2.1 (K-1-1) (by omega)
  have bBit : b≤1 := carry_bounded U K uAd.2.2.1 (K-1-2) (by omega)
  have highJoin : (U 1+a)/10=1 := by
    have row := actual_reflected_second s
    rw [high] at row
    exact row.symm
  have adjacent : a=(U 2+b)/10 := by
    have row := (folded_carry_transition U K 2 thirdRoom uAd.2.2.2.1).2
    have index : K-2=K-1-1 := by omega
    rw [index] at row
    exact row
  have lowTwo : carry U 2=U 1/10 := by
    change (U 1+carry U 1)/10=_
    rw [lowOne,Nat.add_zero]
  have second : F 1=U 1%10 := by
    have row := actual_growing_cell s 1 (by decide) secondRoom growing
    change F 1=(U 1+carry U 1)%10+(U 0+ActualHigh s)%10 at row
    rw [lowOne,Nat.add_zero,headU,high] at row
    omega
  have third : F 2=(U 2+U 1/10)%10+(U 1+a)%10 := by
    have row := actual_growing_cell s 2 (by decide) thirdRoom growing
    have index : K-2=K-1-1 := by omega
    change F 2=(U 2+carry U 2)%10+(U 1+carry U (K-2))%10 at row
    rw [lowTwo,index] at row
    exact row
  obtain ⟨sourceSecond,endSecond,endThird,thirdModes⟩ :=
    scalar_nine_endpoint (U 1) (U 2) a b (F 1) (F 2)
      (uAd.2.2.1 1 secondRoom) (uAd.2.2.1 2 thirdRoom)
      aBit bBit highJoin adjacent second third terminal
  have sourceRoom : 5≤K := by
    have mirror := uAd.2.2.2.1 2 thirdRoom
    by_cases three : K=3
    · rw [show K-1-2=0 by omega,headU] at mirror
      omega
    · by_cases four : K=4
      · rw [show K-1-2=1 by omega,sourceSecond] at mirror
        omega
      · omega
  have fourthRoom : 3<K := by omega
  let c := carry U (K-1-3)
  have cBit : c≤1 := carry_bounded U K uAd.2.2.1 (K-1-3) (by omega)
  have fourthJoin : b=(U 3+c)/10 := by
    have row := (folded_carry_transition U K 3 fourthRoom uAd.2.2.2.1).2
    rw [show K-3=K-1-2 by omega] at row
    exact row
  have lowTwoOne : carry U 2=1 := by omega
  have lowThree : carry U 3=a := by
    change (U 2+carry U 2)/10=_
    rw [lowTwoOne]
    omega
  have fourthRow : F 3=(U 3+a)%10+(U 2+b)%10 := by
    have row := actual_growing_cell s 3 (by decide) fourthRoom growing
    change F 3=(U 3+carry U 3)%10+(U 2+carry U (K-3))%10 at row
    rw [lowThree,show K-3=K-1-2 by omega] at row
    exact row
  have sourceFourthBound := uAd.2.2.1 3 fourthRoom
  have endFourth : F 3=6 := by
    rcases thirdModes with first | second <;> omega
  have fourthModes : (U 3=3 ∧ b=0) ∨ (U 3=12 ∧ b=1) := by
    rcases thirdModes with first | second <;> omega
  have lowFour : carry U 4=b := by
    change (U 3+carry U 3)/10=_
    rw [lowThree]
    omega
  exact ⟨head,growing,width,sourceRoom,uAd,fAd,endSecond,endThird,endFourth,
    sourceSecond,lowOne,lowTwoOne,high,lowThree,lowFour,thirdModes,
    fourthModes,cBit⟩


private theorem scalar_fourteen_endpoint
    (x y h a b m n d e u v : Nat)
    (xBound : x≤18) (yBound : y≤18)
    (mBound : m≤18) (nBound : n≤18)
    (hBit : h≤1) (aBit : a≤1) (bBit : b≤1)
    (dBit : d≤1) (eBit : e≤1)
    (high : h=(x+a)/10) (sourceJoin : a=(y+b)/10)
    (middleJoin : d=(n+e)/10) (middleHigh : (m+d)/10=0)
    (first : m=(x+1)%10+4+h)
    (second : n=(y+(x+1)/10)%10+(x+a)%10)
    (third : u=m%10+(m+d)%10)
    (fourth : v=(n+m/10)%10+(n+e)%10)
    (terminal : (u=6 ∧ v=1) ∨ (u=6 ∧ v=10) ∨ (u=15 ∧ v=1)) :
    u=15 ∧ v=1 ∧ m=7 ∧ n=10 ∧ d=1 ∧ e=1 ∧
    ((x=2 ∧ h=0) ∨ (x=11 ∧ h=1)) ∧
    ((y=8 ∧ a=0) ∨ (y=17 ∧ a=1)) := by
  have endSecond : u=15 := by omega
  have endThird : v=1 := by omega
  have middleSecond : m=7 := by omega
  have middleReflected : d=1 := by omega
  have middleThird : n=10 := by omega
  have middleNext : e=1 := by omega
  have sourceSecond : (x=2 ∧ h=0) ∨ (x=11 ∧ h=1) := by omega
  have sourceThird : (y=8 ∧ a=0) ∨ (y=17 ∧ a=1) := by
    rcases sourceSecond with low | high <;> omega
  exact ⟨endSecond,endThird,middleSecond,middleThird,middleReflected,
    middleNext,sourceSecond,sourceThird⟩

def FourteenTenSevenOriginAt (s : Nat) : Prop :=
  ActualHead s=14 ∧ ActualHead (s+1)=5 ∧ ActualHead (s+2)=10 ∧
  ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
  ActualWidth (s+1)=ActualWidth s+1 ∧
  ActualWidth (s+2)=ActualWidth (s+1) ∧ 5≤ActualWidth s ∧
  Admissible (ActualWidth s) (ActualColumns s) ∧
  Admissible (ActualWidth (s+1)) (ActualColumns (s+1)) ∧
  Admissible (ActualWidth (s+2)) (ActualColumns (s+2)) ∧
  ActualColumns (s+2) 1=15 ∧ ActualColumns (s+2) 2=1 ∧
  ActualColumns (s+1) 1=7 ∧ ActualColumns (s+1) 2=10 ∧
  ActualHigh (s+1)=0 ∧
  carry (ActualColumns (s+1)) 2=0 ∧
  carry (ActualColumns (s+1)) 3=1 ∧
  carry (ActualColumns (s+1)) 4=1 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=1 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2)=1 ∧
  carry (ActualColumns s) 1=1 ∧
  carry (ActualColumns s) 2=ActualHigh s ∧
  carry (ActualColumns s) 3=
    carry (ActualColumns s) (ActualWidth s-1-1) ∧
  carry (ActualColumns s) 4=
    carry (ActualColumns s) (ActualWidth s-1-2) ∧
  ((ActualColumns s 1=2 ∧ ActualHigh s=0) ∨
   (ActualColumns s 1=11 ∧ ActualHigh s=1)) ∧
  ((ActualColumns s 2=8 ∧
      carry (ActualColumns s) (ActualWidth s-1-1)=0) ∨
   (ActualColumns s 2=17 ∧
      carry (ActualColumns s) (ActualWidth s-1-1)=1)) ∧
  ActualColumns (s+1) 3=
    (ActualColumns s 3+carry (ActualColumns s) 3)%10+
    (ActualColumns s 2+
      carry (ActualColumns s) (ActualWidth s-1-2))%10 ∧
  ((ActualColumns (s+2) 3=6 ∧ ActualColumns (s+1) 3=12 ∧
      carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-3)=1 ∧
      ActualColumns s 3=4+9*carry (ActualColumns s) (ActualWidth s-1-2)) ∨
   (ActualColumns (s+2) 3=15 ∧ ActualColumns (s+1) 3=17 ∧
      carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-3)=0 ∧
      ((ActualColumns s 2=8 ∧ ActualColumns s 3=9 ∧
          carry (ActualColumns s) (ActualWidth s-1-2)=0 ∧
          carry (ActualColumns s) (ActualWidth s-1-3)=0) ∨
       (ActualColumns s 3=18 ∧
          carry (ActualColumns s) (ActualWidth s-1-2)=1))))

theorem same_fourteen_ten_seven_origin
    (s : Nat) (head : ActualHead s=14)
    (middleHead : ActualHead (s+1)=5) (endHead : ActualHead (s+2)=10)
    (growing : ActualGrowth s=1) (flat : ActualGrowth (s+1)=0)
    (terminal :
      (ActualColumns (s+2) 1=6 ∧ ActualColumns (s+2) 2=1) ∨
      (ActualColumns (s+2) 1=6 ∧ ActualColumns (s+2) 2=10) ∨
      (ActualColumns (s+2) 1=15 ∧ ActualColumns (s+2) 2=1))
    (fourth : ActualColumns (s+2) 3=6 ∨ ActualColumns (s+2) 3=15) :
    FourteenTenSevenOriginAt s := by
  let U := ActualColumns s
  let M := ActualColumns (s+1)
  let F := ActualColumns (s+2)
  let K := ActualWidth s
  let N := ActualWidth (s+1)
  let J := ActualWidth (s+2)
  have uAd : Admissible K U := actual_admissible s
  have mAd : Admissible N M := actual_admissible (s+1)
  have fAd : Admissible J F := actual_admissible (s+2)
  have firstWidth : N=K+1 := width_growing s growing
  have secondWidth : J=N := width_nongrowing (s+1) flat
  have positive : 0<s := by
    by_cases zero : s=0
    · subst s
      change (7 : Nat)=14 at head
      omega
    · omega
  have uThirdRoom : 2<K := actual_third_room s positive
  have mThirdRoom : 2<N := by omega
  have uSecondRoom : 1<K := by omega
  have mSecondRoom : 1<N := by omega
  have headU : U 0=14 := head
  have lowOne : carry U 1=1 := by
    change (ActualHead s+0)/10=1
    rw [head]
  have middleLowOne : carry M 1=0 := by
    change (ActualHead (s+1)+0)/10=0
    rw [middleHead]
  have middleHigh : ActualHigh (s+1)=0 := by
    have equation := actual_flat_head (s+1) flat (by omega)
    change ActualHead (s+2)=2*ActualHead (s+1)+ActualHigh (s+1) at equation
    rw [endHead,middleHead] at equation
    omega
  let a := carry U (K-1-1)
  let b := carry U (K-1-2)
  let d := carry M (N-1-1)
  let e := carry M (N-1-2)
  have highBit : ActualHigh s≤1 :=
    carry_bounded U K uAd.2.2.1 (K-1) (by omega)
  have aBit : a≤1 := carry_bounded U K uAd.2.2.1 (K-1-1) (by omega)
  have bBit : b≤1 := carry_bounded U K uAd.2.2.1 (K-1-2) (by omega)
  have dBit : d≤1 := carry_bounded M N mAd.2.2.1 (N-1-1) (by omega)
  have eBit : e≤1 := carry_bounded M N mAd.2.2.1 (N-1-2) (by omega)
  have sourceHigh : ActualHigh s=(U 1+a)/10 := actual_reflected_second s
  have sourceJoin : a=(U 2+b)/10 := by
    have row := (folded_carry_transition U K 2 uThirdRoom uAd.2.2.2.1).2
    rw [show K-2=K-1-1 by omega] at row
    exact row
  have middleJoin : d=(M 2+e)/10 := by
    have row := (folded_carry_transition M N 2 mThirdRoom mAd.2.2.2.1).2
    rw [show N-2=N-1-1 by omega] at row
    exact row
  have middleTop : (M 1+d)/10=0 := by
    have row := actual_reflected_second (s+1)
    rw [middleHigh] at row
    exact row.symm
  have lowTwo : carry U 2=(U 1+1)/10 := by
    change (U 1+carry U 1)/10=_
    rw [lowOne]
  have middleLowTwo : carry M 2=M 1/10 := by
    change (M 1+carry M 1)/10=_
    rw [middleLowOne,Nat.add_zero]
  have first : M 1=(U 1+1)%10+4+ActualHigh s := by
    have row := actual_growing_cell s 1 (by decide) uSecondRoom growing
    change M 1=(U 1+carry U 1)%10+(U 0+ActualHigh s)%10 at row
    rw [lowOne,headU] at row
    omega
  have second : M 2=(U 2+(U 1+1)/10)%10+(U 1+a)%10 := by
    have row := actual_growing_cell s 2 (by decide) uThirdRoom growing
    change M 2=(U 2+carry U 2)%10+(U 1+carry U (K-2))%10 at row
    rw [lowTwo,show K-2=K-1-1 by omega] at row
    exact row
  have third : F 1=M 1%10+(M 1+d)%10 := by
    have row := actual_flat_cell (s+1) 1 mSecondRoom flat
    change F 1=(M 1+carry M 1)%10+(M 1+d)%10 at row
    rw [middleLowOne,Nat.add_zero] at row
    exact row
  have fourthCell : F 2=(M 2+M 1/10)%10+(M 2+e)%10 := by
    have row := actual_flat_cell (s+1) 2 mThirdRoom flat
    change F 2=(M 2+carry M 2)%10+(M 2+e)%10 at row
    rw [middleLowTwo] at row
    exact row
  obtain ⟨endSecond,endThird,middleSecond,middleThird,dOne,eOne,
    secondModes,thirdModes⟩ :=
    scalar_fourteen_endpoint (U 1) (U 2) (ActualHigh s) a b
      (M 1) (M 2) d e (F 1) (F 2)
      (uAd.2.2.1 1 uSecondRoom) (uAd.2.2.1 2 uThirdRoom)
      (mAd.2.2.1 1 mSecondRoom) (mAd.2.2.1 2 mThirdRoom)
      highBit aBit bBit dBit eBit sourceHigh sourceJoin middleJoin
      middleTop first second third fourthCell terminal
  have sourceRoom : 5≤K := by
    have mirror := uAd.2.2.2.1 2 uThirdRoom
    by_cases three : K=3
    · rw [show K-1-2=0 by omega,headU] at mirror
      omega
    · by_cases four : K=4
      · rw [show K-1-2=1 by omega] at mirror
        omega
      · omega
  have uFourthRoom : 3<K := by omega
  have mFourthRoom : 3<N := by omega
  have sourceLowTwo : carry U 2=ActualHigh s := by omega
  have sourceLowThree : carry U 3=a := by
    change (U 2+carry U 2)/10=_
    rw [sourceLowTwo]
    omega
  have mLowTwo : carry M 2=0 := by omega
  have mLowThree : carry M 3=1 := by
    change (M 2+carry M 2)/10=_
    rw [middleThird,mLowTwo]
  let c := carry U (K-1-3)
  let f := carry M (N-1-3)
  have cBit : c≤1 := carry_bounded U K uAd.2.2.1 (K-1-3) (by omega)
  have fBit : f≤1 := carry_bounded M N mAd.2.2.1 (N-1-3) (by omega)
  have sourceFourthJoin : b=(U 3+c)/10 := by
    have row := (folded_carry_transition U K 3 uFourthRoom uAd.2.2.2.1).2
    rw [show K-3=K-1-2 by omega] at row
    exact row
  have middleFourthJoin : (M 3+f)/10=1 := by
    have row := (folded_carry_transition M N 3 mFourthRoom mAd.2.2.2.1).2
    rw [show N-3=N-1-2 by omega] at row
    change e=(M 3+f)/10 at row
    rw [eOne] at row
    exact row.symm
  have growingFourth : M 3=(U 3+carry U 3)%10+(U 2+b)%10 := by
    have row := actual_growing_cell s 3 (by decide) uFourthRoom growing
    change M 3=(U 3+carry U 3)%10+(U 2+carry U (K-3))%10 at row
    rw [show K-3=K-1-2 by omega] at row
    exact row
  have flatFourth : F 3=(M 3+1)%10+(M 3+f)%10 := by
    have row := actual_flat_cell (s+1) 3 mFourthRoom flat
    change F 3=(M 3+carry M 3)%10+(M 3+f)%10 at row
    rw [mLowThree] at row
    exact row
  have middleFourthBound := mAd.2.2.1 3 mFourthRoom
  have sourceFourthBound := uAd.2.2.1 3 uFourthRoom
  have fourthModes :
      (F 3=6 ∧ M 3=12 ∧ f=1) ∨
      (F 3=15 ∧ M 3=17 ∧ f=0) := by omega
  have completeFourth :
      (F 3=6 ∧ M 3=12 ∧ f=1 ∧ U 3=4+9*b) ∨
      (F 3=15 ∧ M 3=17 ∧ f=0 ∧
        ((U 2=8 ∧ U 3=9 ∧ b=0 ∧ c=0) ∨
         (U 3=18 ∧ b=1))) := by
    rw [sourceLowThree] at growingFourth
    rcases thirdModes with low | high <;>
    rcases fourthModes with atSix | atFifteen <;> omega
  have sourceLowFour : carry U 4=b := by
    change (U 3+carry U 3)/10=_
    rw [sourceLowThree]
    omega
  have mLowFour : carry M 4=1 := by
    change (M 3+carry M 3)/10=_
    rw [mLowThree]
    omega
  exact ⟨head,middleHead,endHead,growing,flat,firstWidth,secondWidth,sourceRoom,
    uAd,mAd,fAd,endSecond,endThird,middleSecond,middleThird,middleHigh,
    mLowTwo,mLowThree,mLowFour,dOne,eOne,lowOne,sourceLowTwo,
    sourceLowThree,sourceLowFour,secondModes,thirdModes,growingFourth,completeFourth⟩

/-- The full generic db14 origin is exactly the original083 eleven arm.
Its public conclusion is reused without any CountOne or TenEntrySecond input. -/
theorem same_eleven_ten_seven_origin_impossible
    (b r : Nat)
    (origin :
      Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded.TenFreshElevenOrigin b r)
    (terminal : ActualColumns r 1=6 ∨ ActualColumns r 1=15) : False := by
  have full :=
    Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded.same_ten_fresh_eleven_second
      b r origin
  obtain ⟨_origin,_admissible,_maps,_sourceRoom,_firstRoom,_secondRoom,
    _sourceUpper,_sourceHigh,_sourceInner,_sourceReflected,_firstCell,_firstUpper,
    _firstHigh,_firstInner,_firstReflected,_firstModes,_secondCell,_secondModes,
    _secondInner,_terminalCell,terminalModes⟩ := full
  omega

def TenSevenFreshOriginsAt (r : Nat) : Prop :=
  OuterTenEntry r ∧
  ((∃ s : Nat,
      r=s+1 ∧ ActualHead s=9 ∧ ActualGrowth s=1 ∧
      ActualWidth r=ActualWidth s+1 ∧ NineTenSevenOriginAt s) ∨
   (∃ s : Nat,
      r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧
      ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
      ActualWidth r=ActualWidth s+1 ∧ FourteenTenSevenOriginAt s))

theorem same_ten_seven_fresh_origins
    (r : Nat) (origin : OuterTenEntry r) (head : ActualHead r=10)
    (terminal :
      (ActualColumns r 1=6 ∧ ActualColumns r 2=1) ∨
      (ActualColumns r 1=6 ∧ ActualColumns r 2=10) ∨
      (ActualColumns r 1=15 ∧ ActualColumns r 2=1))
    (fourth : ActualColumns r 3=6 ∨ ActualColumns r 3=15) :
    TenSevenFreshOriginsAt r := by
  refine ⟨origin,?_⟩
  rcases origin with nine | fourteen | eleven
  · obtain ⟨s,time,sourceHead,growing,width⟩ := nine
    have result := same_nine_ten_seven_origin s sourceHead growing
      (by simpa only [time] using terminal)
      (by simpa only [time] using fourth)
    exact Or.inl ⟨s,time,sourceHead,growing,width,result⟩
  · obtain ⟨s,time,sourceHead,middleHead,growing,flat,width⟩ := fourteen
    have endHead : ActualHead (s+2)=10 := by simpa only [time] using head
    have result := same_fourteen_ten_seven_origin s sourceHead middleHead endHead
      growing flat (by simpa only [time] using terminal)
      (by simpa only [time] using fourth)
    exact Or.inr ⟨s,time,sourceHead,middleHead,growing,flat,width,result⟩
  · obtain ⟨s,time,sourceHead,firstHead,secondHead,growing,firstFlat,secondFlat,width⟩ := eleven
    exact (same_eleven_ten_seven_origin_impossible s r
      ⟨time,sourceHead,firstHead,secondHead,growing,firstFlat,secondFlat,width⟩
      (by omega)).elim


/-- Retain the supplied trace and refine its existing r/count once. -/
def TenSevenOriginsTraceAt (t J : Nat) (p : Nat → Nat) : Prop :=
  TenSevenNoPositiveTraceAt t J p ∧
  ((columnSum p J 1=6 ∧ columnSum p J 2=10 ∧ columnSum p J 3=6) ∨
   (columnSum p J 1=15 ∧ columnSum p J 2=1)) ∧
  ∃ r count : Nat,
    t-6=r+4*count ∧ OuterTenEntry r ∧
    (∀ j,j≤count → ActualHead (r+4*j)=10) ∧
    (∀ j,j<count → FourStepTenReturn (r+4*j)) ∧
    J=ActualWidth r+count ∧
    ((∀ u,u<t-6 → ActualHead u≠10) → r=t-6 ∧ count=0) ∧
    (0<count →
      (r+4*(count-1))+4=t-6 ∧ ReturnedTenSixOneAt (r+4*(count-1))) ∧
    ((columnSum p J 1=15 ∨ columnSum p J 2=10) →
      count=0 ∧ r=t-6 ∧ OuterTenEntry (t-6)) ∧
    count=0 ∧ r=t-6 ∧ TenSevenFreshOriginsAt r

theorem same_ten_seven_origins_trace
    (t J : Nat) (p : Nat → Nat) (held : TenSevenNoPositiveTraceAt t J p) :
    TenSevenOriginsTraceAt t J p := by
  obtain ⟨ports,_width,columns,_history,_steps,r,count,clock,entry,heads,edges,
    entryWidth,first,last,oldZero⟩ := held.1
  have notPositive := held.2 r count clock edges
  have countZero : count=0 := by omega
  have same : r=t-6 := by omega
  have room : 4≤J := ports.1.1
  have colOne : ActualColumns r 1=columnSum p J 1 := by
    rw [same]
    exact columns 1 (by omega)
  have colTwo : ActualColumns r 2=columnSum p J 2 := by
    rw [same]
    exact columns 2 (by omega)
  have colThree : ActualColumns r 3=columnSum p J 3 := by
    rw [same]
    exact columns 3 (by omega)
  have head : ActualHead r=10 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using heads 0 (by omega)
  have terminal :
      (ActualColumns r 1=6 ∧ ActualColumns r 2=1) ∨
      (ActualColumns r 1=6 ∧ ActualColumns r 2=10) ∨
      (ActualColumns r 1=15 ∧ ActualColumns r 2=1) := by
    rw [colOne,colTwo]
    exact ports.2.2.2
  have fourth : ActualColumns r 3=6 ∨ ActualColumns r 3=15 := by
    obtain ⟨_sourceRoom,_endCarry,_head,_firstCarry,_second,_secondCarry,
      _third,_thirdCarry,value,_fourthCarry,_firstBit,_secondBit,bit⟩ := ports.1
    rw [colThree]
    omega
  have fresh := same_ten_seven_fresh_origins r entry head terminal fourth
  have endpoint :
      (columnSum p J 1=6 ∧ columnSum p J 2=10 ∧ columnSum p J 3=6) ∨
      (columnSum p J 1=15 ∧ columnSum p J 2=1) := by
    rcases fresh.2 with nine | fourteen
    · obtain ⟨s,time,_head,_growing,_width,result⟩ := nine
      obtain ⟨_head,_growing,_width,_room,_sourceAd,_targetAd,
        second,third,fourth,_rest⟩ := result
      rw [← time,colOne] at second
      rw [← time,colTwo] at third
      rw [← time,colThree] at fourth
      exact Or.inl ⟨second,third,fourth⟩
    · obtain ⟨s,time,_head,_middleHead,_growing,_flat,_width,result⟩ := fourteen
      obtain ⟨_head,_middleHead,_endHead,_growing,_flat,_firstWidth,_secondWidth,
        _room,_sourceAd,_middleAd,_targetAd,second,third,_rest⟩ := result
      rw [← time,colOne] at second
      rw [← time,colTwo] at third
      exact Or.inr ⟨second,third⟩
  exact ⟨held,endpoint,r,count,clock,entry,heads,edges,entryWidth,first,last,
    oldZero,countZero,same,fresh⟩

def FlatSevenOriginsAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenNoPositiveAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          TenSevenOriginsTraceAt t J p ∧
          Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_flat_seven_origins
    (t K : Nat) (v w g : Nat → Nat)
    (held : FlatSevenNoPositiveAt t K v w g) :
    FlatSevenOriginsAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,trace,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,same_ten_seven_origins_trace t J p trace,
      entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

def ActualEarlierFlatSevenOriginsAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatSevenNoPositiveAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenOriginsAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_seven_origins
    (t W : Nat) (w g : Nat → Nat)
    (held : ActualEarlierFlatSevenNoPositiveAt t W w g) :
    ActualEarlierFlatSevenOriginsAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,
      same_flat_seven_origins t K v w g previous⟩
  · exact Or.inr growing


theorem same_supplied_k2_1191_zero_ten_origins
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive⟩ :=
    same_supplied_k2_1191_zero_ten_fourth
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,
    noPositive,?_⟩
  intro atZero
  exact same_supplied_flat_seven_origins t W w g (noPositive atZero)


#print axioms same_nine_ten_seven_origin
#print axioms same_fourteen_ten_seven_origin
#print axioms same_eleven_ten_seven_origin_impossible
#print axioms same_ten_seven_fresh_origins
#print axioms same_ten_seven_origins_trace
#print axioms same_supplied_k2_1191_zero_ten_origins

end Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
