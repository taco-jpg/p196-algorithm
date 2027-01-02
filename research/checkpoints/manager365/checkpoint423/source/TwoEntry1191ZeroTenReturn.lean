import P196.Direct196Nongrowth.TwoEntry1191ZeroTenLate
import Actual196OuterTenReturnSecondColumnsCore

/-!
SOURCE_ONLY_UNCOMPILED.
The original083 temporal supplier will be attached to the SAME canonical
head10 row. This core proves the exact last-return restriction first.
No new return selector, first-occurrence assumption, FwdW3 lookup or
terminal7 TenEntrySecond enrichment is used.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroTenReturn

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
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

/- The following13 private physical suppliers are literal original769099
donors. They are not new scalar or actual-history results. -/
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

private theorem actual_reflected_second (t : Nat) :
    ActualHigh t=
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))/10 := by
  have admissible := actual_admissible t
  exact (folded_carry_transition (ActualColumns t) (ActualWidth t)
    1 (actual_second_room t) admissible.2.2.2.1).2

private theorem actual_growing_second (t : Nat)
    (growing : ActualGrowth t=1) (large : 10≤ActualHead t) :
    ActualColumns (t+1) 1=
      (ActualColumns t 1+1)%10+(ActualHead t+ActualHigh t)%10 := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have headBound : ActualHead t≤18 := admissible.2.2.1 0 admissible.1
  have low : carry Q 1=1 := by
    change (ActualHead t+0)/10=1
    omega
  have delayed : extended Q W (W-1)=
      (ActualHead t+ActualHigh t)%10 := by
    simpa only [Nat.zero_add,Nat.sub_zero] using
      (folded_delay_update Q W 0 admissible.1 admissible.2.2.2.1)
  change nextColumns Q W 1=_
  rw [folded_emission_overflow Q W 1 (actual_second_room t) growing,
    delayed,low]

private theorem actual_flat_second (t : Nat)
    (flat : ActualGrowth t=0) (small : ActualHead t≤9) :
    ActualColumns (t+1) 1=
      ActualColumns t 1%10+
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))%10 := by
  have admissible := actual_admissible t
  have low : carry (ActualColumns t) 1=0 := by
    change ActualHead t/10=0
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le small)
  change nextColumns (ActualColumns t) (ActualWidth t) 1=_
  simpa only [low,Nat.add_zero] using
    (folded_emission_no_overflow (ActualColumns t) (ActualWidth t)
      1 (actual_second_room t) admissible.2.2.2.1 flat)

private theorem actual_ten_time_positive (t : Nat)
    (head : ActualHead t=10) : 0<t := by
  by_cases zero : t=0
  · subst t
    change (7 : Nat)=10 at head
    omega
  · exact Nat.pos_of_ne_zero zero

private theorem actual_third_room (t : Nat) (positive : 0<t) :
    2<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_third_inner_bit (t : Nat) :
    carry (ActualColumns t) (ActualWidth t-1-2)≤1 := by
  have admissible := actual_admissible t
  exact carry_bounded (ActualColumns t) (ActualWidth t)
    admissible.2.2.1 (ActualWidth t-1-2)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

private theorem actual_reflected_third (t : Nat) (positive : 0<t) :
    carry (ActualColumns t) (ActualWidth t-1-1)=
      (ActualColumns t 2+
        carry (ActualColumns t) (ActualWidth t-1-2))/10 := by
  have admissible := actual_admissible t
  have row := (folded_carry_transition (ActualColumns t) (ActualWidth t)
    2 (actual_third_room t positive) admissible.2.2.2.1).2
  have index : ActualWidth t-2=ActualWidth t-1-1 := by omega
  simpa only [index] using row

private theorem actual_growing_third (t low : Nat)
    (positive : 0<t) (growing : ActualGrowth t=1)
    (lowValue : carry (ActualColumns t) 2=low) :
    ActualColumns (t+1) 2=
      (ActualColumns t 2+low)%10+
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))%10 := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have delayed : extended Q W (W-2)=
      (Q 1+carry Q (W-1-1))%10 :=
    folded_delay_update Q W 1 (actual_second_room t) admissible.2.2.2.1
  change nextColumns Q W 2=_
  rw [folded_emission_overflow Q W 2 (actual_third_room t positive) growing,
    delayed,lowValue]

private theorem actual_flat_third (t : Nat)
    (positive : 0<t) (flat : ActualGrowth t=0) :
    ActualColumns (t+1) 2=
      (ActualColumns t 2+carry (ActualColumns t) 2)%10+
      (ActualColumns t 2+
        carry (ActualColumns t) (ActualWidth t-1-2))%10 := by
  have admissible := actual_admissible t
  change nextColumns (ActualColumns t) (ActualWidth t) 2=_
  exact folded_emission_no_overflow (ActualColumns t) (ActualWidth t)
    2 (actual_third_room t positive) admissible.2.2.2.1 flat

private theorem actual_low_two_small_head (t : Nat)
    (small : ActualHead t≤9) :
    carry (ActualColumns t) 2=ActualColumns t 1/10 := by
  have low : carry (ActualColumns t) 1=0 := by
    change ActualHead t/10=0
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le small)
  change (ActualColumns t 1+carry (ActualColumns t) 1)/10=_
  rw [low,Nat.add_zero]

/-- The actual adjacent quotients remove the 6/10 and15/1 endpoints.
The 9/carry1 wrap is retained in the surviving6/1 case. -/
private theorem scalar_return_ten_seven
    (x y e f g h p1 p2 r1 r2 q1 q2 u1 u2 : Nat)
    (yBound : y≤18) (eBit : e≤1) (fBit : f≤1)
    (gBit : g≤1) (hBit : h≤1)
    (pOne : p1=(x+1)%10+(10+(x+(y+e)/10)/10)%10)
    (pTwo : p2=(y+(x+1)/10)%10+(x+(y+e)/10)%10)
    (rOne : r1=p1%10+(p1+(p2+f)/10)%10)
    (rTwo : r2=(p2+p1/10)%10+(p2+f)%10)
    (qOne : q1=r1%10+(r1+(r2+g)/10)%10)
    (qTwo : q2=(r2+r1/10)%10+(r2+g)%10)
    (uOne : u1=q1%10+(q1+(q2+h)/10)%10)
    (uTwo : u2=(q2+q1/10)%10+(q2+h)%10)
    (transition : TenSecondTransition x u1)
    (terminal : (u1=6 ∧ u2=1) ∨ (u1=6 ∧ u2=10) ∨
      (u1=15 ∧ u2=1)) :
    u1=6 ∧ u2=1 ∧ p1=5 ∧ r1=11 ∧ q1=3 ∧
    (p2+f)/10=1 ∧ (r2+g)/10=1 ∧ (q2+h)/10=0 ∧
    r2=9 ∧ q2=0 ∧ f=1 ∧ g=1 ∧ h=1 ∧
    (x=4 ∨ x=13) ∧
    (((y=5 ∨ y=14) ∧ p2=9) ∨
      (x=4 ∧ y=9 ∧ e=1 ∧ p2=14)) := by
  have aBit : (y+e)/10≤1 := by omega
  have rBound : r2≤18 := by omega
  have qBound : q2≤18 := by omega
  have cBit : (r2+g)/10≤1 := by omega
  have dBit : (q2+h)/10≤1 := by omega
  have endpointCases : u1=6 ∨ u1=15 := by omega
  rcases endpointCases with six | fifteen
  · have xCases : x=4 ∨ x=13 := by
      unfold TenSecondTransition at transition
      omega
    have pFirst : p1=5 := by
      rcases xCases with rfl | rfl <;> omega
    have pBound : p2≤14 := by
      rcases xCases with rfl | rfl <;> omega
    have bBit : (p2+f)/10≤1 := by omega
    have rShape : r1=10+(p2+f)/10 := by omega
    have qShape : q1=2*((p2+f)/10)+(r2+g)/10 := by omega
    have actualBits :
        (p2+f)/10=1 ∧ (r2+g)/10=1 ∧ (q2+h)/10=0 := by omega
    have rSmall : r2≤9 := by omega
    have rAlias : r2=9 ∧ g=1 := by omega
    have qZero : q2=0 := by omega
    have endpointOne : u2=1 := by omega
    have hOne : h=1 := by omega
    have fOne : f=1 := by omega
    have pCases : p2=9 ∨ p2=14 := by omega
    have sourceCases :
        (((y=5 ∨ y=14) ∧ p2=9) ∨
          (x=4 ∧ y=9 ∧ e=1 ∧ p2=14)) := by
      rcases xCases with atFour | atThirteen <;>
      rcases pCases with atNine | atFourteen <;> omega
    exact ⟨six,endpointOne,pFirst,by omega,by omega,
      actualBits.1,actualBits.2.1,actualBits.2.2,rAlias.1,qZero,
      fOne,rAlias.2,hOne,xCases,sourceCases⟩
  · have xCases : x=5 ∨ x=14 := by
      unfold TenSecondTransition at transition
      omega
    have pFirst : p1=6 := by
      rcases xCases with rfl | rfl <;> omega
    have pBound : p2≤15 := by
      rcases xCases with rfl | rfl <;> omega
    have bBit : (p2+f)/10≤1 := by omega
    have rShape : r1=12+(p2+f)/10 := by omega
    have qShape : q1=4+2*((p2+f)/10)+(r2+g)/10 := by omega
    have actualBits :
        (p2+f)/10=1 ∧ (r2+g)/10=1 ∧ (q2+h)/10=1 := by omega
    have rSmall : r2≤11 := by omega
    have qSmall : q2≤4 := by omega
    omega

/-- Exact original-row profile of a genuine last return into the
retained terminal9 corridor. Every displayed cut is an actual carry
with the width of its own row. -/
def ReturnedTenSixOneAt (s : Nat) : Prop :=
  FourStepTenReturn s ∧
  TenSecondTransition (ActualColumns s 1) (ActualColumns (s+4) 1) ∧
  ActualColumns (s+4) 1=6 ∧ ActualColumns (s+4) 2=1 ∧
  ActualColumns (s+1) 1=5 ∧ ActualColumns (s+2) 1=11 ∧
  ActualColumns (s+3) 1=3 ∧
  ActualColumns (s+2) 2=9 ∧ ActualColumns (s+3) 2=0 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=1 ∧
  carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-1)=1 ∧
  carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-1)=0 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2)=1 ∧
  carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-2)=1 ∧
  carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-2)=1 ∧
  carry (ActualColumns s) 2=(ActualColumns s 1+1)/10 ∧
  carry (ActualColumns (s+1)) 2=0 ∧
  carry (ActualColumns (s+2)) 2=1 ∧
  carry (ActualColumns (s+3)) 2=0 ∧
  carry (ActualColumns (s+1)) 3=ActualColumns (s+1) 2/10 ∧
  carry (ActualColumns (s+2)) 3=1 ∧
  carry (ActualColumns (s+3)) 3=0 ∧
  (ActualColumns s 1=4 ∨ ActualColumns s 1=13) ∧
  (((ActualColumns s 2=5 ∨ ActualColumns s 2=14) ∧
      ActualColumns (s+1) 2=9) ∨
   (ActualColumns s 1=4 ∧ ActualColumns s 2=9 ∧
      carry (ActualColumns s) (ActualWidth s-1-2)=1 ∧
      ActualColumns (s+1) 2=14))

theorem same_actual_ten_seven_return
    (s : Nat) (edge : FourStepTenReturn s)
    (terminal :
      (ActualColumns (s+4) 1=6 ∧ ActualColumns (s+4) 2=1) ∨
      (ActualColumns (s+4) 1=6 ∧ ActualColumns (s+4) 2=10) ∨
      (ActualColumns (s+4) 1=15 ∧ ActualColumns (s+4) 2=1)) :
    ReturnedTenSixOneAt s := by
  have retainedEdge := edge
  have transition := same_actual_ten_return_second_columns s edge

  rcases edge with
    ⟨sHead,pHead,rHead,qHead,_uHead,growing,pFlat,rFlat,qFlat,_width⟩
  have positive : 0<s := actual_ten_time_positive s sHead
  let x := ActualColumns s 1
  let y := ActualColumns s 2
  let e := carry (ActualColumns s) (ActualWidth s-1-2)
  let f := carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2)
  let g := carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-2)
  let h := carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-2)
  have sourceLow : carry (ActualColumns s) 2=(x+1)/10 := by
    have first : carry (ActualColumns s) 1=1 := by
      change (ActualHead s+0)/10=1
      rw [sHead]
    change (x+carry (ActualColumns s) 1)/10=_
    rw [first]
  have pOne : ActualColumns (s+1) 1=
      (x+1)%10+(10+(x+(y+e)/10)/10)%10 := by
    have row := actual_growing_second s growing (by omega)
    rw [sHead,actual_reflected_second s,actual_reflected_third s positive] at row
    exact row
  have pTwo : ActualColumns (s+1) 2=
      (y+(x+1)/10)%10+(x+(y+e)/10)%10 := by
    have row := actual_growing_third s ((x+1)/10) positive growing sourceLow
    rw [actual_reflected_third s positive] at row
    exact row
  have rOne : ActualColumns (s+2) 1=
      ActualColumns (s+1) 1%10+
      (ActualColumns (s+1) 1+(ActualColumns (s+1) 2+f)/10)%10 := by
    have row := actual_flat_second (s+1) pFlat (by omega)
    rw [actual_reflected_third (s+1) (by omega)] at row
    exact row
  have rTwo : ActualColumns (s+2) 2=
      (ActualColumns (s+1) 2+ActualColumns (s+1) 1/10)%10+
      (ActualColumns (s+1) 2+f)%10 := by
    have row := actual_flat_third (s+1) (by omega) pFlat
    rw [actual_low_two_small_head (s+1) (by omega)] at row
    exact row
  have qOne : ActualColumns (s+3) 1=
      ActualColumns (s+2) 1%10+
      (ActualColumns (s+2) 1+(ActualColumns (s+2) 2+g)/10)%10 := by
    have row := actual_flat_second (s+2) rFlat (by omega)
    rw [actual_reflected_third (s+2) (by omega)] at row
    exact row
  have qTwo : ActualColumns (s+3) 2=
      (ActualColumns (s+2) 2+ActualColumns (s+2) 1/10)%10+
      (ActualColumns (s+2) 2+g)%10 := by
    have row := actual_flat_third (s+2) (by omega) rFlat
    rw [actual_low_two_small_head (s+2) (by omega)] at row
    exact row
  have uOne : ActualColumns (s+4) 1=
      ActualColumns (s+3) 1%10+
      (ActualColumns (s+3) 1+(ActualColumns (s+3) 2+h)/10)%10 := by
    have row := actual_flat_second (s+3) qFlat (by omega)
    rw [actual_reflected_third (s+3) (by omega)] at row
    exact row
  have uTwo : ActualColumns (s+4) 2=
      (ActualColumns (s+3) 2+ActualColumns (s+3) 1/10)%10+
      (ActualColumns (s+3) 2+h)%10 := by
    have row := actual_flat_third (s+3) (by omega) qFlat
    rw [actual_low_two_small_head (s+3) (by omega)] at row
    exact row

  have yBound : y≤18 := (actual_admissible s).2.2.1 2
    (actual_third_room s positive)
  have scalar := scalar_return_ten_seven x y e f g h
    (ActualColumns (s+1) 1) (ActualColumns (s+1) 2)
    (ActualColumns (s+2) 1) (ActualColumns (s+2) 2)
    (ActualColumns (s+3) 1) (ActualColumns (s+3) 2)
    (ActualColumns (s+4) 1) (ActualColumns (s+4) 2)
    yBound (actual_third_inner_bit s)
    (actual_third_inner_bit (s+1)) (actual_third_inner_bit (s+2))
    (actual_third_inner_bit (s+3))
    pOne pTwo rOne rTwo qOne qTwo uOne uTwo transition terminal
  obtain ⟨endSix,endOne,pFirst,rFirst,qFirst,bOne,cOne,dZero,
    rNine,qZero,fOne,gOne,hOne,sourceSecond,sourceThird⟩ := scalar
  have pReflected : carry (ActualColumns (s+1))
      (ActualWidth (s+1)-1-1)=1 :=
    (actual_reflected_third (s+1) (by omega)).trans bOne
  have rReflected : carry (ActualColumns (s+2))
      (ActualWidth (s+2)-1-1)=1 :=
    (actual_reflected_third (s+2) (by omega)).trans cOne
  have qReflected : carry (ActualColumns (s+3))
      (ActualWidth (s+3)-1-1)=0 :=
    (actual_reflected_third (s+3) (by omega)).trans dZero
  have pLow : carry (ActualColumns (s+1)) 2=0 := by
    rw [actual_low_two_small_head (s+1) (by omega),pFirst]
  have rLow : carry (ActualColumns (s+2)) 2=1 := by
    rw [actual_low_two_small_head (s+2) (by omega),rFirst]
  have qLow : carry (ActualColumns (s+3)) 2=0 := by
    rw [actual_low_two_small_head (s+3) (by omega),qFirst]
  have pNext : carry (ActualColumns (s+1)) 3=
      ActualColumns (s+1) 2/10 := by
    change (ActualColumns (s+1) 2+carry (ActualColumns (s+1)) 2)/10=_
    rw [pLow,Nat.add_zero]
  have rNext : carry (ActualColumns (s+2)) 3=1 := by
    change (ActualColumns (s+2) 2+carry (ActualColumns (s+2)) 2)/10=_
    rw [rNine,rLow]
  have qNext : carry (ActualColumns (s+3)) 3=0 := by
    change (ActualColumns (s+3) 2+carry (ActualColumns (s+3)) 2)/10=_
    rw [qZero,qLow]
  exact ⟨retainedEdge,transition,endSix,endOne,pFirst,rFirst,qFirst,
    rNine,qZero,pReflected,rReflected,qReflected,fOne,gOne,hOne,
    sourceLow,pLow,rLow,qLow,pNext,rNext,qNext,sourceSecond,sourceThird⟩

/-- The complete original083 descent, with its SAME r/count and actual
history, is retained. A positive last return forces6/1. Either excluded
terminal pair instead forces this selected count0, without first-ever
minimality or deletion of an OuterTenEntry alternative. -/
def TenSevenTraceAt (t J : Nat) (p : Nat → Nat) : Prop :=
  TenSevenLatePorts (columnSum p J) J ∧
  ActualWidth (t-6)=J ∧
  (∀ j,j<J → ActualColumns (t-6) j=columnSum p J j) ∧
  (∀ u,u≤t-6 → ∃ e : Nat → Nat,
    Canonical (orbit 196 u) e (ActualWidth u) ∧
    (∀ j,j<ActualWidth u →
      columnSum e (ActualWidth u) j=ActualColumns u j)) ∧
  (∀ u,u<t-6 →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    (∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j)) ∧
  ∃ r count : Nat,
    t-6=r+4*count ∧ OuterTenEntry r ∧
    (∀ j,j≤count → ActualHead (r+4*j)=10) ∧
    (∀ j,j<count → FourStepTenReturn (r+4*j)) ∧
    J=ActualWidth r+count ∧
    ((∀ u,u<t-6 → ActualHead u≠10) → r=t-6 ∧ count=0) ∧
    (0<count →
      (r+4*(count-1))+4=t-6 ∧ ReturnedTenSixOneAt (r+4*(count-1))) ∧
    ((columnSum p J 1=15 ∨ columnSum p J 2=10) →
      count=0 ∧ r=t-6 ∧ OuterTenEntry (t-6))

theorem same_actual_ten_seven_trace
    (t J : Nat) (p : Nat → Nat)
    (canonical : Canonical (orbit 196 (t-6)) p J)
    (ports : TenSevenLatePorts (columnSum p J) J) :
    TenSevenTraceAt t J p := by
  have original := same_actual196_outer_ten_temporal_descent
    (t-6) p J canonical ports.1.2.2.1
  obtain ⟨width,columns,history,steps,r,count,time,entry,heads,edges,
    entryWidth,first⟩ := original
  have room : 4≤J := ports.1.1
  have sameOne := columns 1 (by omega)
  have sameTwo := columns 2 (by omega)
  have terminal :
      (ActualColumns (t-6) 1=6 ∧ ActualColumns (t-6) 2=1) ∨
      (ActualColumns (t-6) 1=6 ∧ ActualColumns (t-6) 2=10) ∨
      (ActualColumns (t-6) 1=15 ∧ ActualColumns (t-6) 2=1) := by
    rw [sameOne,sameTwo]
    exact ports.2.2.2
  have last (positive : 0<count) :
      (r+4*(count-1))+4=t-6 ∧ ReturnedTenSixOneAt (r+4*(count-1)) := by
    have lastIndex : count-1<count := by omega
    have lastClock : (r+4*(count-1))+4=t-6 := by omega
    refine ⟨lastClock,same_actual_ten_seven_return
      (r+4*(count-1)) (edges (count-1) lastIndex) ?_⟩
    simpa only [lastClock] using terminal
  refine ⟨ports,width,columns,history,steps,r,count,time,entry,heads,edges,
    entryWidth,first,last,?_⟩
  intro terminalMode
  by_cases zero : count=0
  · have same : r=t-6 := by omega
    exact ⟨zero,same,by simpa only [same] using entry⟩
  · have finalRow := last (by omega)
    have endSix := finalRow.2.2.2.1
    have endOne := finalRow.2.2.2.2.1
    rw [finalRow.1,sameOne] at endSix
    rw [finalRow.1,sameTwo] at endOne
    rcases terminalMode with atFifteen | atTen <;> omega


def FlatSevenReturnAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenLateAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          TenSevenTraceAt t J p ∧
          Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_flat_seven_return
    (t K : Nat) (v w g : Nat → Nat) (time : 110≤t)
    (held : FlatSevenLateAt t K v w g) :
    FlatSevenReturnAt t K v w g := by
  clear time
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,pPorts,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    have restricted := same_actual_ten_seven_trace t J p pCanonical pPorts
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,restricted,entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

def ActualEarlierFlatSevenReturnAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatSevenLateAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenReturnAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_seven_return
    (t W : Nat) (w g : Nat → Nat) (time : 110≤t)
    (held : ActualEarlierFlatSevenLateAt t W w g) :
    ActualEarlierFlatSevenReturnAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,same_flat_seven_return t K v w g time previous⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_ten_return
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
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late⟩ :=
    same_supplied_k2_1191_zero_ten_late
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,?_⟩
  intro atZero
  exact same_supplied_flat_seven_return t W w g time (late atZero)

#print axioms same_actual_ten_seven_return
#print axioms same_actual_ten_seven_trace
#print axioms same_flat_seven_return
#print axioms same_supplied_flat_seven_return
#print axioms same_supplied_k2_1191_zero_ten_return

end Direct196Nongrowth.TwoEntry1191ZeroTenReturn
