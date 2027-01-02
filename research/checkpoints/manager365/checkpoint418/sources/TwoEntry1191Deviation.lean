import P196.Direct196Nongrowth.TwoEntryActualPrefixBoundary
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
SOURCE_ONLY_UNCOMPILED.
Necessary SAME-row alternatives at a first departure from the1191 alternating
half. No alternating prefix is assumed by the original raw caller: every use
below is conditional on that prefix at the supplied physical index.
The predecessor is the actual previous numeric row, never a replacement word.
F53's whole-family backward induction is not repeated or generalized here.
-/
namespace Direct196Nongrowth.TwoEntry1191Deviation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixBoundary
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def AlternatingBefore (q : Nat → Nat) (i : Nat) : Prop :=
  ∀ j, 2≤j → j<i → q j=(if j%2=0 then 1 else 8)

def DeviationPorts (p q : Nat → Nat) (W i : Nat) : Prop :=
  let b := nextColumns q W
  carry q i=0 ∧ carry b i=1 ∧
  carry q (i+1)=q i/10 ∧
  carry q (W-i)=(q i+carry q (W-1-i))/10 ∧
  b i=q i%10+(if i%2=0 then 8 else 1)+
    (q i+carry q (W-1-i))/10 ∧
  carry b (i+1)=(b i+1)/10 ∧
  carry b (W+1-i)=(b i+carry b (W-i))/10 ∧
  (b i+1)%10+(b i+carry b (W-i))%10≤9 ∧
  q i=(p i+carry p i)%10+(p i+carry p (W-1-i))%10 ∧
  carry p (i+1)=(p i+carry p i)/10 ∧
  carry p (W-i)=(p i+carry p (W-1-i))/10 ∧
  (i%2=1 →
    (q i≤3 ∨ q i=9 ∨ (10≤q i ∧ q i≤12) ∨ 17≤q i)) ∧
  (i%2=0 →
    ((2≤q i ∧ q i≤6) ∨ (10≤q i ∧ q i≤15))) ∧
  ((b i=4 ∨ b i=14) → carry b (W-i)=0) ∧
  (b i=9 → carry b (i+1)=1 ∧
    carry b (W+1-i)=carry b (W-i)) ∧
  (q i=0 → carry p i=1 →
    p i=9 ∧ carry p (W-1-i)=1 ∧
    carry p (i+1)=1 ∧ carry p (W-i)=1)

def EvenCenterPorts (p q : Nat → Nat) (W c : Nat) : Prop :=
  let b := nextColumns q W
  3≤c ∧ W=2*c ∧ c%2=1 ∧ W%4=2 ∧
  q (c-1)=1 ∧ q c=1 ∧ carry q c=0 ∧
  b c=2 ∧ carry b c=1 ∧ carry b (c+1)=0 ∧
  nextColumns b (W+1) c=6 ∧
  p (c-1)=p c ∧ p (c-1)=10*carry p c ∧
  carry p (c-1)+carry p c=1 ∧
  carry p (c+1)=carry p c ∧
  ((p (c-1)=0 ∧ carry p (c-1)=1 ∧ carry p c=0) ∨
   (p (c-1)=10 ∧ carry p (c-1)=0 ∧ carry p c=1))

private theorem growing_next_admissible
    (q : Nat → Nat) (W : Nat) (admissible : Admissible W q)
    (growing : carry q W=1) :
    Admissible (W+1) (nextColumns q W) := by
  have next := NormalizationBridge.admissible_next q W admissible
  simpa only [nextWidth,growing,Nat.one_ne_zero,if_false] using next

/-- A supplied alternating adjacent pair emits9 through the original
growing map, independently of its bounded actual source inlets. -/
private theorem alternating_middle_coefficient
    (q : Nat → Nat) (W i : Nat)
    (admissible : Admissible W q) (growing : carry q W=1)
    (left : 3≤i) (room : i<W)
    (previous : q (i-1)=(if (i-1)%2=0 then 1 else 8))
    (current : q i=(if i%2=0 then 1 else 8)) :
    nextColumns q W i=9 := by
  have bit (j : Nat) (hj : j≤W) : carry q j≤1 :=
    carry_bounded q W admissible.2.2.1 j hj
  have emit := sourceCoefficient_eq_next q W i admissible.1
    (by omega) admissible.2.2.2.1 growing
  rw [sourceCoefficient,if_neg (by omega : ¬ (i=0 ∨ i=W))] at emit
  unfold mix at emit
  have lowBit := bit (i-1) (by omega)
  have highBit := bit (W-1-i) (by omega)
  by_cases even : i%2=0
  · have oddPrevious : (i-1)%2=1 := by omega
    rw [if_pos even] at current
    rw [if_neg (by omega : ¬ (i-1)%2=0)] at previous
    rw [previous,current] at emit
    omega
  · have evenPrevious : (i-1)%2=0 := by omega
    rw [if_neg even] at current
    rw [if_pos evenPrevious] at previous
    rw [previous,current] at emit
    omega

/-- This is forward propagation in the actual growing successor. It does
not assert F53's predecessor odd-carry induction or choose reflected bits. -/
private theorem alternating_middle_inlet
    (q : Nat → Nat) (W i : Nat)
    (admissible : Admissible W q) (growing : carry q W=1)
    (left : 3≤i) (room : i≤W)
    (initial : carry (nextColumns q W) 3=1)
    (alternates : AlternatingBefore q i) :
    carry (nextColumns q W) i=1 := by
  have advance : ∀ k, 3+k≤i → carry (nextColumns q W) (3+k)=1 := by
    intro k
    induction k with
    | zero =>
      intro _bound
      simpa only [Nat.add_zero] using initial
    | succ k ih =>
      intro bound
      have prior := ih (by omega)
      have column := alternating_middle_coefficient q W (3+k)
        admissible growing (by omega) (by omega)
        (alternates (3+k-1) (by omega) (by omega))
        (alternates (3+k) (by omega) (by omega))
      have step :
          carry (nextColumns q W) (3+k+1)=
            (nextColumns q W (3+k)+carry (nextColumns q W) (3+k))/10 := rfl
      rw [column,prior] at step
      simpa only [Nat.add_assoc] using step
  simpa only [show 3+(i-3)=i by omega] using advance (i-3) (by omega)

/-- Every port belongs to the SAME predecessor, source and growing
successor. Both coefficient9 aliases remain in the actual equations. -/
theorem same_first_deviation_ports
    (p q : Nat → Nat) (W i : Nat)
    (preAdmissible : Admissible W p) (admissible : Admissible W q)
    (preFlat : carry p W=0)
    (preMap : ∀ j, j<W → nextColumns p W j=q j)
    (growing : carry q W=1)
    (flat : carry (nextColumns q W) (W+1)=0)
    (guarded : SourceGuard q W)
    (initial : carry (nextColumns q W) 3=1)
    (left : 3≤i) (room : i<W)
    (alternates : AlternatingBefore q i)
    (different : q i≠(if i%2=0 then 1 else 8)) :
    DeviationPorts p q W i := by
  let b := nextColumns q W
  have bAdmissible := growing_next_admissible q W admissible growing
  have qBit (j : Nat) (hj : j≤W) : carry q j≤1 :=
    carry_bounded q W admissible.2.2.1 j hj
  have pBit (j : Nat) (hj : j≤W) : carry p j≤1 :=
    carry_bounded p W preAdmissible.2.2.1 j hj
  have bBit (j : Nat) (hj : j≤W+1) : carry b j≤1 :=
    carry_bounded b (W+1) bAdmissible.2.2.1 j hj
  have preceding := alternates (i-1) (by omega) (by omega)
  have precedingSmall : q (i-1)≤8 := by
    split at preceding <;> omega
  have lowSource : carry q i=0 := by
    have equation : carry q (i-1+1)=(q (i-1)+carry q (i-1))/10 := rfl
    rw [show i-1+1=i by omega] at equation
    have bound := qBit (i-1) (by omega)
    omega
  have lowMiddle : carry b i=1 :=
    alternating_middle_inlet q W i admissible growing left (by omega)
      initial alternates
  have sourceStep := folded_carry_transition q W i room admissible.2.2.2.1
  have sourceLow : carry q (i+1)=q i/10 := by
    simpa only [lowSource,Nat.add_zero] using sourceStep.1
  have currentBound := admissible.2.2.1 i room
  have sourceHighBit := qBit (W-1-i) (by omega)
  have oldSourceBit := qBit (i-1) (by omega)
  have emit := sourceCoefficient_eq_next q W i admissible.1
    (by omega) admissible.2.2.2.1 growing
  rw [sourceCoefficient,if_neg (by omega : ¬ (i=0 ∨ i=W))] at emit
  have middleValue :
      b i=q i%10+(if i%2=0 then 8 else 1)+
        (q i+carry q (W-1-i))/10 := by
    unfold mix at emit
    by_cases even : i%2=0
    · have oddPrevious : ¬ (i-1)%2=0 := by omega
      rw [if_neg oddPrevious] at preceding
      rw [if_pos even]
      rw [preceding] at emit
      change _=b i at emit
      omega
    · have evenPrevious : (i-1)%2=0 := by omega
      rw [if_pos evenPrevious] at preceding
      rw [if_neg even]
      rw [preceding] at emit
      change _=b i at emit
      omega
  have middleStep := folded_carry_transition b (W+1) i
    (by omega) bAdmissible.2.2.2.1
  have middleLow : carry b (i+1)=(b i+1)/10 := by
    simpa only [lowMiddle] using middleStep.1
  have middleHigh :
      carry b (W+1-i)=(b i+carry b (W-i))/10 := by
    simpa only [show W+1-1-i=W-i by omega] using middleStep.2
  have small := (hundred_small_iff_sourceGuard q W admissible.1
    admissible.2.2.2.1 growing flat).mpr guarded
  have middleEmission := folded_emission_no_overflow b (W+1) i
    (by omega) bAdmissible.2.2.2.1 flat
  have finalLow : (b i+1)%10+(b i+carry b (W-i))%10≤9 := by
    have bounded := small i (by omega)
    rw [middleEmission,lowMiddle,
      show W+1-1-i=W-i by omega] at bounded
    exact bounded
  have middleHighBit := bBit (W-i) (by omega)
  have preEmission : q i=
      (p i+carry p i)%10+(p i+carry p (W-1-i))%10 := by
    rw [←preMap i room]
    exact folded_emission_no_overflow p W i room preAdmissible.2.2.2.1 preFlat
  have preStep := folded_carry_transition p W i room preAdmissible.2.2.2.1
  have oddCases : i%2=1 →
      (q i≤3 ∨ q i=9 ∨ (10≤q i ∧ q i≤12) ∨ 17≤q i) := by
    intro odd
    have evenFalse : ¬ i%2=0 := by omega
    rw [if_neg evenFalse] at middleValue different
    omega
  have evenCases : i%2=0 →
      ((2≤q i ∧ q i≤6) ∨ (10≤q i ∧ q i≤15)) := by
    intro even
    rw [if_pos even] at middleValue different
    omega
  have limiting : (b i=4 ∨ b i=14) → carry b (W-i)=0 := by
    intro endpoint
    omega
  have ninePorts : b i=9 →
      carry b (i+1)=1 ∧ carry b (W+1-i)=carry b (W-i) := by
    intro atNine
    constructor <;> omega
  have zeroPorts : q i=0 → carry p i=1 →
      p i=9 ∧ carry p (W-1-i)=1 ∧
      carry p (i+1)=1 ∧ carry p (W-i)=1 := by
    intro atZero inlet
    have coefficientBound := preAdmissible.2.2.1 i room
    have reflectedBit := pBit (W-1-i) (by omega)
    constructor
    · omega
    · constructor
      · omega
      · constructor <;> omega
  exact ⟨lowSource,lowMiddle,sourceLow,sourceStep.2,middleValue,
    middleLow,middleHigh,finalLow,preEmission,preStep.1,preStep.2,
    oddCases,evenCases,limiting,ninePorts,zeroPorts⟩

/-- The even-width alternating boundary is an actual retained center.
Its immediate predecessor has two correlated central possibilities;
neither is removed by a false odd-center parity argument. -/
theorem guarded_alternating_even_center
    (p q : Nat → Nat) (W c : Nat)
    (preAdmissible : Admissible W p) (admissible : Admissible W q)
    (preFlat : carry p W=0)
    (preMap : ∀ j, j<W → nextColumns p W j=q j)
    (growing : carry q W=1)
    (flat : carry (nextColumns q W) (W+1)=0)
    (guarded : SourceGuard q W)
    (initial : carry (nextColumns q W) 3=1)
    (room : 3≤c) (width : W=2*c)
    (alternates : ∀ j, 2≤j → 2*j<W →
      q j=(if j%2=0 then 1 else 8)) :
    EvenCenterPorts p q W c := by
  let b := nextColumns q W
  have bAdmissible := growing_next_admissible q W admissible growing
  have qBit := carry_bounded q W admissible.2.2.1
  have bBit := carry_bounded b (W+1) bAdmissible.2.2.1
  have pBit := carry_bounded p W preAdmissible.2.2.1
  have leftValue := alternates (c-1) (by omega) (by omega)
  have mirrored := admissible.2.2.2.1 (c-1) (by omega)
  rw [show W-1-(c-1)=c by omega] at mirrored
  have smallLeft : q (c-1)≤8 := by
    split at leftValue <;> omega
  have sourceInlet : carry q c=0 := by
    have equation : carry q (c-1+1)=(q (c-1)+carry q (c-1))/10 := rfl
    rw [show c-1+1=c by omega] at equation
    have bound := qBit (c-1) (by omega)
    omega
  have growingCell := folded_emission_overflow q W c (by omega) growing
  rw [show W-c=c by omega,extended,if_pos (by omega : c<W)] at growingCell
  change b c=(q c+carry q c)%10+(q c+carry q c)%10 at growingCell
  have centerEmission := folded_emission_no_overflow b (W+1) c
    (by omega) bAdmissible.2.2.2.1 flat
  rw [show W+1-1-c=c by omega] at centerEmission
  have centerLow := (hundred_small_iff_sourceGuard q W admissible.1
    admissible.2.2.2.1 growing flat).mpr guarded c (by omega)
  have middleBit := bBit c (by omega)
  have odd : c%2=1 := by
    by_cases even : c%2=0
    · have previousOdd : ¬ (c-1)%2=0 := by omega
      rw [if_neg previousOdd] at leftValue
      have current : q c=8 := by omega
      rw [current,sourceInlet] at growingCell
      rw [centerEmission] at centerLow
      omega
    · omega
  have previousEven : (c-1)%2=0 := by omega
  rw [if_pos previousEven] at leftValue
  have current : q c=1 := mirrored.symm.trans leftValue
  have middleCenter : b c=2 := by
    rw [current,sourceInlet] at growingCell
    omega
  have beforeCenter : AlternatingBefore q c := by
    intro j left right
    exact alternates j left (by omega)
  have middleInlet : carry b c=1 :=
    alternating_middle_inlet q W c admissible growing room (by omega)
      initial beforeCenter
  have middleOutlet : carry b (c+1)=0 := by
    change (b c+carry b c)/10=0
    rw [middleCenter,middleInlet]
  have terminalCenter : nextColumns b (W+1) c=6 := by
    rw [centerEmission,middleCenter,middleInlet]
  have preMirror := preAdmissible.2.2.2.1 (c-1) (by omega)
  rw [show W-1-(c-1)=c by omega] at preMirror
  have preCell := (folded_emission_no_overflow p W (c-1)
    (by omega) preAdmissible.2.2.2.1 preFlat).symm.trans
      (preMap (c-1) (by omega))
  rw [show W-1-(c-1)=c by omega,leftValue] at preCell
  have preStep := folded_carry_transition p W (c-1) (by omega)
    preAdmissible.2.2.2.1
  rw [show c-1+1=c by omega,
    show W-(c-1)=c+1 by omega,
    show W-1-(c-1)=c by omega] at preStep
  have coefficientBound := preAdmissible.2.2.1 (c-1) (by omega)
  have priorBit := pBit (c-1) (by omega)
  have centralBit := pBit c (by omega)
  have preValue : p (c-1)=10*carry p c := by omega
  have complementary : carry p (c-1)+carry p c=1 := by omega
  have shared : carry p (c+1)=carry p c := by omega
  have cases :
      (p (c-1)=0 ∧ carry p (c-1)=1 ∧ carry p c=0) ∨
      (p (c-1)=10 ∧ carry p (c-1)=0 ∧ carry p c=1) := by
    by_cases zero : carry p c=0
    · exact Or.inl ⟨by omega,by omega,zero⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  exact ⟨room,width,odd,by omega,leftValue,current,sourceInlet,middleCenter,
    middleInlet,middleOutlet,terminalCenter,preMirror,preValue,
    complementary,shared,cases⟩

/-- Both genuine prefix aliases of the immediate flat predecessor.
No assertion concerns a first-ever head11 visit or a count-one return. -/
def Predecessor1191Ports (p : Nat → Nat) (W : Nat) : Prop :=
  p 0=5 ∧ carry p 1=0 ∧ carry p (W-1)=1 ∧
  carry p (W-2)=1 ∧ p 2=10 ∧ carry p 3=1 ∧
  ((p 1=9 ∧ carry p 2=0 ∧ carry p (W-3)=1) ∨
   (p 1=14 ∧ carry p 2=1 ∧ carry p (W-3)=0))

/- The next two scalar declarations are literal donors from F53c93bc
and remain literal in selected a81e579. Only its finite initial-prefix
dependency is exposed below. The backward odd-carry induction is not
copied, invoked outside scope, or reproved. -/
private theorem one_cell_ports
    (p lo hi nextLo nextHi : Nat)
    (bounded : p≤18) (loBit : lo≤1) (nextHiBit : nextHi≤1)
    (ordinary : nextLo=(p+lo)/10)
    (reflected : hi=(p+nextHi)/10)
    (emission : (p+lo)%10+(p+nextHi)%10=1) :
    nextLo=hi ∧ lo+nextHi=1 ∧ p=10*hi := by
  omega

private theorem nine_cell_cases
    (p nextHi : Nat) (bounded : p≤18) (nextHiBit : nextHi≤1)
    (reflected : (p+nextHi)/10=1)
    (emission : p%10+(p+nextHi)%10=9) :
    nextHi=1 ∧ (p=9 ∨ p=14) := by
  omega

/-- This finite prefix consumer needs only the three supplied target
coefficients, not F53's entire chosen family. -/
theorem same_flat_predecessor_1191_ports
    (p q : Nat → Nat) (W : Nat)
    (admissible : Admissible W p) (room : 3≤W)
    (flat : carry p W=0)
    (same : ∀ i, i<W → nextColumns p W i=q i)
    (head : q 0=11) (second : q 1=9) (third : q 2=1) :
    Predecessor1191Ports p W := by
  have bounded (i : Nat) (hi : i<W) : p i≤18 :=
    admissible.2.2.1 i hi
  have bit (i : Nat) (hi : i≤W) : carry p i≤1 :=
    carry_bounded p W admissible.2.2.1 i hi
  have emit (i : Nat) (hi : i<W) :
      (p i+carry p i)%10+(p i+carry p (W-1-i))%10=q i :=
    (folded_emission_no_overflow p W i hi admissible.2.2.2.1 flat).symm.trans
      (same i hi)
  have zero : carry p 0=0 := rfl
  have headRow : p 0%10+(p 0+carry p (W-1))%10=11 := by
    simpa only [Nat.sub_zero,zero,Nat.add_zero,head] using emit 0 (by omega)
  have endQuotient : (p 0+carry p (W-1))/10=0 := by
    have h := (folded_carry_transition p W 0 (by omega)
      admissible.2.2.2.1).2
    simpa only [Nat.sub_zero,flat] using h.symm
  have headBound := bounded 0 (by omega)
  have highBit := bit (W-1) (by omega)
  have preHead : p 0=5 := by omega
  have high : carry p (W-1)=1 := by omega
  have low : carry p 1=0 := by
    change (p 0+0)/10=0
    rw [preHead]
  have secondRow : p 1%10+(p 1+carry p (W-2))%10=9 := by
    simpa only [show W-1-1=W-2 by omega,low,Nat.add_zero,second]
      using emit 1 (by omega)
  have secondRise : (p 1+carry p (W-2))/10=1 := by
    have h := (folded_carry_transition p W 1 (by omega)
      admissible.2.2.2.1).2
    rw [show W-1-1=W-2 by omega,high] at h
    exact h.symm
  obtain ⟨highTwo,secondCases⟩ := nine_cell_cases
    (p 1) (carry p (W-2)) (bounded 1 (by omega))
    (bit (W-2) (by omega)) secondRise secondRow
  have lowTwoEquation : carry p 2=p 1/10 := by
    change (p 1+carry p 1)/10=p 1/10
    rw [low,Nat.add_zero]
  have thirdRow :
      (p 2+carry p 2)%10+(p 2+carry p (W-3))%10=1 := by
    simpa only [show W-1-2=W-3 by omega,third] using emit 2 (by omega)
  have thirdLow : carry p 3=(p 2+carry p 2)/10 :=
    (folded_carry_transition p W 2 (by omega) admissible.2.2.2.1).1
  have thirdHigh : carry p (W-2)=(p 2+carry p (W-3))/10 := by
    simpa only [show W-1-2=W-3 by omega] using
      (folded_carry_transition p W 2 (by omega) admissible.2.2.2.1).2
  obtain ⟨thirdCarry,thirdBalance,thirdValue⟩ :=
    one_cell_ports (p 2) (carry p 2) (carry p (W-2))
      (carry p 3) (carry p (W-3)) (bounded 2 (by omega))
      (bit 2 (by omega)) (bit (W-3) (by omega))
      thirdLow thirdHigh thirdRow
  have thirdOne : carry p 3=1 := thirdCarry.trans highTwo
  have thirdTen : p 2=10 := by omega
  refine ⟨preHead,low,high,highTwo,thirdTen,thirdOne,?_⟩
  rcases secondCases with nine | fourteen
  · exact Or.inl ⟨nine,by omega,by omega⟩
  · exact Or.inr ⟨fourteen,by omega,by omega⟩

/-- An actual zero departure removes the predecessor-second14 alternative.
The surviving predecessor-second9 is kept with its two true inlet ones. -/
theorem zero_third_departure
    (p q : Nat → Nat) (W : Nat)
    (admissible : Admissible W p) (room : 4≤W)
    (flat : carry p W=0)
    (same : ∀ i, i<W → nextColumns p W i=q i)
    (initial : Predecessor1191Ports p W)
    (departure : q 3=0) :
    p 1=9 ∧ p 3=9 ∧ carry p 4=1 ∧
    carry p (W-4)=1 ∧ carry p (W-3)=1 := by
  obtain ⟨_head,_low,_high,_highTwo,_thirdTen,thirdOne,aliases⟩ := initial
  have emit := (folded_emission_no_overflow p W 3 (by omega)
    admissible.2.2.2.1 flat).symm.trans (same 3 (by omega))
  rw [show W-1-3=W-4 by omega,thirdOne,departure] at emit
  have bound := admissible.2.2.1 3 (by omega)
  have bit := carry_bounded p W admissible.2.2.1 (W-4) (by omega)
  have coefficient : p 3=9 := by omega
  have nextHigh : carry p (W-4)=1 := by omega
  have step := folded_carry_transition p W 3 (by omega) admissible.2.2.2.1
  rw [show W-1-3=W-4 by omega,coefficient,thirdOne,nextHigh] at step
  have nextLow : carry p 4=1 := by omega
  have high : carry p (W-3)=1 := by omega
  have second : p 1=9 := by
    rcases aliases with nine | fourteen
    · exact nine.1
    · omega
  exact ⟨second,coefficient,nextLow,nextHigh,high⟩

/-- The original caller supplies the predecessor, the whole guard, the
middle inlet and all physical widths internally. Quantified alternating
prefixes below are conditional tests at the SAME supplied source, not new
raw assumptions or a replacement source selection. -/
theorem same_supplied_k2_1191_deviations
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
        columnSum e L c=2 ∧ columnSum d L c=6) := by
  have previous := same_supplied_k2_1191_cells
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  obtain ⟨_whole,roomW,width,guarded,_memQ,_memB,_memC,
    _qOne,_qFarTwo,_qFarOne,_b0,_b1,_b2,_bOne,_bTwo,bThree,
    _bFarTwo,_bFarOne,_rhoBit,_c0,_c1,_c2,_earlierHigh⟩ := previous
  let q := columnSum g W
  let b := nextColumns q W
  have qAdmissible := NormalizationBridge.canonical_admissible
    (orbit 196 (t-2)) g W incoming
  obtain ⟨q0,q1,q2⟩ := prefix1191
  have atLeastFive : 5≤W := by
    by_cases three : W=3
    · have h := columnSum_symmetric g W 0 (by omega)
      rw [show W-1-0=2 by omega,q0,q2] at h
      omega
    by_cases four : W=4
    · have h := columnSum_symmetric g W 1 (by omega)
      rw [show W-1-1=2 by omega,q1,q2] at h
      omega
    omega
  have wide : 6≤W := by
    by_cases five : W=5
    · have even := qAdmissible.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at even
      omega
    omega
  have entry := profile.strong.entry
  have run := entry.full.profiled.run
  have mapB : ∀ j, j<L → b j=columnSum e L j := entry.incoming_columns
  have carryB := carry_congr_upto b (columnSum e L) L mapB
  have bInitial : carry b 3=1 :=
    (carryB 3 (by omega)).trans bThree
  have actualFlat : carry (columnSum e L) L=0 := by
    have zero := run.zero 0 (by decide)
    change carry (columnSum e L) L=0 at zero
    exact zero
  have bFlat : carry b (W+1)=0 := by
    rw [width]
    exact (carryB L (Nat.le_refl L)).trans actualFlat
  obtain ⟨w,K,before⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  have stepEquation : step (orbit 196 (t-3))=orbit 196 (t-2) := by
    calc
      step (orbit 196 (t-3))=orbit 196 (t-3+1) := rfl
      _=orbit 196 (t-2) := by rw [show t-3+1=t-2 by omega]
  have incomingEdge := canonical_step_digits
    (orbit 196 (t-3)) (orbit 196 (t-2)) K W w g before incoming stepEquation
  rcases incomingEdge.digits with ⟨preFlat,sameWidth,_digits⟩ |
      ⟨preGrow,sameWidth,digits⟩
  · subst K
    have pAdmissible := NormalizationBridge.canonical_admissible
      (orbit 196 (t-3)) w W before
    have preMap : ∀ j, j<W → nextColumns (columnSum w W) W j=q j :=
      incomingEdge.columns
    have initial := same_flat_predecessor_1191_ports
      (columnSum w W) q W pAdmissible roomW preFlat preMap q0 q1 q2
    refine ⟨profile,wide,width,guarded,w,before,incomingEdge,preFlat,initial,?_,?_,?_⟩
    · intro i left room alternates different
      exact same_first_deviation_ports (columnSum w W) q W i
        pAdmissible qAdmissible preFlat preMap growing bFlat guarded
        bInitial left room alternates different
    · intro departure
      exact zero_third_departure (columnSum w W) q W pAdmissible
        (by omega) preFlat preMap initial departure
    · intro c sameWidth alternates
      have centerRoom : 3≤c := by omega
      have center := guarded_alternating_even_center
        (columnSum w W) q W c pAdmissible qAdmissible preFlat preMap
        growing bFlat guarded bInitial centerRoom sameWidth alternates
      have originalCenter := center
      obtain ⟨_cRoom,_same,_odd,_mod,_left,_right,_qIn,
        bCenter,bIn,_bOut,_last,_preMirror,_preValue,_preBalance,_preShared,_cases⟩ :=
          center
      have eCenter : columnSum e L c=2 :=
        (mapB c (by omega)).symm.trans bCenter
      have eIn : carry (columnSum e L) c=1 :=
        (carryB c (by omega)).symm.trans bIn
      have finalMap := run.final_columns c (by omega)
      change nextColumns (columnSum e L) L c=columnSum d L c at finalMap
      have emission := folded_emission_no_overflow (columnSum e L) L c
        (by omega) (columnSum_symmetric e L) actualFlat
      rw [show L-1-c=c by omega,eCenter,eIn] at emission
      have dCenter : columnSum d L c=6 := by omega
      exact ⟨originalCenter,eCenter,dCenter⟩
  · have last := digits K (by omega)
    have one : extended (columnSum w K) K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,preGrow]
    rw [one] at last
    have unitsBound := incoming.2.1 0 incoming.1
    change g 0+g (W-1)=11 at q0
    rw [show W-1=K by omega] at q0
    omega

#print axioms same_first_deviation_ports
#print axioms guarded_alternating_even_center

#print axioms same_flat_predecessor_1191_ports
#print axioms zero_third_departure
#print axioms same_supplied_k2_1191_deviations

end Direct196Nongrowth.TwoEntry1191Deviation
