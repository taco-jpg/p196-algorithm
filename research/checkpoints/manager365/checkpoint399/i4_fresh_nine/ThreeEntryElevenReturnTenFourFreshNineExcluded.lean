import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard

/-!
SOURCE_ONLY_UNCOMPILED.
The fresh9 growing origin is incompatible with the SAME i=4 ten-entry
pre-entry record. The i=2 branch, fresh11/fresh14 alternatives, and
the original count-one eleven-return event remain untouched.
GrowCell and actual_grow_cell below are literal private donors from
cd28ee64ae2c5b72a47d2f19f6440d3b9e5f486b; they are not new results.
No native compile, kernel acceptance, or printed axiom result is claimed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

/-- The original growing map cannot feed the supplied i=4 pre-entry.
Only columns 0 through 3 are needed; no i=2 exit condition is assumed. -/
theorem growing_nine_ten_four_pre_entry_impossible
    (J N K : Nat) (A U V X Y S : Nat → Nat)
    (aAd : Admissible J A) (growing : carry A J=1) (room : 4≤J)
    (mapped : ∀ j,j<J → nextColumns A J j=U j)
    (head : A 0=9) (second : U 1=7 ∨ U 1=16)
    (pre : TenFourPreEntryAt N K U V X Y S) : False := by
  have zero := actual_grow_cell A J 0 (U 0) aAd (by omega) growing
    (mapped 0 (by omega))
  have one := actual_grow_cell A J 1 (U 1) aAd (by omega) growing
    (mapped 1 (by omega))
  have two := actual_grow_cell A J 2 (U 2) aAd (by omega) growing
    (mapped 2 (by omega))
  have three := actual_grow_cell A J 3 (U 3) aAd (by omega) growing
    (mapped 3 (by omega))
  have lowInitial : carry A 0=0 := rfl
  have lowOne : carry A 1=0 := by
    have step := zero.ordinary
    omega
  have highOne : carry A (J-1)=1 := by
    have bound := zero.hiNextBound
    have step := zero.reflected
    simp only [Nat.sub_zero,Nat.zero_add] at step
    omega
  have delayOne : extended A J (J-1)=0 := by
    have step := zero.delayed
    omega
  have currentSeven : U 1=7 := by
    have emitted := one.emitted
    have remainderBound := Nat.mod_lt (A 1+carry A 1) (by decide : 0<10)
    omega
  have sourceSeventeen : A 1=17 := by
    have bounded := one.aBound
    have highBound := one.hiNextBound
    have reflected := one.reflected
    have emitted := one.emitted
    omega
  have lowTwo : carry A 2=1 := by
    have step := one.ordinary
    omega
  have betaTwoBound : carry A (J-2)≤1 := one.hiNextBound
  have betaThreeBound : carry A (J-3)≤1 := two.hiNextBound
  have delayTwo : extended A J (J-2)=7+carry A (J-2) := by
    have step := one.delayed
    omega
  rcases pre with
    ⟨vTwo,xTwo,yTwo,sTwo,vThree,xThree,yThree,sThree,
      uTwo,uLowThree,uDelayThree,uThree,uLowFour,rest⟩
  have currentTwo : U 2=10 := by
    have emitted := two.emitted
    have remainderBound := Nat.mod_lt (A 2+carry A 2) (by decide : 0<10)
    omega
  have currentBetaTwo : carry U (N-2)=1 := by omega
  have sourceTwo : A 2=2 ∨ A 2=11 := by
    have emitted := two.emitted
    have reflected := two.reflected
    have bounded := two.aBound
    omega
  have delayThree : extended A J (J-3)≤3 := by
    have step := two.delayed
    omega
  have currentThreeBound : U 3≤12 := by
    have emitted := three.emitted
    have remainderBound := Nat.mod_lt (A 3+carry A 3) (by decide : 0<10)
    omega
  have currentThree : U 3=9 := by omega
  have currentBetaThree : carry U (N-3)=0 := by omega
  have ordinaryFour : carry U 4=(U 3+carry U 3)/10 := rfl
  omega

/-- The width and admissibility premises come from the SAME original
entry history and interior event. No new history or fresh time is selected. -/
theorem same_ten_four_fresh_nine_impossible
    (r s W L a : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 4)
    (pre : TenFourPreEntryAt (ActualWidth s) (ActualWidth r)
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r))
    (origin : s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) : False := by
  rcases entry with ⟨heads,vOne,vRef,xOne,xRef,yOne,yRef,sourceCases⟩
  rcases heads with
    ⟨time,hZero,hOne,hTwo,hThree,hLast,gZero,gOne,gTwo,gThree,
      highOne,highTwo,highThree,entryWidth⟩
  have width : ActualWidth r+1=W := rows.2.2.2.2.2.1
  have centerRoom : 2*4+2<W := event.2.2.1
  have sourceWidth : ActualWidth s=ActualWidth a+1 := origin.2.2.2
  have room : 4≤ActualWidth a := by omega
  have before : a<r := by omega
  have aAd := history.2.1 a (by omega)
  have mapped : ∀ j,j<ActualWidth a →
      nextColumns (ActualColumns a) (ActualWidth a) j=ActualColumns s j := by
    intro j inside
    have nextInside : j<ActualWidth (a+1) := by
      rw [←origin.1]
      omega
    have step := (history.2.2.1 a before).2 j nextInside
    rw [←origin.1] at step
    exact step.symm
  have second : ActualColumns s 1=7 ∨ ActualColumns s 1=16 := by
    rcases sourceCases with seven | sixteen
    · exact Or.inl seven.1
    · exact Or.inr sixteen.1
  exact growing_nine_ten_four_pre_entry_impossible
    (ActualWidth a) (ActualWidth s) (ActualWidth r)
    (ActualColumns a) (ActualColumns s) (ActualColumns (s+1))
    (ActualColumns (s+2)) (ActualColumns (s+3)) (ActualColumns r)
    aAd origin.2.2.1 room mapped origin.2.1 second pre

/-- Preserve the entire existing supplied event and its P4=14 guard
refinement, and remove only its fresh9 origin when that SAME i equals 4. -/
theorem refine_supplied_ten_four_fresh_nine
    (t L W r s i : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (held : (EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) :
    (((EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) ∧
    (i=4 → TenFourSharpAt W
      (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W))) ∧
    (i=4 → ∀ a,¬(s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1)) := by
  refine ⟨refine_supplied_ten_four_event t L W r s i d e g old held,?_⟩
  intro atFour a origin
  have event := held.1.2.2.2.1
  have pre := (held.2 atFour).1
  subst i
  exact same_ten_four_fresh_nine_impossible r s W L a
    (columnSum g W) (columnSum e L) held.1.1 held.1.2.1
    held.1.2.2.1 event pre origin

#print axioms growing_nine_ten_four_pre_entry_impossible
#print axioms same_ten_four_fresh_nine_impossible
#print axioms refine_supplied_ten_four_fresh_nine

end Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded
