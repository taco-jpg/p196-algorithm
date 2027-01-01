import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory

/-!
SOURCE_ONLY_UNCOMPILED.
This successor consumes the SAME selected ten-entry i=2 history.
Only the fresh head9-growing predecessor is refined. The other two
OuterTenEntry alternatives, i4, and the original eleven count1 remain.
The existing actual_growing_second donor requires head>=10 and is
therefore not used at this head9 predecessor.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory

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

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

def TenFreshNineAt (a s : Nat) : Prop :=
  s=a+1 ∧ ActualWidth s=ActualWidth a+1 ∧ 4≤ActualWidth a ∧
  ActualHead a=9 ∧ ActualGrowth a=1 ∧
  ActualColumns a 1=17 ∧
  carry (ActualColumns a) 1=0 ∧ carry (ActualColumns a) 2=1 ∧
  carry (ActualColumns a) (ActualWidth a-1)=1 ∧
  carry (ActualColumns a) (ActualWidth a-2)≤1 ∧
  carry (ActualColumns a) (ActualWidth a-3)≤1 ∧
  carry (ActualColumns a) 3=
    carry (ActualColumns a) (ActualWidth a-2) ∧
  extended (ActualColumns a) (ActualWidth a) (ActualWidth a-2)=
    7+carry (ActualColumns a) (ActualWidth a-2) ∧
  ActualColumns a 2+8=ActualColumns s 2+
    9*carry (ActualColumns a) (ActualWidth a-2) ∧
  (ActualColumns a 2=2 ∨ ActualColumns a 2=3 ∨
    ActualColumns a 2=11 ∨ ActualColumns a 2=12) ∧
  ActualColumns a 2≠9 ∧
  ActualColumns s 1=7 ∧ carry (ActualColumns s) 2=0 ∧
  carry (ActualColumns s) (ActualWidth s-1)=0 ∧
  (ActualColumns s 2=10 ∨ ActualColumns s 2=11) ∧
  carry (ActualColumns s) 3=1 ∧
  carry (ActualColumns s) (ActualWidth s-2)=1 ∧
  ActualColumns (s+1) 2+2=ActualColumns s 2 ∧
  carry (ActualColumns a) (ActualWidth a-2)=
    (ActualColumns a 2+carry (ActualColumns a) (ActualWidth a-3))/10 ∧
  carry (ActualColumns a) 3=(ActualColumns a 2+1)/10 ∧
  extended (ActualColumns a) (ActualWidth a) (ActualWidth a-3)=
    (ActualColumns a 2+carry (ActualColumns a) (ActualWidth a-3))%10 ∧
  ActualColumns s 1=
    (ActualColumns a 1+carry (ActualColumns a) 1)%10+
      extended (ActualColumns a) (ActualWidth a) (ActualWidth a-1) ∧
  ActualColumns s 2=(ActualColumns a 2+1)%10+
    7+carry (ActualColumns a) (ActualWidth a-2)

theorem same_ten_two_fresh_nine
    (s r W a : Nat) (entry : TenEntrySecond s r)
    (columns : TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)))
    (origin : s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) :
    TenEntrySecond s r ∧
    TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
    (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) ∧ TenFreshNineAt a s := by
  refine ⟨entry,columns,origin,?_⟩
  rcases columns with
    ⟨currentRoom,widthK,widthW,currentSecond,vThird,balance,currentCuts,
      currentDelay,currentRefBound,currentNextRefBound,currentThird,rest⟩
  have sourceWidth : ActualWidth s=ActualWidth a+1 := origin.2.2.2
  have room : 4≤ActualWidth a := by omega
  have zeroRoom : 0<ActualWidth a := by omega
  have oneRoom : 1<ActualWidth a := by omega
  have twoRoom : 2<ActualWidth a := by omega
  have admissible := actual_admissible a
  have headNine : ActualColumns a 0=9 := origin.2.1
  have growing : carry (ActualColumns a) (ActualWidth a)=1 := origin.2.2.1
  have map : ∀ j,j<ActualWidth a →
      nextColumns (ActualColumns a) (ActualWidth a) j=ActualColumns s j := by
    intro j _inside
    rw [origin.1]
    rfl
  have zero := actual_grow_cell (ActualColumns a) (ActualWidth a) 0
    (ActualColumns s 0) admissible zeroRoom growing (map 0 zeroRoom)
  have one := actual_grow_cell (ActualColumns a) (ActualWidth a) 1
    (ActualColumns s 1) admissible oneRoom growing (map 1 oneRoom)
  have two := actual_grow_cell (ActualColumns a) (ActualWidth a) 2
    (ActualColumns s 2) admissible twoRoom growing (map 2 twoRoom)
  have lowInitial : carry (ActualColumns a) 0=0 := rfl
  have lowZero : carry (ActualColumns a) 1=0 := by
    have step := zero.ordinary
    omega
  have highOne : carry (ActualColumns a) (ActualWidth a-1)=1 := by
    have bound := zero.hiNextBound
    have step := zero.reflected
    simp only [Nat.sub_zero,Nat.zero_add] at step
    omega
  have delayOne :
      extended (ActualColumns a) (ActualWidth a) (ActualWidth a-1)=0 := by
    have step := zero.delayed
    omega
  have currentSeven : ActualColumns s 1=7 := by
    have emitted := one.emitted
    have remainderBound := Nat.mod_lt (ActualColumns a 1) (by decide : 0<10)
    omega
  have currentLowTwo : carry (ActualColumns s) 2=0 := by omega
  have sourceSeventeen : ActualColumns a 1=17 := by
    have bounded := one.aBound
    have highBound := one.hiNextBound
    have reflected := one.reflected
    have emitted := one.emitted
    omega
  have lowTwo : carry (ActualColumns a) 2=1 := by
    have step := one.ordinary
    omega
  have betaTwoBound : carry (ActualColumns a) (ActualWidth a-2)≤1 :=
    one.hiNextBound
  have betaThreeBound : carry (ActualColumns a) (ActualWidth a-3)≤1 :=
    two.hiNextBound
  have delayTwo :
      extended (ActualColumns a) (ActualWidth a) (ActualWidth a-2)=
        7+carry (ActualColumns a) (ActualWidth a-2) := by
    have step := one.delayed
    omega
  have currentThirdLarge :
      ActualColumns s 2=10 ∨ ActualColumns s 2=11 := by
    have emitted := two.emitted
    omega
  -- The coefficient9 predecessor is retained until its actual emitted cell.
  have nonNine : ActualColumns a 2≠9 := by
    intro alias
    have emitted := two.emitted
    omega
  have lowThird : carry (ActualColumns a) 3=
      carry (ActualColumns a) (ActualWidth a-2) := by
    have ordinary := two.ordinary
    have reflected := two.reflected
    have bounded := two.aBound
    have emitted := two.emitted
    omega
  have affine : ActualColumns a 2+8=ActualColumns s 2+
      9*carry (ActualColumns a) (ActualWidth a-2) := by
    have ordinary := two.ordinary
    have emitted := two.emitted
    omega
  have alternatives :
      ActualColumns a 2=2 ∨ ActualColumns a 2=3 ∨
      ActualColumns a 2=11 ∨ ActualColumns a 2=12 := by omega
  have currentRefTwo : carry (ActualColumns s) (ActualWidth s-2)=1 := by omega
  have currentLowThree : carry (ActualColumns s) 3=1 := by omega
  have nextThird : ActualColumns (s+1) 2+2=ActualColumns s 2 := by omega
  have currentHighZero : carry (ActualColumns s) (ActualWidth s-1)=0 := by
    rcases entry with ⟨heads,v1,vr,x1,xr,y1,yr,sourceCases⟩
    rcases sourceCases with seven | sixteen
    · exact seven.2.1
    · omega
  refine ⟨origin.1,origin.2.2.2,room,origin.2.1,origin.2.2.1,
    sourceSeventeen,lowZero,lowTwo,highOne,betaTwoBound,betaThreeBound,
    lowThird,delayTwo,affine,alternatives,nonNine,currentSeven,currentLowTwo,
    currentHighZero,currentThirdLarge,currentLowThree,currentRefTwo,nextThird,
    two.reflected,?_,two.delayed,one.emitted,?_⟩
  · have step := two.ordinary
    omega
  · have step := two.emitted
    omega

def CountOneTenFreshNineData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s)

theorem refine_supplied_count_one_ten_fresh_nine
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenTwoData t L W d e g) :
    CountOneTenTwoData t L W d e g ∧ CountOneTenFreshNineData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past⟩ := two s entry atTwo
  refine ⟨columns,past,?_⟩
  intro a origin
  exact (same_ten_two_fresh_nine s r W a entry columns origin).2.2.2

def SelectedTenFreshNineData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenTwoHistoryData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenFreshNineData t L W d e g)

theorem refine_supplied_selected_ten_fresh_nine
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenTwoHistoryData t L W d e g) :
    SelectedTenFreshNineData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_fresh_nine t L W d e g (held.2 outer)).2

theorem first_hit_ten_fresh_nine
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))  :
    ((((((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedEntryHistoryData t L W d e g)) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedFourteenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFourEventData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenTwoHistoryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshNineData t L W d e g) := by
  have held := first_hit_ten_two_history t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_fresh_nine t L W d e g
    (held.2 W e g old incoming growing)

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine
