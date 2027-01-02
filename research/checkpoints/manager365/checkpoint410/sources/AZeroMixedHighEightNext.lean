import P196.Direct196Overflow.AZeroMixedLowSixNext
import P196.Direct196Overflow.AZeroHighSevenTransfer

/-!
The SAME HighSeven/H8 sibling at the retained j+2 witness.
The actual next binary-D cell excludes G12. G16 supplies SixteenTail/H8;
the following original cell retains HighZero/H1 or LowNine/H6.
Every room bound comes from the same actual center. No H7 or H9 cast,
new first-high event, selected row or global exclusion is used.
Source only; uncompiled.
-/
namespace Direct196Overflow.AZeroMixedHighEightNext

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedRelativeNine
open Direct196Overflow.AZeroMixedLowSixNext

set_option autoImplicit false
set_option Elab.async false

private theorem physical_steps (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hi : i<N-1) :
    Transition (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)) ∧
    Transition (actualState N g i) (g i) (actualState N g (i+1)) ∧
    Transition (actualState N f i) (f i) (actualState N f (i+1)) ∧
    Transition (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)) ∧
    emit (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)).high=g i ∧
    emit (actualState N g i) (g i) (actualState N g (i+1)).high=f i ∧
    emit (actualState N f i) (f i) (actualState N f (i+1)).high=e i ∧
    emit (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)).high=d i := by
  exact ⟨actual_transition_full _ _ rows.hAd i hi,
    actual_transition_full _ _ rows.gAd i (by omega),
    actual_transition_full _ _ rows.fAd i (by omega),
    actual_transition_full _ _ rows.eAd i (by omega),
    (actual_emit_full _ _ rows.hAd i hi).trans (rows.hMap i (by omega)),
    (actual_emit_full _ _ rows.gAd i (by omega)).trans (rows.gMap i (by omega)),
    (actual_emit_full _ _ rows.fAd i (by omega)).trans (rows.fMap i (by omega)),
    (actual_emit_full _ _ rows.eAd i (by omega)).trans (rows.eMap i (by omega))⟩

private theorem center_balances
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d) :
    N=2*(k+1) ∧ g k=14 ∧
      Balance (actualState (N-1) h k) 5 ∧
      Balance (actualState (N-1) h (k+1)) 9 := by
  obtain ⟨width,centers,hCenter,gCenter,fCenter,eCenter,dCenter,
    h18,hLow,hNext,hPrevious,hFollowing,hRef,hRefPrevious,hPorts,
    atCenter,afterCenter,g14,f9,e0,d0,low,balance,noRoom⟩ := center
  have gRoom : k<N := by omega
  have reflected := rows.gAd.2.2.2.1 k gRoom
  have reflectedIndex : N-1-k=k+1 := by omega
  rw [reflectedIndex] at reflected
  have current : g k=14 := by omega
  have lowValue : (actualState (N-1) h k).low=carry h k := rfl
  have highValue : (actualState (N-1) h k).high=1 := hRef
  have nextLow : (actualState (N-1) h (k+1)).low=1 := hPorts.2.1
  have nextHigh : (actualState (N-1) h (k+1)).high=carry h k := hPorts.2.2
  refine ⟨width,current,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact rows.hEnd
  · exact hLow
  · omega
  · omega
  · exact rows.hEnd
  · omega
  · omega
  · omega

private theorem off_neutral_p_carries
    (W i : Nat) (q h : Nat → Nat) (cell : PCarryCellAt W i q h)
    (nonzero : h i≠0) (nonneutral : h i≠9) (nonmaximum : h i≠18) :
    q i≠9 ∧ carry q (i+1)=carry q (W-i) := by
  obtain ⟨room,cap,ordinary,outgoing,reflected,inner,forward,backward,
    equation,ports⟩ := cell
  have equal : carry q (i+1)=carry q (W-i) := by
    rcases ports with same | alias
    · exact same
    · exact False.elim (nonneutral alias.1)
  refine ⟨?_,equal⟩
  intro alias
  omega

private theorem actual_bounded_h_column
    (N i B y : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : i<N-1)
    (balance : Balance (actualState (N-1) h i) B)
    (output : g i=y) (lower : B≤y) (upper : y≤B+9) :
    h i+B=y+9*carry h ((N-1)-i) ∧
    Balance (actualState (N-1) h (i+1)) (y-B) := by
  have step := actual_transition_full (N-1) h rows.hAd i room
  have emitted := (actual_emit_full (N-1) h rows.hAd i room).trans
    (rows.hMap i (by omega))
  have emission : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=y := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false,output] using emitted
  obtain ⟨sameQuotient,_nextEquation⟩ :=
    AZeroNineBalance.bounded_output_balance
      (h i) (actualState (N-1) h (i+1)).high
      (actualState (N-1) h i).low (actualState (N-1) h i).high
      (actualState (N-1) h i).delay.toNat B y
      step.1 step.2.2.1 balance.2.1 step.2.2.2.1 balance.2.2.2
      emission lower upper
  have joined := balance.2.2.2
  have equation : h i+B=y+9*(actualState (N-1) h i).high := by omega
  exact ⟨equation,balance_step _ _ (h i) B y step balance
    (emitted.trans output) lower upper⟩

def HighEightAdvanceAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧
  HighSeven (actualState N g i) (actualState N f i)
    (actualState (N+1) e i) ∧
  Balance (actualState (N-1) h i) 8 ∧
  i+1<k ∧ g i=16 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧
  (actualState N f i).high=1 ∧
  SixteenTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 8 ∧
  (h i=8 ∨ h i=17) ∧
  h i+8=16+9*carry h ((N-1)-i) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

theorem actual_high_eight_advance
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (high : HighSeven (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 8) :
    HighEightAdvanceAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  have nextHDomain : i+1<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have alternatives := high_seven_step _ _ _ _ _ _ _ _ _ _ high
    gt ft et gm fm em (rows.binary i (by omega))
  have sixteen : g i=16 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧
      (actualState N f i).high=1 ∧
      SixteenTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases alternatives with twelve | sixteen
    · obtain ⟨_g12,_f5,_e10,_d0,_fHigh,low⟩ := twelve
      obtain ⟨_nextH,nextG,nextF,nextE,_nextHMap,nextGMap,nextFMap,nextEMap⟩ :=
        physical_steps N (i+1) h g f e d rows nextHDomain
      exact False.elim (twelve_low_step_impossible _ _ _ _ _ _ _ _ _ _ low
        nextG nextF nextE nextGMap nextFMap nextEMap
        (rows.binary (i+1) (by omega)))
    · exact sixteen
  have bounded := actual_bounded_h_column N i 8 16 h g f e d rows
    domain balance sixteen.1 (by decide) (by decide)
  have nextBalance : Balance (actualState (N-1) h (i+1)) 8 := by
    simpa only [Nat.reduceSub] using bounded.2
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have supplied : Balance (actualState (N-1) h k) 8 := by
        simpa only [equal] using nextBalance
      have actualEquation := supplied.2.2.2
      have centerEquation := hCenter.2.2.2
      omega
    · omega
  have reflectedBound := balance.2.2.1
  change carry h ((N-1)-i)≤1 at reflectedBound
  have choices : h i=8 ∨ h i=17 := by
    have equation := bounded.1
    omega
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have ports := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap nextHDomain
  exact ⟨before,high,balance,nextBefore,sixteen.1,sixteen.2.1,
    sixteen.2.2.1,sixteen.2.2.2.1,sixteen.2.2.2.2.1,
    sixteen.2.2.2.2.2,nextBalance,choices,bounded.1,
    cell,ports.1,ports.2,nextCell⟩


def HighEightExitAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  (g (i+1)=9 ∧ f (i+1)=0 ∧ e (i+1)=5 ∧ d (i+1)=11 ∧
    (actualState N f (i+1)).high=0 ∧
    HighZeroTail (actualState N g (i+2)) (actualState N f (i+2))
      (actualState (N+1) e (i+2)) ∧
    Balance (actualState (N-1) h (i+2)) 1 ∧
    h (i+1)+8=9+9*carry h ((N-1)-(i+1)) ∧
    (h (i+1)=1 ∨ h (i+1)=10)) ∨
  (g (i+1)=14 ∧ f (i+1)=9 ∧ e (i+1)=5 ∧ d (i+1)=11 ∧
    (actualState N f (i+1)).high=1 ∧
    LowNine (actualState N g (i+2)) (actualState N f (i+2))
      (actualState (N+1) e (i+2)) ∧
    Balance (actualState (N-1) h (i+2)) 6 ∧
    h (i+1)+8=14+9*carry h ((N-1)-(i+1)) ∧
    (h (i+1)=6 ∨ h (i+1)=15))

def HighEightNextAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  HighEightAdvanceAt N k i q h g f e d ∧
  i+2<k ∧ HighEightExitAt N i h g f e d ∧
  PCarryCellAt (N-1) (i+1) q h ∧ q (i+1)≠9 ∧
  carry q (i+2)=carry q ((N-1)-(i+1)) ∧
  PCarryCellAt (N-1) (i+2) q h ∧
  (g (i+1)=14 → LowSixAdvanceAt N k (i+2) q h g f e d)

theorem actual_high_eight_next
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (high : HighSeven (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 8) :
    HighEightNextAt N k i q h g f e d := by
  have advanced := actual_high_eight_advance N k i q h g f e d
    rows center pAd pEnd pMap before high balance
  have whole := advanced
  obtain ⟨_before,_high,_balance,nextBefore,_g16,_f14,_e10,_d0,
    _fHigh,tail,nextBalance,_choices,_column,_cell,_nonNine,
    _cross,nextCell⟩ := advanced
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have nextDomain : i+1<N-1 := by omega
  have nextIndex : (i+1)+1=i+2 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N (i+1) h g f e d rows nextDomain
  have alternatives := sixteen_tail_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary (i+1) (by omega))
  have reflectedBound := nextBalance.2.2.1
  change carry h ((N-1)-(i+1))≤1 at reflectedBound
  have after : HighEightExitAt N i h g f e d := by
    rcases alternatives with nine | fourteen
    · obtain ⟨g9,f0,e5,d11,fHigh,returned⟩ := nine
      have bounded := actual_bounded_h_column N (i+1) 8 9 h g f e d
        rows nextDomain nextBalance g9 (by decide) (by decide)
      left
      refine ⟨g9,f0,e5,d11,fHigh,?_,?_,bounded.1,?_⟩
      · simpa only [nextIndex] using returned
      · simpa only [nextIndex,Nat.reduceSub] using bounded.2
      · have equation := bounded.1
        omega
    · obtain ⟨g14,f9,e5,d11,fHigh,returned⟩ := fourteen
      have bounded := actual_bounded_h_column N (i+1) 8 14 h g f e d
        rows nextDomain nextBalance g14 (by decide) (by decide)
      right
      refine ⟨g14,f9,e5,d11,fHigh,?_,?_,bounded.1,?_⟩
      · simpa only [nextIndex] using returned
      · simpa only [nextIndex,Nat.reduceSub] using bounded.2
      · have equation := bounded.1
        omega
  have returnedBefore : i+2<k := by
    have weak : i+2≤k := by omega
    by_cases equal : i+2=k
    · rcases after with zero | low
      · obtain ⟨_g,_f,_e,_d,_fHigh,_tail,atBalance,_equation,_values⟩ := zero
        have supplied : Balance (actualState (N-1) h k) 1 := by
          simpa only [equal] using atBalance
        have actualEquation := supplied.2.2.2
        have centerEquation := hCenter.2.2.2
        omega
      · obtain ⟨_g,_f,_e,_d,_fHigh,_tail,atBalance,_equation,_values⟩ := low
        have supplied : Balance (actualState (N-1) h k) 6 := by
          simpa only [equal] using atBalance
        have actualEquation := supplied.2.2.2
        have centerEquation := hCenter.2.2.2
        omega
    · omega
  have nextChoices : h (i+1)=1 ∨ h (i+1)=10 ∨
      h (i+1)=6 ∨ h (i+1)=15 := by
    rcases after with zero | low
    · obtain ⟨_g,_f,_e,_d,_fHigh,_tail,_balance,_equation,values⟩ := zero
      omega
    · obtain ⟨_g,_f,_e,_d,_fHigh,_tail,_balance,_equation,values⟩ := low
      omega
  have nextPorts := off_neutral_p_carries (N-1) (i+1) q h nextCell
    (by omega) (by omega) (by omega)
  have nextCross : carry q (i+2)=carry q ((N-1)-(i+1)) := by
    simpa only [nextIndex] using nextPorts.2
  have afterCell := actual_p_carry_cell (N-1) (i+2) q h
    pAd pEnd pMap (by omega)
  refine ⟨whole,returnedBefore,after,nextCell,nextPorts.1,nextCross,afterCell,?_⟩
  intro selectedLow
  have atLow : LowNine (actualState N g (i+2)) (actualState N f (i+2))
      (actualState (N+1) e (i+2)) ∧
      Balance (actualState (N-1) h (i+2)) 6 := by
    rcases after with zero | low
    · have impossible := zero.1
      omega
    · obtain ⟨_g,_f,_e,_d,_fHigh,low,balance,_equation,_values⟩ := low
      exact ⟨low,balance⟩
  exact actual_low_six_advance N k (i+2) q h g f e d
    rows center pAd pEnd pMap returnedBefore atLow.1 atLow.2

private theorem synchronized_append
    (W start stop : Nat) (q h : Nat → Nat)
    (given : SynchronizedCarryInterval W start stop q h)
    (current : PCarryCellAt W stop q h) (nonNine : q stop≠9)
    (cross : carry q (stop+1)=carry q (W-stop)) :
    SynchronizedCarryInterval W start (stop+1) q h := by
  intro v lower upper
  by_cases previous : v<stop
  · obtain ⟨cell,nonNeutral,same,recurrence⟩ := given v lower previous
    refine ⟨cell,nonNeutral,same,?_⟩
    intro nextRoom
    by_cases priorInterior : v+1<stop
    · exact recurrence priorInterior
    · have nextIndex : v+1=stop := by omega
      have afterIndex : v+2=stop+1 := by omega
      have nextCross : carry q (v+2)=carry q (W-(v+1)) := by
        simpa only [nextIndex,afterIndex] using cross
      obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
        _forward,_backward,equation,_ports⟩ := cell
      have reflectedIndex : W-1-v=W-(v+1) := by omega
      rw [reflectedIndex,←same,←nextCross] at equation
      omega
  · have sameIndex : v=stop := by omega
    subst v
    refine ⟨current,nonNine,cross,?_⟩
    intro impossible
    omega

def SixNineBothNextAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineLowNextAt N k start j q h g f e d ∧
  (g (j+1)=16 →
    HighEightNextAt N k (j+2) q h g f e d ∧
    SynchronizedCarryInterval (N-1) start (j+4) q h ∧
    (g (j+3)=14 → SynchronizedCarryInterval (N-1) start (j+5) q h))

theorem actual_six_nine_both_next
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : SixNineLowNextAt N k start j q h g f e d) :
    SixNineBothNextAt N k start j q h g f e d := by
  have whole := given
  refine ⟨whole,?_⟩
  intro selectedSeven
  obtain ⟨_uniform,before,_even,_phase,_g14,_f9,_e0,_d0,_hChoices,
    _column,_high,_balance,synchronized,_cell,arms⟩ := given.1
  have atHigh : HighSeven (actualState N g (j+2)) (actualState N f (j+2))
      (actualState (N+1) e (j+2)) ∧
      Balance (actualState (N-1) h (j+2)) 8 := by
    rcases arms with low | seven
    · have impossible := low.1
      omega
    · obtain ⟨_g,_f,_e,_d,tail,balance,_equation,_values⟩ := seven
      exact ⟨tail,balance⟩
  have advanced := actual_high_eight_next N k (j+2) q h g f e d
    rows center pAd pEnd pMap before atHigh.1 atHigh.2
  have retained := advanced
  obtain ⟨first,_returnedBefore,_exit,nextCell,nextNonNine,nextCross,
    _afterCell,nextLow⟩ := advanced
  obtain ⟨_before,_high,_balance,_nextBefore,_g16,_f14,_e10,_d0,
    _fHigh,_tail,_nextBalance,_choices,_equation,currentCell,
    currentNonNine,currentCross,_nextCell⟩ := first
  have throughOne := synchronized_append (N-1) start (j+2) q h
    synchronized currentCell currentNonNine currentCross
  have oneIndex : (j+2)+1=j+3 := by omega
  have twoIndex : ((j+2)+1)+1=j+4 := by omega
  have twoPlus : (j+2)+2=j+4 := by omega
  have nextCrossExact : carry q (((j+2)+1)+1)=
      carry q ((N-1)-((j+2)+1)) := by
    have twice : ((j+2)+1)+1=(j+2)+2 := by omega
    simpa only [twice] using nextCross
  have throughTwo := synchronized_append (N-1) start ((j+2)+1) q h
    throughOne nextCell nextNonNine nextCrossExact
  have synchronizedNext : SynchronizedCarryInterval (N-1) start (j+4) q h := by
    simpa only [twoIndex] using throughTwo
  refine ⟨retained,synchronizedNext,?_⟩
  intro nextFourteen
  have lowGiven := nextLow (by simpa only [oneIndex] using nextFourteen)
  have atLow : LowSixAdvanceAt N k (j+4) q h g f e d := by
    simpa only [twoPlus] using lowGiven
  obtain ⟨_before,_tail,_balance,_nextBefore,_g9,_f9,_e0,_d0,
    _nextLow,_nextBalance,_choices,_column,lowCell,lowNonNine,
    lowCross,_nextCell⟩ := atLow
  have extended := synchronized_append (N-1) start (j+4) q h
    synchronizedNext lowCell lowNonNine lowCross
  have threeIndex : (j+4)+1=j+5 := by omega
  simpa only [threeIndex] using extended

def OriginalMixedRelativeHighEightAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedRelativeLowSixAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D ∧
    (G (r+1)=12 → G (r+3)=9 →
      ∃ j, SixNineBothNextAt (L-1) k (r+4) j q H G F E D))

theorem actual_mixed_relative_high_eight_next
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedRelativeHighEightAt t L m k d e f g h p := by
  have old := actual_mixed_relative_low_six_next t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have relative := old.2 r before tail balance
  refine ⟨relative.1,?_⟩
  intro twelve nine
  obtain ⟨j,continuation⟩ := relative.2 twelve nine
  refine ⟨j,?_⟩
  exact actual_six_nine_both_next (L-1) k (r+4) j
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center
    pAd pEnd pMap continuation

end Direct196Overflow.AZeroMixedHighEightNext
