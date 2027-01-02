import P196.Direct196Overflow.AZeroMixedRelativeNine
import P196.Direct196Overflow.AZeroLowNineTransfer

/-!
The SAME LowNine/H6 return at j+2 has only the next G9 cell.
G4 contradicts the actual H delay; G6 gives SixExit/H0 at the actual
following cell, whose G lower bound contradicts that H map.
The true H-center balance supplies strict room at the next position.
Both centers and every other A17 branch remain. Source only; uncompiled.
-/
namespace Direct196Overflow.AZeroMixedLowSixNext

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

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
  omega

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

def LowSixAdvanceAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧
  LowNine (actualState N g i) (actualState N f i)
    (actualState (N+1) e i) ∧
  Balance (actualState (N-1) h i) 6 ∧
  i+1<k ∧ g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
  LowNine (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 3 ∧
  (h i=3 ∨ h i=12) ∧
  h i+6=9+9*carry h ((N-1)-i) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

theorem actual_low_six_advance
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (low : LowNine (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 6) :
    LowSixAdvanceAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have minimum : 5≤g i := by
    have emission : (h i+(actualState (N-1) h i).low)%10+
        (actualState (N-1) h i).delay.toNat=g i := by
      simpa only [emit,balance.1,Nat.one_ne_zero,if_false] using hm
    have lowBound := balance.2.1
    have actualBalance := balance.2.2.2
    omega
  have alternatives := low_nine_step _ _ _ _ _ _ _ _ _ _ low
    gt ft et gm fm em (rows.binary i (by omega))
  have nine : g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
      LowNine (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases alternatives with nine | four | six
    · exact nine
    · have impossible := four.1
      omega
    · have zeroBalance : Balance (actualState (N-1) h (i+1)) 0 := by
        have nextBalance := balance_step _ _ (h i) 6 6 ht balance
          (hm.trans six.1) (by decide) (by decide)
        simpa only [Nat.sub_self] using nextBalance
      have nextHDomain : i+1<N-1 := by omega
      have nextGDomain : i+1<N := by omega
      have nextFDomain : i+1<N := by omega
      have nextEDomain : i+1<N+1 := by omega
      have nextH := actual_transition_full (N-1) h rows.hAd (i+1) nextHDomain
      have nextHMap := (actual_emit_full (N-1) h rows.hAd
        (i+1) nextHDomain).trans (rows.hMap (i+1) nextGDomain)
      have maximum := balance_output_upper _ _ (h (i+1)) 0 (g (i+1))
        nextH zeroBalance nextHMap
      have nextG := actual_transition_full N g rows.gAd (i+1) nextGDomain
      have nextF := actual_transition_full N f rows.fAd (i+1) nextFDomain
      have nextE := actual_transition_full (N+1) e rows.eAd (i+1) nextEDomain
      have nextGMap := (actual_emit_full N g rows.gAd
        (i+1) nextGDomain).trans (rows.gMap (i+1) nextGDomain)
      have nextFMap := (actual_emit_full N f rows.fAd
        (i+1) nextFDomain).trans (rows.fMap (i+1) nextEDomain)
      have nextEMap := (actual_emit_full (N+1) e rows.eAd
        (i+1) nextEDomain).trans (rows.eMap (i+1) nextEDomain)
      have impossible := six_exit_step _ _ _ _ _ _ _ _ _ _ six.2.2.2.2
        nextG nextF nextE nextGMap nextFMap nextEMap
        (rows.binary (i+1) nextEDomain)
      rcases impossible with twelve | seventeen
      · have value := twelve.1
        omega
      · have value := seventeen.1
        omega
  have bounded := actual_bounded_h_column N i 6 9 h g f e d rows
    domain balance nine.1 (by decide) (by decide)
  have nextBalance : Balance (actualState (N-1) h (i+1)) 3 := by
    simpa only [Nat.reduceSub] using bounded.2
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have supplied : Balance (actualState (N-1) h k) 3 := by
        simpa only [equal] using nextBalance
      have actualEquation := supplied.2.2.2
      have centerEquation := hCenter.2.2.2
      omega
    · omega
  have reflectedBound := balance.2.2.1
  change carry h ((N-1)-i)≤1 at reflectedBound
  have choices : h i=3 ∨ h i=12 := by
    have equation := bounded.1
    omega
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have ports := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap (by omega)
  exact ⟨before,low,balance,nextBefore,nine.1,nine.2.1,nine.2.2.1,
    nine.2.2.2.1,nine.2.2.2.2,nextBalance,choices,bounded.1,
    cell,ports.1,ports.2,nextCell⟩

def SixNineLowNextAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineContinuationAt N k start j q h g f e d ∧
  (g (j+1)=14 →
    LowSixAdvanceAt N k (j+2) q h g f e d ∧
    SynchronizedCarryInterval (N-1) start (j+3) q h)

theorem actual_six_nine_low_next
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : SixNineContinuationAt N k start j q h g f e d) :
    SixNineLowNextAt N k start j q h g f e d := by
  have whole := given
  refine ⟨whole,?_⟩
  intro selectedLow
  obtain ⟨_uniform,before,_even,_phase,_g14,_f9,_e0,_d0,_hChoices,
    _column,_high,_balance,synchronized,_cell,arms⟩ := given
  have atLow : LowNine (actualState N g (j+2)) (actualState N f (j+2))
      (actualState (N+1) e (j+2)) ∧
      Balance (actualState (N-1) h (j+2)) 6 := by
    rcases arms with low | seven
    · obtain ⟨_g,_f,_e,_d,tail,balance,_equation,_values⟩ := low
      exact ⟨tail,balance⟩
    · have impossible := seven.1
      omega
  have advanced := actual_low_six_advance N k (j+2) q h g f e d
    rows center pAd pEnd pMap before atLow.1 atLow.2
  refine ⟨advanced,?_⟩
  obtain ⟨_before,_tail,_balance,_nextBefore,_g9,_f9,_e0,_d0,
    _nextLow,_nextBalance,_choices,_column,currentCell,currentNonNine,
    currentCross,_nextCell⟩ := advanced
  intro v lower upper
  by_cases previous : v<j+2
  · obtain ⟨cell,nonNine,cross,recurrence⟩ := synchronized v lower previous
    refine ⟨cell,nonNine,cross,?_⟩
    intro nextRoom
    by_cases priorInterior : v+1<j+2
    · exact recurrence priorInterior
    · have nextIndex : v+1=j+2 := by omega
      have afterIndex : v+2=(j+2)+1 := by omega
      have nextCross : carry q (v+2)=carry q ((N-1)-(v+1)) := by
        simpa only [nextIndex,afterIndex] using currentCross
      obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
        _forward,_backward,equation,_ports⟩ := cell
      have reflectedIndex : (N-1)-1-v=(N-1)-(v+1) := by omega
      rw [reflectedIndex,←cross,←nextCross] at equation
      omega
  · have sameIndex : v=j+2 := by omega
    subst v
    refine ⟨currentCell,currentNonNine,currentCross,?_⟩
    intro impossible
    omega

def OriginalMixedRelativeLowSixAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedRelativeNineAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D ∧
    (G (r+1)=12 → G (r+3)=9 →
      ∃ j, SixNineLowNextAt (L-1) k (r+4) j q H G F E D))

theorem actual_mixed_relative_low_six_next
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedRelativeLowSixAt t L m k d e f g h p := by
  have old := actual_mixed_relative_nine t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have relative := old.2 r before tail balance
  refine ⟨relative,?_⟩
  intro twelve nine
  obtain ⟨j,continuation⟩ := (relative.2 twelve).2 nine
  refine ⟨j,?_⟩
  exact actual_six_nine_low_next (L-1) k (r+4) j
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center
    pAd pEnd pMap continuation

end Direct196Overflow.AZeroMixedLowSixNext
