import P196.Direct196Overflow.AZeroMixedEscapeReentry
import P196.Direct196Overflow.AZeroActualDualTrap
import P196.Direct196Overflow.AZeroTwelveHighTransfer

/-!
Consume the SAME A21 exits on their original rows. The Inlet/H1 arm returns
to the existing finite core; the actual low trap removes only its G0 arm.
All future neutral p9 aliases and the original true center are retained.
Source only, uncompiled. No global A exclusion or new first-high premise.
-/
namespace Direct196Overflow.AZeroMixedReturnAlias

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedBoundaryReturns
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedRelativeNine
open Direct196Overflow.AZeroMixedLowSixNext
open Direct196Overflow.AZeroMixedHighEightNext
open Direct196Overflow.AZeroMixedOneThreeEscape

open Direct196Overflow.AZeroMixedEscapeReentry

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

private theorem next_fields (s u : State) (a : Nat)
    (ht : Transition s a u) :
    u.overflow = s.overflow ∧ u.low = (a+s.low)/10 := by
  exact ⟨by simpa only [nextState] using congrArg State.overflow ht.2.2.2.2,
    by simpa only [nextState] using congrArg State.low ht.2.2.2.2⟩

private theorem growing_delay (s u : State) (a : Nat)
    (ht : Transition s a u) (hg : s.overflow = 1) :
    u.delay.toNat = (a+u.high)%10 := by
  have hd := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hd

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

private theorem actual_neutral_alias
    (W i : Nat) (q h : Nat → Nat)
    (cell : PCarryCellAt W i q h) (nine : q i=9) :
    ActualNeutralAliasAt W i q h := by
  have retained := cell
  obtain ⟨_room,_cap,ordinary,outgoing,reflected,inner,forward,backward,
    equation,_ports⟩ := cell
  refine ⟨retained,nine,?_,?_,?_,?_⟩
  all_goals omega

private theorem non_nine_cross
    (W i : Nat) (q h : Nat → Nat)
    (cell : PCarryCellAt W i q h) (nonNine : q i≠9) :
    carry q (i+1)=carry q (W-i) := by
  obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
    _forward,_backward,_equation,ports⟩ := cell
  rcases ports with same | alias
  · exact same
  · exact False.elim (nonNine alias.2.1)

private theorem balance_output_lower (h h' : State) (a B y : Nat)
    (balance : Balance h B) (emission : emit h a h'.high=y) :
    B≤y+1 := by
  obtain ⟨ho,hl,hh,equation⟩ := balance
  have output : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  omega

private theorem minimum_output_low_trap
    (h h' g' : State) (a B : Nat)
    (ht : Transition h a h') (balance : Balance h B)
    (emission : emit h a h'.high+1=B) (gHigh : g'.high=0) :
    a=9 ∧ h.low=1 ∧ h.high=0 ∧ AZeroAbsorbingLow.LowTrapped h' g' := by
  obtain ⟨ho,hl,hh,hb⟩ := balance
  have cap := ht.1
  have bit := ht.2.2.1
  have quotient := ht.2.2.2.1
  have equation : (a+h.low)%10+h.delay.toNat+1=B := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  have values : a=9 ∧ h.low=1 ∧ h.high=0 ∧ h'.high=0 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨values.1,values.2.1,values.2.2.1,?_,?_,?_,?_,gHigh⟩
  all_goals omega

def InletOneReturnAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  Inlet (actualState N g i) (actualState N f i)
    (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 1 ∧
  i+1<k ∧ g i=4 ∧ f i=9 ∧ e i=5 ∧ d i=11 ∧
  (actualState N f i).high=1 ∧
  NineTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 3 ∧
  h i+1=4+9*carry h ((N-1)-i) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

theorem actual_inlet_one_return
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (inlet : Inlet (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 1) :
    InletOneReturnAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  have nextDomain : i+1<N-1 := by omega
  have nextRoom : 2*(i+1)≤N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  obtain ⟨eFive,dEleven,alternatives⟩ := inlet_step
    _ _ _ _ _ _ _ _ _ _ inlet gt ft et gm fm em
    (rows.binary i (by omega))
  have selected : (actualState N f i).high=1 ∧ g i=4 ∧ f i=9 ∧
      NineTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases alternatives with zero | four
    · obtain ⟨_fLow,gZero,_fZero,nextZero⟩ := zero
      have nextGHigh := nextZero.1.2.2
      obtain ⟨_hNine,_hLow,_hHigh,trap⟩ :=
        minimum_output_low_trap _ _ _ (h i) 1 ht balance (by omega) nextGHigh
      exact False.elim ((AZeroActualDualTrap.physical_successor_avoids_low_trap
        h g (N-1) N (i+1) rows.hAd rows.gAd (by omega) nextRoom
        (fun v hv => rows.hMap v (by omega))) trap)
    · exact four
  obtain ⟨fRef,gFour,fNine,nextTail⟩ := selected
  have bounded := actual_bounded_h_column N i 1 4 h g f e d
    rows domain balance gFour (by omega) (by omega)
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have supplied : Balance (actualState (N-1) h k) 3 := by
        simpa only [equal] using bounded.2
      have first := supplied.2.2.2
      have second := hCenter.2.2.2
      omega
    · omega
  have reflected := balance.2.2.1
  change carry h ((N-1)-i)≤1 at reflected
  have equation := bounded.1
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have regular := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap nextDomain
  exact ⟨inlet,balance,nextBefore,gFour,fNine,eFive,dEleven,fRef,
    nextTail,bounded.2,equation,cell,regular.1,regular.2,nextCell⟩

def ReentrantCoreAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  ExtendedRelativeCoreAt N i h g f e ∨
    (Inlet (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 1)

def ReentrantExitAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  (NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 7) ∨
  (SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 3)

def ReentrantStepAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  ReentrantCoreAt N i h g f e ∧ i+1<k ∧
  (ReentrantCoreAt N (i+1) h g f e ∨ ReentrantExitAt N (i+1) h g f e) ∧
  (ExtendedRelativeStepAt N k i q h g f e d ∨
    InletOneReturnAt N k i q h g f e d) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

theorem actual_reentrant_step
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ReentrantCoreAt N i h g f e) :
    ReentrantStepAt N k i q h g f e d := by
  have retained := given
  rcases given with original | inlet
  · have step := actual_extended_relative_step N k i q h g f e d
      rows center pAd pEnd pMap before original
    have old := step
    obtain ⟨_core,nextBefore,next,_evidence,cell,nonNine,cross,nextCell⟩ := step
    refine ⟨retained,nextBefore,?_,Or.inl old,cell,nonNine,cross,nextCell⟩
    rcases next with core | escape
    · exact Or.inl (Or.inl core)
    · rcases escape with nine | one | six
      · exact Or.inr (Or.inl nine)
      · exact Or.inl (Or.inr one)
      · exact Or.inr (Or.inr six)
  · have returned := actual_inlet_one_return N k i q h g f e d
      rows center pAd pEnd pMap before inlet.1 inlet.2
    have old := returned
    obtain ⟨_inlet,_balance,nextBefore,_gFour,_fNine,_eFive,_dEleven,_fRef,
      nextTail,nextBalance,_equation,cell,nonNine,cross,nextCell⟩ := returned
    have advance : EscapeAdvancePorts N (i+1) 3 g f e :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨nextTail,Or.inl rfl⟩)))
    have core : ReentrantCoreAt N (i+1) h g f e :=
      Or.inl (Or.inr ⟨3,advance,nextBalance⟩)
    exact ⟨retained,nextBefore,Or.inl core,Or.inr old,
      cell,nonNine,cross,nextCell⟩

def ReentrantPathAt
    (N k start stop : Nat) (q h g f e d : Nat → Nat) : Prop :=
  start<stop ∧ stop<k ∧ ReentrantExitAt N stop h g f e ∧
  (∀ v, start≤v → v<stop → ReentrantStepAt N k v q h g f e d) ∧
  PCarryCellAt (N-1) stop q h

def BoundedReentrantExitAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ ReentrantCoreAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ∃ stop, ReentrantPathAt N k i stop q h g f e d ∧
    SynchronizedCarryInterval (N-1) start stop q h

theorem actual_reentrant_core_exit
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ReentrantCoreAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    BoundedReentrantExitAt N k start i q h g f e d := by
  refine ⟨before,given,history,?_⟩
  have aux : ∀ fuel u, k-u=fuel → u<k →
      ReentrantCoreAt N u h g f e →
      SynchronizedCarryInterval (N-1) start u q h →
      ∃ stop, ReentrantPathAt N k u stop q h g f e d ∧
        SynchronizedCarryInterval (N-1) start stop q h := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro u distance currentBefore current history
      have step := actual_reentrant_step N k u q h g f e d
        rows center pAd pEnd pMap currentBefore current
      have retained := step
      obtain ⟨_core,nextBefore,next,_evidence,cell,nonNine,cross,nextCell⟩ := step
      have nextHistory := synchronized_append (N-1) start u q h
        history cell nonNine cross
      rcases next with core | escape
      · have decrease : k-(u+1)<fuel := by omega
        obtain ⟨stop,path,synchronized⟩ :=
          ih (k-(u+1)) decrease (u+1) rfl nextBefore core nextHistory
        obtain ⟨strict,upper,atEscape,pathCells,endpoint⟩ := path
        refine ⟨stop,⟨by omega,upper,atEscape,?_,endpoint⟩,synchronized⟩
        intro v lower later
        by_cases atStart : v=u
        · subst v
          exact retained
        · exact pathCells v (by omega) later
      · refine ⟨u+1,⟨by omega,nextBefore,escape,?_,nextCell⟩,nextHistory⟩
        intro v lower later
        have same : v=u := by omega
        subst v
        exact retained
  exact aux (k-i) i rfl before given history

/- The uniform H7 exit and the exact neutral-alias attachment are pending. -/
end Direct196Overflow.AZeroMixedReturnAlias
