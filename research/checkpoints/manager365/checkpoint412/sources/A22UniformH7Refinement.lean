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

def SeventeenUpperTail (g f e : State) : Prop :=
  Ports g 0 1 0 ∧ f.overflow=1 ∧ f.low=1 ∧ f.high≤1 ∧
    f.delay.toNat=4+f.high ∧ Ports e 0 0 1

def NegativeOneAt (h : State) : Prop :=
  Ports h 1 0 1 ∧ h.delay.toNat=0

theorem seventeen_upper_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : SeventeenUpperTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=2 ∧ b=5 ∧ c=10 ∧ d=0 ∧ f.high=0 ∧ TwoTail g' f' e') ∨
    (a=6 ∧ b=14 ∧ c=10 ∧ d=0 ∧ f.high=1 ∧ SixLowTail g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  have ga := gt.1
  have gb := gt.2.2.1
  have fa := ft.1
  have fb := ft.2.2.1
  have ea := et.1
  have eb := et.2.2.1
  have gq := gt.2.2.2.1
  have fq := ft.2.2.2.1
  have eq := et.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : (a+1)%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl] using gm
  have fe : (b+1)%10+(4+f.high)=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd] using fm
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have values : c=10 ∧ d=0 ∧ e'.high=0 ∧
      ((a=2 ∧ b=5 ∧ f.high=0 ∧ g'.high=0) ∨
       (a=6 ∧ b=14 ∧ f.high=1 ∧ g'.high=1)) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨eTen,dZero,eHigh,alternatives⟩ := values
  obtain ⟨gOver,gLow⟩ := next_fields g g' a gt
  obtain ⟨fOver,fLow⟩ := next_fields f f' b ft
  obtain ⟨eOver,eLow⟩ := next_fields e e' c et
  have fDelay := growing_delay f f' b ft fo
  rcases alternatives with two | six
  · have nextTail : TwoTail g' f' e' := by
      refine ⟨⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
      all_goals omega
    exact Or.inl ⟨two.1,two.2.1,eTen,dZero,two.2.2.1,nextTail⟩
  · have nextTail : SixLowTail g' f' e' := by
      refine ⟨⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
      all_goals omega
    exact Or.inr ⟨six.1,six.2.1,eTen,dZero,six.2.2.1,nextTail⟩

private theorem actual_two_tail_three_impossible
    (N k i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (before : i<k)
    (balance : Balance (actualState (N-1) h i) 3) :
    ¬ TwoTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) := by
  intro tail
  have width := center.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  have ga := gt.1
  have gb := gt.2.2.1
  have fa := ft.1
  have fb := ft.2.2.1
  have ea := et.1
  have eb := et.2.2.1
  have gq := gt.2.2.2.1
  have fq := ft.2.2.2.1
  have eq := et.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : (g i)%10+(g i+(actualState N g (i+1)).high)%10=f i := by
    simpa only [emit,go,if_pos rfl,gl,Nat.add_zero] using gm
  have fe : (f i)%10+(5+(actualState N f i).high)=e i := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : (e i+1)%10+(e i+(actualState (N+1) e (i+1)).high)%10=d i := by
    simpa only [emit,eo,if_pos rfl,el] using em
  have zero : g i=0 := by
    rcases rows.binary i (by omega) with dZero | dEleven <;> omega
  have lower := balance_output_lower _ _ (h i) 3 (g i) balance hm
  omega

def UpperSeventeenAdvanceAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SeventeenUpperTail (actualState N g i) (actualState N f i)
    (actualState (N+1) e i) ∧
  NegativeOneAt (actualState (N-1) h i) ∧
  i+1<k ∧ g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧ h i=16 ∧
  (actualState N f i).high=1 ∧
  SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 7 ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

theorem actual_upper_seventeen_advance
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (tail : SeventeenUpperTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (negative : NegativeOneAt (actualState (N-1) h i)) :
    UpperSeventeenAdvanceAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  have nextDomain : i+1<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have alternatives := seventeen_upper_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  have values : g i=2 ∨ g i=6 := by
    rcases alternatives with two | six
    · exact Or.inl two.1
    · exact Or.inr six.1
  have hOver := negative.1.1
  have hLow := negative.1.2.1
  have hHigh := negative.1.2.2
  have hDelay := negative.2
  have hCap := ht.1
  have hBit := ht.2.2.1
  have hQuotient := ht.2.2.2.1
  rw [hHigh] at hQuotient
  have hOutput : (h i)%10=g i := by
    simpa only [emit,hOver,Nat.one_ne_zero,if_false,hLow,hDelay,
      Nat.add_zero] using hm
  have hValue : h i=g i+10 := by omega
  obtain ⟨nextOver,nextLow⟩ := next_fields _ _ (h i) ht
  have nextDelay := growing_delay _ _ (h i) ht hOver
  have nextBalance : Balance (actualState (N-1) h (i+1)) (g i+1) := by
    refine ⟨?_,?_,hBit,?_⟩
    all_goals omega
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have supplied : Balance (actualState (N-1) h k) (g i+1) := by
        simpa only [equal] using nextBalance
      have first := supplied.2.2.2
      have second := hCenter.2.2.2
      omega
    · omega
  have selected : g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧
      (actualState N f i).high=1 ∧
      SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases alternatives with two | six
    · have twoBalance : Balance (actualState (N-1) h (i+1)) 3 := by
        simpa only [two.1] using nextBalance
      exact False.elim ((actual_two_tail_three_impossible N k (i+1)
        h g f e d rows center nextBefore twoBalance) two.2.2.2.2.2)
    · exact six
  obtain ⟨gSix,fFourteen,eTen,dZero,fRef,nextTail⟩ := selected
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have regular := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap nextDomain
  refine ⟨tail,negative,nextBefore,gSix,fFourteen,eTen,dZero,by omega,fRef,
    nextTail,?_,cell,regular.1,regular.2,nextCell⟩
  simpa only [gSix] using nextBalance

def FourteenSevenReturnAt
    (N k start v : Nat) (q h g f e d : Nat → Nat) : Prop :=
  g v=14 ∧ v+1<k ∧
  h v+7=14+9*carry h ((N-1)-v) ∧
  HighTail (actualState N g (v+1)) (actualState N f (v+1))
    (actualState (N+1) e (v+1)) ∧
  Balance (actualState (N-1) h (v+1)) 7 ∧
  PCarryCellAt (N-1) v q h ∧ q v≠9 ∧
  carry q (v+1)=carry q ((N-1)-v) ∧
  PCarryCellAt (N-1) (v+1) q h ∧
  SynchronizedCarryInterval (N-1) start (v+1) q h

def SeventeenSevenReturnAt
    (N k start v : Nat) (q h g f e d : Nat → Nat) : Prop :=
  g v=17 ∧ v+1<k ∧ v+2<k ∧ NineUpperExceptionAt N v h ∧
  UpperSeventeenAdvanceAt N k (v+1) q h g f e d ∧
  PCarryCellAt (N-1) v q h ∧
  (SynchronizedCarryInterval (N-1) start (v+2) q h ↔ q v≠9) ∧
  ((q v≠9 ∧ carry q (v+1)=carry q ((N-1)-v)) ∨
    (ActualNeutralAliasAt (N-1) v q h ∧
      ¬ SynchronizedCarryInterval (N-1) start (v+1) q h))

def NineSevenRefinedAt
    (N k start v : Nat) (q h g f e d : Nat → Nat) : Prop :=
  UniformRelativeNineAt N start v 7 q h g f e d ∧
  v<k ∧ relativeNinePhase 7 (v-start)=7 ∧
  (FourteenSevenReturnAt N k start v q h g f e d ∨
    SeventeenSevenReturnAt N k start v q h g f e d)

theorem actual_nine_seven_refined
    (N k start v : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ u, u<N-1 → nextColumns q (N-1) u=h u)
    (given : UniformRelativeNineAt N start v 7 q h g f e d) :
    NineSevenRefinedAt N k start v q h g f e d := by
  have retained := given
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  obtain ⟨_lower,_upper,startLe,room,_run,_tail,balance,_nonNine,
    outputBound,cell,history,exit⟩ := given
  have phaseOptions := (relative_nine_phase_properties 7 (v-start)
    (by decide) (by decide)).2.2.1
  have outputs : g v=14 ∨ g v=17 := by
    rcases exit with fourteen | seventeen
    · exact Or.inl fourteen.1
    · exact Or.inr seventeen.1
  have phase : relativeNinePhase 7 (v-start)=7 := by omega
  have hSeven : Balance (actualState (N-1) h v) 7 := by
    simpa only [phase] using balance
  have before : v<k := by
    have weak : v≤k := by omega
    by_cases equal : v=k
    · have supplied : Balance (actualState (N-1) h k) 7 := by
        simpa only [equal] using hSeven
      have first := supplied.2.2.2
      have second := hCenter.2.2.2
      omega
    · omega
  have domain : v<N-1 := by omega
  have nextDomain : v+1<N-1 := by omega
  refine ⟨retained,before,phase,?_⟩
  rcases exit with fourteen | seventeen
  · obtain ⟨gFourteen,_fNine,_eZero,_dZero,nextTail,_oldH⟩ := fourteen
    have bounded := actual_bounded_h_column N v 7 14 h g f e d
      rows domain hSeven gFourteen (by omega) (by omega)
    have nextBefore : v+1<k := by
      have weak : v+1≤k := by omega
      by_cases equal : v+1=k
      · have supplied : Balance (actualState (N-1) h k) 7 := by
          simpa only [equal] using bounded.2
        have first := supplied.2.2.2
        have second := hCenter.2.2.2
        omega
      · omega
    have reflected := hSeven.2.2.1
    change carry h ((N-1)-v)≤1 at reflected
    have equation := bounded.1
    have regular := off_neutral_p_carries (N-1) v q h cell
      (by omega) (by omega) (by omega)
    have nextCell := actual_p_carry_cell (N-1) (v+1) q h
      pAd pEnd pMap nextDomain
    have nextHistory := synchronized_append (N-1) start v q h
      history cell regular.1 regular.2
    exact Or.inl ⟨gFourteen,nextBefore,equation,nextTail,bounded.2,
      cell,regular.1,regular.2,nextCell,nextHistory⟩
  · obtain ⟨gSeventeen,_fFourteen,_eFive,_dEleven,gPorts,fOver,fLow,fHigh,
      fDelay,ePorts,oldH⟩ := seventeen
    have exception : NineUpperExceptionAt N v h := by
      rcases oldH with seven | eight
      · exact seven.2
      · omega
    have negative : NegativeOneAt (actualState (N-1) h (v+1)) :=
      ⟨exception.2.2.1,exception.2.2.2⟩
    have nextBefore : v+1<k := by
      have weak : v+1≤k := by omega
      by_cases equal : v+1=k
      · have atCenter : NegativeOneAt (actualState (N-1) h k) := by
          simpa only [equal] using negative
        have low := atCenter.1.2.1
        have high := atCenter.1.2.2
        have delay := atCenter.2
        have centerEquation := hCenter.2.2.2
        omega
      · omega
    have nextTail : SeventeenUpperTail
        (actualState N g (v+1)) (actualState N f (v+1))
        (actualState (N+1) e (v+1)) :=
      ⟨gPorts,fOver,fLow,fHigh,fDelay,ePorts⟩
    have advance := actual_upper_seventeen_advance N k (v+1) q h g f e d
      rows center pAd pEnd pMap nextBefore nextTail negative
    have preserved := advance
    obtain ⟨_tail,_negative,afterBefore,_gSix,_fFourteen,_eTen,_dZero,_hSixteen,
      _fRef,_sixLow,_hSeven,nextCell,nextNonNine,nextCross,_lastCell⟩ := advance
    have secondBefore : v+2<k := by omega
    have synchronizedIff :
        SynchronizedCarryInterval (N-1) start (v+2) q h ↔ q v≠9 := by
      constructor
      · intro synchronized
        exact (synchronized v startLe (by omega)).2.1
      · intro nonNine
        have cross := non_nine_cross (N-1) v q h cell nonNine
        have one := synchronized_append (N-1) start v q h history cell nonNine cross
        have two := synchronized_append (N-1) start (v+1) q h
          one nextCell nextNonNine nextCross
        simpa only [show (v+1)+1=v+2 by omega] using two
    have alternatives :
        (q v≠9 ∧ carry q (v+1)=carry q ((N-1)-v)) ∨
        (ActualNeutralAliasAt (N-1) v q h ∧
          ¬ SynchronizedCarryInterval (N-1) start (v+1) q h) := by
      by_cases nine : q v=9
      · have alias := actual_neutral_alias (N-1) v q h cell nine
        refine Or.inr ⟨alias,?_⟩
        intro synchronized
        exact (synchronized v startLe (by omega)).2.1 nine
      · exact Or.inl ⟨nine,non_nine_cross (N-1) v q h cell nine⟩
    exact Or.inr ⟨gSeventeen,nextBefore,secondBefore,exception,preserved,
      cell,synchronizedIff,alternatives⟩

private theorem synchronized_splice
    (W start middle stop : Nat) (q h : Nat → Nat)
    (earlierHistory : SynchronizedCarryInterval W start middle q h)
    (laterHistory : SynchronizedCarryInterval W middle stop q h) :
    SynchronizedCarryInterval W start stop q h := by
  intro i lower upper
  by_cases earlier : i<middle
  · obtain ⟨cell,nonNine,cross,recurrence⟩ := earlierHistory i lower earlier
    refine ⟨cell,nonNine,cross,?_⟩
    intro nextRoom
    by_cases interior : i+1<middle
    · exact recurrence interior
    · have atSeam : i+1=middle := by omega
      have afterSeam : i+2=middle+1 := by omega
      have nextCross := (laterHistory middle (by omega) (by omega)).2.2.1
      have aligned : carry q (i+2)=carry q (W-(i+1)) := by
        simpa only [atSeam,afterSeam] using nextCross
      obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
        _forward,_backward,equation,_ports⟩ := cell
      have reflectedIndex : W-1-i=W-(i+1) := by omega
      rw [reflectedIndex,←cross,←aligned] at equation
      omega
  · exact laterHistory i (by omega) upper

theorem high_tail_not_interior
    (N i : Nat) (h g f e : Nat → Nat)
    (tail : HighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i)) :
    ¬ InteriorReturnControl N i h g f e := by
  intro control
  have gLow := tail.1.2.1
  have gHigh := tail.1.2.2
  have fLow := tail.2.1.2.1
  rcases control with nine | seven | zero | low
  · have incompatible := nine.1.1.2.1
    omega
  · have incompatible := seven.1.1.2.1
    omega
  · have incompatible := zero.1.2.2.1
    omega
  · have incompatible := low.1.1.2.2
    omega

theorem six_low_not_interior
    (N i : Nat) (h g f e : Nat → Nat)
    (tail : SixLowTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i)) :
    ¬ InteriorReturnControl N i h g f e := by
  intro control
  have gLow := tail.1.2.1
  have gHigh := tail.1.2.2
  have fDelay := tail.2.2.2.2.1
  rcases control with nine | seven | zero | low
  · have incompatible := nine.1.2.2.1
    omega
  · have incompatible := seven.1.1.2.2
    omega
  · have incompatible := zero.1.1.2.1
    omega
  · have incompatible := low.1.1.2.1
    omega

def NineSevenHistoryAt
    (N k start i v : Nat) (q h g f e d : Nat → Nat) : Prop :=
  NineSevenRefinedAt N k i v q h g f e d ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ((FourteenSevenReturnAt N k i v q h g f e d ∧
      SynchronizedCarryInterval (N-1) start (v+1) q h ∧
      ¬ InteriorReturnControl N (v+1) h g f e) ∨
   (SeventeenSevenReturnAt N k i v q h g f e d ∧
      (q v≠9 → SynchronizedCarryInterval (N-1) start (v+2) q h) ∧
      ¬ InteriorReturnControl N (v+2) h g f e))

theorem actual_nine_seven_history
    (N k start i v : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ u, u<N-1 → nextColumns q (N-1) u=h u)
    (given : UniformRelativeNineAt N i v 7 q h g f e d)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    NineSevenHistoryAt N k start i v q h g f e d := by
  have refined := actual_nine_seven_refined N k i v q h g f e d
    rows center pAd pEnd pMap given
  have retained := refined
  obtain ⟨_given,_before,_phase,alternatives⟩ := refined
  refine ⟨retained,history,?_⟩
  rcases alternatives with fourteen | seventeen
  · have preserved := fourteen
    obtain ⟨_gFourteen,_nextBefore,_equation,tail,_balance,
      _cell,_nonNine,_cross,_nextCell,localHistory⟩ := fourteen
    exact Or.inl ⟨preserved,synchronized_splice (N-1) start i (v+1)
      q h history localHistory,high_tail_not_interior N (v+1) h g f e tail⟩
  · have preserved := seventeen
    obtain ⟨_gSeventeen,_nextBefore,_afterBefore,_exception,
      advance,_cell,iffExact,_aliases⟩ := seventeen
    obtain ⟨_upperTail,_negative,_lastBefore,_gSix,_fFourteen,_eTen,_dZero,
      _hSixteen,_fRef,tail,_balance,_nextCell,_nonNine,_cross,_lastCell⟩ := advance
    have notInterior : ¬ InteriorReturnControl N (v+2) h g f e := by
      have supplied := six_low_not_interior N ((v+1)+1) h g f e tail
      simpa only [show (v+1)+1=v+2 by omega] using supplied
    refine Or.inr ⟨preserved,?_,notInterior⟩
    intro nonNine
    exact synchronized_splice (N-1) start i (v+2) q h history (iffExact.mpr nonNine)

def SixThreeSynchronizationAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixThreeHistoryAt N k start i q h g f e d ∧
  (SynchronizedCarryInterval (N-1) i (i+2) q h ↔
    q i≠9 ∧ q (i+1)≠9) ∧
  ((q i≠9 ∧ q (i+1)≠9) →
    SynchronizedCarryInterval (N-1) start (i+2) q h) ∧
  (ActualNeutralAliasAt (N-1) i q h →
    ¬ SynchronizedCarryInterval (N-1) i (i+2) q h) ∧
  (ActualNeutralAliasAt (N-1) (i+1) q h →
    ¬ SynchronizedCarryInterval (N-1) i (i+2) q h)

theorem actual_six_three_synchronization
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (given : SixThreeHistoryAt N k start i q h g f e d) :
    SixThreeSynchronizationAt N k start i q h g f e d := by
  have history := given.1
  obtain ⟨_physical,_control,_reentry,cell,nextCell,_returnCell,_carryOptions⟩ :=
    given.2.1
  have iffExact : SynchronizedCarryInterval (N-1) i (i+2) q h ↔
      q i≠9 ∧ q (i+1)≠9 := by
    constructor
    · intro synchronized
      exact ⟨(synchronized i (by omega) (by omega)).2.1,
        (synchronized (i+1) (by omega) (by omega)).2.1⟩
    · intro regular
      have empty : SynchronizedCarryInterval (N-1) i i q h := by
        intro v lower upper
        omega
      have cross := non_nine_cross (N-1) i q h cell regular.1
      have nextCross := non_nine_cross (N-1) (i+1) q h nextCell regular.2
      have one := synchronized_append (N-1) i i q h empty cell regular.1 cross
      have two := synchronized_append (N-1) i (i+1) q h
        one nextCell regular.2 nextCross
      simpa only [show (i+1)+1=i+2 by omega] using two
  refine ⟨given,iffExact,?_,?_,?_⟩
  · intro regular
    have cross := non_nine_cross (N-1) i q h cell regular.1
    have nextCross := non_nine_cross (N-1) (i+1) q h nextCell regular.2
    have one := synchronized_append (N-1) start i q h
      history cell regular.1 cross
    have two := synchronized_append (N-1) start (i+1) q h
      one nextCell regular.2 nextCross
    simpa only [show (i+1)+1=i+2 by omega] using two
  · intro alias synchronized
    exact ((iffExact.mp synchronized).1) alias.2.1
  · intro alias synchronized
    exact ((iffExact.mp synchronized).2) alias.2.1

def TerminalReturnAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ ReentrantExitAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ((NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 7 ∧
      ∃ v, NineSevenHistoryAt N k start i v q h g f e d) ∨
   (SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 3 ∧
      SixThreeSynchronizationAt N k start i q h g f e d))

theorem actual_terminal_return
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ReentrantExitAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    TerminalReturnAt N k start i q h g f e d := by
  have width := center.1
  refine ⟨before,given,history,?_⟩
  rcases given with nine | six
  · obtain ⟨v,uniform⟩ := actual_uniform_relative_nine N i 7 q h g f e d
      rows pAd pEnd pMap (by omega) (by decide) (by decide) nine.1 nine.2
    exact Or.inl ⟨nine.1,nine.2,v,actual_nine_seven_history N k start i v
      q h g f e d rows center pAd pEnd pMap uniform history⟩
  · have supplied := actual_six_three_history N k start i q h g f e d
      rows center pAd pEnd pMap before six.1 six.2 history
    exact Or.inr ⟨six.1,six.2,actual_six_three_synchronization N k start i
      q h g f e d supplied⟩

def InletClosedReturnAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  ReducedExitConsumedAt N k start i q h g f e d ∧
  ∃ stop, i≤stop ∧
    (∀ v, i≤v → v<stop → ReentrantStepAt N k v q h g f e d) ∧
    TerminalReturnAt N k start stop q h g f e d

theorem actual_consumed_exit_return
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : ReducedExitConsumedAt N k start i q h g f e d) :
    InletClosedReturnAt N k start i q h g f e d := by
  have retained := given
  obtain ⟨before,_oldExit,history,_cell,alternatives⟩ := given
  refine ⟨retained,?_⟩
  rcases alternatives with nine | inlet | six
  · obtain ⟨tail,balance,v,uniform⟩ := nine
    refine ⟨i,by omega,?_,before,Or.inl ⟨tail,balance⟩,history,
      Or.inl ⟨tail,balance,v,?_⟩⟩
    · intro u lower upper
      omega
    · exact actual_nine_seven_history N k start i v q h g f e d
        rows center pAd pEnd pMap uniform history
  · have core : ReentrantCoreAt N i h g f e := Or.inr inlet
    obtain ⟨_before,_core,_history,stop,path,synchronized⟩ :=
      actual_reentrant_core_exit N k start i q h g f e d
        rows center pAd pEnd pMap before core history
    obtain ⟨strict,upper,atExit,pathCells,_endpoint⟩ := path
    exact ⟨stop,by omega,pathCells,actual_terminal_return N k start stop
      q h g f e d rows center pAd pEnd pMap upper atExit synchronized⟩
  · obtain ⟨tail,balance,supplied⟩ := six
    refine ⟨i,by omega,?_,before,Or.inr ⟨tail,balance⟩,history,
      Or.inr ⟨tail,balance,?_⟩⟩
    · intro u lower upper
      omega
    · exact actual_six_three_synchronization N k start i q h g f e d supplied

def A20ReturnAttachedAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  A20ExitContinuedAt N k start i q h g f e d ∧
  ∃ stop, i≤stop ∧
    (∀ v, i≤v → v<stop → ExtendedRelativeStepAt N k v q h g f e d) ∧
    InletClosedReturnAt N k start stop q h g f e d

theorem actual_a20_return_attached
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : A20ExitContinuedAt N k start i q h g f e d) :
    A20ReturnAttachedAt N k start i q h g f e d := by
  have retained := given
  obtain ⟨_before,_escape,_history,stop,lower,path,consumed⟩ := given
  exact ⟨retained,stop,lower,path,actual_consumed_exit_return N k start stop
    q h g f e d rows center pAd pEnd pMap consumed⟩

def BoundedReturnAttachedAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  BoundedExitContinuedAt N k start i q h g f e d ∧
  ∃ stop, RelativeEscapePathAt N k i stop q h g f e d ∧
    SynchronizedCarryInterval (N-1) start stop q h ∧
    A20ReturnAttachedAt N k start stop q h g f e d

theorem actual_bounded_return_attached
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : BoundedExitContinuedAt N k start i q h g f e d) :
    BoundedReturnAttachedAt N k start i q h g f e d := by
  have retained := given
  obtain ⟨_bounded,stop,path,history,continued⟩ := given
  exact ⟨retained,stop,path,history,actual_a20_return_attached N k start stop
    q h g f e d rows center pAd pEnd pMap continued⟩

def SixNineReturnAttachedAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineExitContinuedAt N k start j q h g f e d ∧
  (g (j+1)=16 →
    HighEightNextAt N k (j+2) q h g f e d ∧
    ((g (j+3)=9 ∧ BoundedReturnAttachedAt N k start (j+4) q h g f e d) ∨
      (g (j+3)=14 ∧ LowSixAdvanceAt N k (j+4) q h g f e d ∧
        BoundedReturnAttachedAt N k start (j+5) q h g f e d)))

theorem actual_six_nine_return_attached
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : SixNineExitContinuedAt N k start j q h g f e d) :
    SixNineReturnAttachedAt N k start j q h g f e d := by
  refine ⟨given,?_⟩
  intro selectedSeven
  obtain ⟨advanced,alternatives⟩ := given.2 selectedSeven
  refine ⟨advanced,?_⟩
  rcases alternatives with zero | low
  · exact Or.inl ⟨zero.1,actual_bounded_return_attached N k start (j+4)
      q h g f e d rows center pAd pEnd pMap zero.2⟩
  · exact Or.inr ⟨low.1,low.2.1,actual_bounded_return_attached N k start (j+5)
      q h g f e d rows center pAd pEnd pMap low.2.2⟩

def OriginalMixedReturnAliasAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedEscapeReentryAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D ∧
    (G (r+1)=12 → G (r+3)=9 →
      ∃ j, SixNineReturnAttachedAt (L-1) k (r+4) j q H G F E D))

theorem actual_mixed_return_alias
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedReturnAliasAt t L m k d e f g h p := by
  have old := actual_mixed_escape_reentry t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have relative := old.2 r before tail balance
  refine ⟨relative.1,?_⟩
  intro twelve nine
  obtain ⟨j,continued⟩ := relative.2 twelve nine
  refine ⟨j,?_⟩
  exact actual_six_nine_return_attached (L-1) k (r+4) j
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center
    pAd pEnd pMap continued

end Direct196Overflow.AZeroMixedReturnAlias
