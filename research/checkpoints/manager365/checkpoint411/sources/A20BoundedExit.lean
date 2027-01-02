import P196.Direct196Overflow.AZeroMixedHighEightNext
import P196.Direct196Overflow.AZeroHighZeroControl

/-!
Finite SAME-row transfer from the two actual A19 endpoints.
The six retained controls have H balances1/3/6/8. The original H-center
has balance5, so an actual transition cannot terminate there.
The three escaping interfaces remain TwelveHigh/H4, BridgeZero/H1
and SixExit/H3. No global A exclusion or new first-high event is claimed.
Source only; uncompiled.
-/
namespace Direct196Overflow.AZeroMixedOneThreeEscape

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedRelativeNine
open Direct196Overflow.AZeroMixedLowSixNext
open Direct196Overflow.AZeroMixedHighEightNext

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

def RelativeCorePorts
    (N i B : Nat) (g f e : Nat → Nat) : Prop :=
  (HighZeroTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ (B=1 ∨ B=8)) ∨
  (LowNine (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ (B=3 ∨ B=6)) ∨
  (HighSeven (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=8) ∨
  (SixteenTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=8)

def RelativeEscapePorts
    (N i B : Nat) (g f e : Nat → Nat) : Prop :=
  (TwelveHighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=4) ∨
  (BridgeZero (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=1) ∨
  (SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=3)

def RelativeCoreAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  ∃ B, RelativeCorePorts N i B g f e ∧
    Balance (actualState (N-1) h i) B

def RelativeEscapeAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  ∃ B, RelativeEscapePorts N i B g f e ∧
    Balance (actualState (N-1) h i) B

def RelativeCoreColumnAt (N i : Nat) (g f e d : Nat → Nat) : Prop :=
  (g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧ (actualState N f i).high=0) ∨
  (g i=12 ∧ f i=5 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=0) ∨
  (g i=16 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=1) ∨
  (g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧ (actualState N f i).high=1) ∨
  (g i=4 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧ (actualState N f i).high=1) ∨
  (g i=6 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=1) ∨
  (g i=16 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧ (actualState N f i).high=1) ∨
  (g i=9 ∧ f i=0 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=0) ∨
  (g i=14 ∧ f i=9 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=1)

def RelativeCoreStepAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  RelativeCoreAt N i h g f e ∧
  i+1<k ∧
  (RelativeCoreAt N (i+1) h g f e ∨
    RelativeEscapeAt N (i+1) h g f e) ∧
  RelativeCoreColumnAt N i g f e d ∧
  (∃ B, RelativeCorePorts N i B g f e ∧
    Balance (actualState (N-1) h i) B ∧
    B<g i ∧ g i<B+9 ∧ g i≠B+5 ∧
    h i+B=g i+9*carry h ((N-1)-i) ∧
    Balance (actualState (N-1) h (i+1)) (g i-B)) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

private theorem actual_core_transfer
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (B y : Nat)
    (ports : RelativeCorePorts N i B g f e)
    (balance : Balance (actualState (N-1) h i) B)
    (output : g i=y) (column : RelativeCoreColumnAt N i g f e d)
    (lower : B<y) (upper : y<B+9) (notCenter : y≠B+5)
    (nextPorts : RelativeCorePorts N (i+1) (y-B) g f e ∨
      RelativeEscapePorts N (i+1) (y-B) g f e) :
    RelativeCoreStepAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  have nextDomain : i+1<N-1 := by omega
  have bounded := actual_bounded_h_column N i B y h g f e d
    rows domain balance output (by omega) (by omega)
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have supplied : Balance (actualState (N-1) h k) (y-B) := by
        simpa only [equal] using bounded.2
      have actualEquation := supplied.2.2.2
      have centerEquation := hCenter.2.2.2
      omega
    · omega
  have next : RelativeCoreAt N (i+1) h g f e ∨
      RelativeEscapeAt N (i+1) h g f e := by
    rcases nextPorts with core | escape
    · exact Or.inl ⟨y-B,core,bounded.2⟩
    · exact Or.inr ⟨y-B,escape,bounded.2⟩
  have reflectedBound := balance.2.2.1
  change carry h ((N-1)-i)≤1 at reflectedBound
  have equation := bounded.1
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have carried := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap nextDomain
  refine ⟨⟨B,ports,balance⟩,nextBefore,next,column,
    ⟨B,ports,balance,?_,?_,?_,?_,?_⟩,
    cell,carried.1,carried.2,nextCell⟩
  · omega
  · omega
  · omega
  · omega
  · simpa only [output] using bounded.2

theorem actual_relative_core_step
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : RelativeCoreAt N i h g f e) :
    RelativeCoreStepAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,_hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have finish := actual_core_transfer N k i q h g f e d
    rows center pAd pEnd pMap before
  obtain ⟨B,ports,balance⟩ := given
  rcases ports with zero | low | high | sixteen
  · obtain ⟨tail,modes⟩ := zero
    have alternatives := high_zero_step _ _ _ _ _ _ _ _ _ _ tail
      gt ft et gm fm em (rows.binary i (by omega))
    rcases modes with one | eight
    · subst B
      have bound := balance_output_upper _ _ (h i) 1 (g i) ht balance hm
      rcases alternatives with nine | twelve | sixteen
      · obtain ⟨g9,f0,e0,d0,fHigh,returned⟩ := nine
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 1 9 (Or.inl ⟨tail,Or.inl rfl⟩) balance g9 column
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inl ⟨returned,Or.inr rfl⟩))
      · have value := twelve.1
        omega
      · have value := sixteen.1
        omega
    · subst B
      rcases alternatives with nine | twelve | sixteen
      · obtain ⟨g9,f0,e0,d0,fHigh,returned⟩ := nine
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 8 9 (Or.inl ⟨tail,Or.inr rfl⟩) balance g9 column
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inl ⟨returned,Or.inl rfl⟩))
      · obtain ⟨g12,f5,e5,d11,fHigh,returned⟩ := twelve
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 8 12 (Or.inl ⟨tail,Or.inr rfl⟩) balance g12 column
          (by decide) (by decide) (by decide)
          (Or.inr (Or.inl ⟨returned,rfl⟩))
      · obtain ⟨g16,f14,e5,d11,fHigh,returned⟩ := sixteen
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 8 16 (Or.inl ⟨tail,Or.inr rfl⟩) balance g16 column
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inr (Or.inr (Or.inl ⟨returned,rfl⟩))))
  · obtain ⟨tail,modes⟩ := low
    have fHigh : (actualState N f i).high=1 := tail.2.1.2.2
    rcases modes with three | six
    · subst B
      have alternatives := low_nine_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      rcases alternatives with nine | four | six
      · obtain ⟨g9,f9,e0,d0,returned⟩ := nine
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 3 9 (Or.inr (Or.inl ⟨tail,Or.inl rfl⟩))
          balance g9 column (by decide) (by decide) (by decide)
          (Or.inl (Or.inr (Or.inl ⟨returned,Or.inr rfl⟩)))
      · obtain ⟨g4,f9,e0,d0,returned⟩ := four
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 3 4 (Or.inr (Or.inl ⟨tail,Or.inl rfl⟩))
          balance g4 column (by decide) (by decide) (by decide)
          (Or.inr (Or.inr (Or.inl ⟨returned,rfl⟩)))
      · obtain ⟨g6,f14,e5,d11,returned⟩ := six
        have column : RelativeCoreColumnAt N i g f e d := by
          dsimp [RelativeCoreColumnAt]
          omega
        exact finish 3 6 (Or.inr (Or.inl ⟨tail,Or.inl rfl⟩))
          balance g6 column (by decide) (by decide) (by decide)
          (Or.inr (Or.inr (Or.inr ⟨returned,rfl⟩)))
    · subst B
      have advanced := actual_low_six_advance N k i q h g f e d
        rows center pAd pEnd pMap before tail balance
      obtain ⟨_before,_tail,_balance,_nextBefore,g9,f9,e0,d0,
        returned,_rest⟩ := advanced
      have column : RelativeCoreColumnAt N i g f e d := by
        dsimp [RelativeCoreColumnAt]
        omega
      exact finish 6 9 (Or.inr (Or.inl ⟨tail,Or.inr rfl⟩))
        balance g9 column (by decide) (by decide) (by decide)
        (Or.inl (Or.inr (Or.inl ⟨returned,Or.inl rfl⟩)))
  · obtain ⟨tail,eight⟩ := high
    subst B
    have advanced := actual_high_eight_advance N k i q h g f e d
      rows center pAd pEnd pMap before tail balance
    obtain ⟨_before,_tail,_balance,_nextBefore,g16,f14,e10,d0,
      fHigh,returned,_rest⟩ := advanced
    have column : RelativeCoreColumnAt N i g f e d := by
      dsimp [RelativeCoreColumnAt]
      omega
    exact finish 8 16 (Or.inr (Or.inr (Or.inl ⟨tail,rfl⟩)))
      balance g16 column (by decide) (by decide) (by decide)
      (Or.inl (Or.inr (Or.inr (Or.inr ⟨returned,rfl⟩))))
  · obtain ⟨tail,eight⟩ := sixteen
    subst B
    have alternatives := sixteen_tail_step _ _ _ _ _ _ _ _ _ _ tail
      gt ft et gm fm em (rows.binary i (by omega))
    rcases alternatives with nine | fourteen
    · obtain ⟨g9,f0,e5,d11,fHigh,returned⟩ := nine
      have column : RelativeCoreColumnAt N i g f e d := by
        dsimp [RelativeCoreColumnAt]
        omega
      exact finish 8 9 (Or.inr (Or.inr (Or.inr ⟨tail,rfl⟩)))
        balance g9 column (by decide) (by decide) (by decide)
        (Or.inl (Or.inl ⟨returned,Or.inl rfl⟩))
    · obtain ⟨g14,f9,e5,d11,fHigh,returned⟩ := fourteen
      have column : RelativeCoreColumnAt N i g f e d := by
        dsimp [RelativeCoreColumnAt]
        omega
      exact finish 8 14 (Or.inr (Or.inr (Or.inr ⟨tail,rfl⟩)))
        balance g14 column (by decide) (by decide) (by decide)
        (Or.inl (Or.inr (Or.inl ⟨returned,Or.inr rfl⟩)))


def RelativeEscapePathAt
    (N k «begin» stop : Nat) (q h g f e d : Nat → Nat) : Prop :=
  «begin»<stop ∧ stop<k ∧ RelativeEscapeAt N stop h g f e ∧
  (∀ v, «begin»≤v → v<stop → RelativeCoreStepAt N k v q h g f e d) ∧
  PCarryCellAt (N-1) stop q h

def BoundedCoreExitAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ RelativeCoreAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ∃ stop, RelativeEscapePathAt N k i stop q h g f e d ∧
    SynchronizedCarryInterval (N-1) start stop q h

theorem actual_relative_core_exit
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : RelativeCoreAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    BoundedCoreExitAt N k start i q h g f e d := by
  refine ⟨before,given,history,?_⟩
  have aux : ∀ fuel u, k-u=fuel → u<k →
      RelativeCoreAt N u h g f e →
      SynchronizedCarryInterval (N-1) start u q h →
      ∃ stop, RelativeEscapePathAt N k u stop q h g f e d ∧
        SynchronizedCarryInterval (N-1) start stop q h := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro u distance currentBefore current history
      have step := actual_relative_core_step N k u q h g f e d
        rows center pAd pEnd pMap currentBefore current
      have retained := step
      obtain ⟨_core,nextBefore,next,_column,_balance,cell,
        nonNine,cross,nextCell⟩ := step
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

def SixNineCoreEscapedAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineBothNextAt N k start j q h g f e d ∧
  (g (j+1)=16 →
    HighEightNextAt N k (j+2) q h g f e d ∧
    ((g (j+3)=9 ∧ BoundedCoreExitAt N k start (j+4) q h g f e d) ∨
      (g (j+3)=14 ∧ LowSixAdvanceAt N k (j+4) q h g f e d ∧
        BoundedCoreExitAt N k start (j+5) q h g f e d)))

theorem actual_six_nine_core_escape
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : SixNineBothNextAt N k start j q h g f e d) :
    SixNineCoreEscapedAt N k start j q h g f e d := by
  refine ⟨given,?_⟩
  intro selectedSeven
  obtain ⟨advanced,synchronizedFour,synchronizedFive⟩ := given.2 selectedSeven
  have retained := advanced
  obtain ⟨_prior,before,exits,_cell,_nonNine,_cross,_nextCell,lowNext⟩ := advanced
  have oneIndex : (j+2)+1=j+3 := by omega
  have twoIndex : (j+2)+2=j+4 := by omega
  have nextIndex : (j+4)+1=j+5 := by omega
  refine ⟨retained,?_⟩
  rcases exits with zero | low
  · obtain ⟨g9,_f0,_e5,_d11,_fHigh,tail,balance,_equation,_values⟩ := zero
    have actualG : g (j+3)=9 := by simpa only [oneIndex] using g9
    have actualBefore : j+4<k := by simpa only [twoIndex] using before
    have actualTail : HighZeroTail (actualState N g (j+4))
        (actualState N f (j+4)) (actualState (N+1) e (j+4)) := by
      simpa only [twoIndex] using tail
    have actualBalance : Balance (actualState (N-1) h (j+4)) 1 := by
      simpa only [twoIndex] using balance
    have core : RelativeCoreAt N (j+4) h g f e :=
      ⟨1,Or.inl ⟨actualTail,Or.inl rfl⟩,actualBalance⟩
    exact Or.inl ⟨actualG,actual_relative_core_exit N k start (j+4)
      q h g f e d rows center pAd pEnd pMap actualBefore core synchronizedFour⟩
  · obtain ⟨g14,_f9,_e5,_d11,_fHigh,_tail,_balance,_equation,_values⟩ := low
    have actualG : g (j+3)=14 := by simpa only [oneIndex] using g14
    have supplied := lowNext g14
    have atLow : LowSixAdvanceAt N k (j+4) q h g f e d := by
      simpa only [twoIndex] using supplied
    have wholeLow := atLow
    obtain ⟨_before,_tail,_balance,nextBefore,_g9,_f9,_e0,_d0,
      nextLow,nextBalance,_rest⟩ := atLow
    have actualBefore : j+5<k := by simpa only [nextIndex] using nextBefore
    have actualTail : LowNine (actualState N g (j+5))
        (actualState N f (j+5)) (actualState (N+1) e (j+5)) := by
      simpa only [nextIndex] using nextLow
    have actualBalance : Balance (actualState (N-1) h (j+5)) 3 := by
      simpa only [nextIndex] using nextBalance
    have core : RelativeCoreAt N (j+5) h g f e :=
      ⟨3,Or.inr (Or.inl ⟨actualTail,Or.inl rfl⟩),actualBalance⟩
    exact Or.inr ⟨actualG,wholeLow,actual_relative_core_exit N k start (j+5)
      q h g f e d rows center pAd pEnd pMap actualBefore core
      (synchronizedFive actualG)⟩

def OriginalMixedRelativeEscapeAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedRelativeHighEightAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D ∧
    (G (r+1)=12 → G (r+3)=9 →
      ∃ j, SixNineCoreEscapedAt (L-1) k (r+4) j q H G F E D))

theorem actual_mixed_relative_core_escape
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedRelativeEscapeAt t L m k d e f g h p := by
  have old := actual_mixed_relative_high_eight_next t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have relative := old.2 r before tail balance
  refine ⟨relative.1,?_⟩
  intro twelve nine
  obtain ⟨j,continuation⟩ := relative.2 twelve nine
  refine ⟨j,?_⟩
  exact actual_six_nine_core_escape (L-1) k (r+4) j
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center
    pAd pEnd pMap continuation


end Direct196Overflow.AZeroMixedOneThreeEscape
