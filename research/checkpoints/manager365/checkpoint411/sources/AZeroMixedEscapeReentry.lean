import P196.Direct196Overflow.AZeroMixedOneThreeEscape
import P196.Direct196Overflow.AZeroTwelveHighTransfer
import P196.Direct196Overflow.AZeroOneLowTransfer
import P196.Direct196Overflow.AZeroZeroResetExitConsumers

/-!
Continue the SAME A20 exit, retaining all original rows and witnesses.
The finite extension consumes TwelveHigh/H4 and BridgeZero/H1 without
substituting older H3 or H0 consumers. SixExit/H3 has a separate exact
return to HighZero/H0; possible genuine p9 cells are retained.
Source only; uncompiled. No global A exclusion is claimed.
-/
namespace Direct196Overflow.AZeroMixedEscapeReentry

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

private theorem balance_output_lower (h h' : State) (a B y : Nat)
    (balance : Balance h B) (emission : emit h a h'.high=y) :
    B≤y+1 := by
  obtain ⟨ho,hl,hh,equation⟩ := balance
  have output : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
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

private theorem actual_nine_alias_impossible
    (N i lo : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (nine : f i=9)
    (alias : NineAliasTail lo (actualState N g (i+1))
      (actualState N f (i+1)) (actualState (N+1) e (i+1))) : False := by
  have nextRoom : 2*(i+1)≤N := by
    by_cases nextRoom : 2*(i+1)≤N
    · exact nextRoom
    · have width : N=2*i+1 := by omega
      have parity := rows.fAd.2.2.2.2 i (by omega) (by omega)
      omega
  obtain ⟨gPorts,fPorts,delay,ePorts⟩ := alias
  have trap : AZeroAbsorbingHigh.HighTrapped
      (actualState N f (i+1)) (actualState (N+1) e (i+1)) :=
    ⟨fPorts.1,fPorts.2.1,fPorts.2.2,delay,ePorts.2.2⟩
  exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
    f e N (N+1) (i+1) rows.fAd rows.eAd (by omega) nextRoom
    (fun j hj => rows.fMap j (by omega))) trap

def EscapeAdvancePorts (N i B : Nat) (g f e : Nat → Nat) : Prop :=
  (TwelveHighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=4) ∨
  (BridgeZero (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=1) ∨
  (SixLowTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=2) ∨
  (NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ (B=3 ∨ B=6)) ∨
  (HighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=8) ∨
  (SevenExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ B=6)

def ExtendedRelativeCoreAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  RelativeCoreAt N i h g f e ∨
    ∃ B, EscapeAdvancePorts N i B g f e ∧
      Balance (actualState (N-1) h i) B

def ReducedRelativeExitAt (N i : Nat) (h g f e : Nat → Nat) : Prop :=
  (NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 7) ∨
  (Inlet (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 1) ∨
  (SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 3)

def EscapeAdvanceColumnAt
    (N i B : Nat) (g f e d : Nat → Nat) : Prop :=
  (B=4 ∧ g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0) ∨
  (B=1 ∧ g i=4 ∧ f i=9 ∧ e i=0 ∧ d i=0) ∨
  (B=1 ∧ g i=7 ∧ f i=14 ∧ e i=5 ∧ d i=11) ∨
  (B=2 ∧ g i=9 ∧ f i=9 ∧ e i=5 ∧ d i=11) ∨
  ((B=3 ∨ B=6) ∧ g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0) ∨
  ((B=6 ∨ B=8) ∧ g i=14 ∧ f i=9 ∧ e i=0 ∧ d i=0) ∨
  (B=8 ∧ g i=16 ∧ f i=14 ∧ e i=5 ∧ d i=11) ∨
  (B=6 ∧ g i=7 ∧ f i=14 ∧ e i=10 ∧ d i=0)

def EscapeAdvanceEvidenceAt
    (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ B, EscapeAdvancePorts N i B g f e ∧
    Balance (actualState (N-1) h i) B ∧
    EscapeAdvanceColumnAt N i B g f e d ∧
    (actualState N f i).high=1 ∧
    B<g i ∧ g i<B+9 ∧ g i≠B+5 ∧
    h i+B=g i+9*carry h ((N-1)-i) ∧
    Balance (actualState (N-1) h (i+1)) (g i-B)

def ExtendedRelativeStepAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  ExtendedRelativeCoreAt N i h g f e ∧ i+1<k ∧
  (ExtendedRelativeCoreAt N (i+1) h g f e ∨
    ReducedRelativeExitAt N (i+1) h g f e) ∧
  (RelativeCoreStepAt N k i q h g f e d ∨
    EscapeAdvanceEvidenceAt N i h g f e d) ∧
  PCarryCellAt (N-1) i q h ∧ q i≠9 ∧
  carry q (i+1)=carry q ((N-1)-i) ∧
  PCarryCellAt (N-1) (i+1) q h

private theorem actual_extension_transfer
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (B y : Nat)
    (ports : EscapeAdvancePorts N i B g f e)
    (balance : Balance (actualState (N-1) h i) B)
    (output : g i=y) (column : EscapeAdvanceColumnAt N i B g f e d)
    (fHigh : (actualState N f i).high=1)
    (lower : B<y) (upper : y<B+9) (notCenter : y≠B+5)
    (nextPorts :
      (RelativeCorePorts N (i+1) (y-B) g f e ∨
        EscapeAdvancePorts N (i+1) (y-B) g f e) ∨
      ((NineTail (actualState N g (i+1)) (actualState N f (i+1))
          (actualState (N+1) e (i+1)) ∧ y-B=7) ∨
       (Inlet (actualState N g (i+1)) (actualState N f (i+1))
          (actualState (N+1) e (i+1)) ∧ y-B=1))) :
    ExtendedRelativeStepAt N k i q h g f e d := by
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
  have next : ExtendedRelativeCoreAt N (i+1) h g f e ∨
      ReducedRelativeExitAt N (i+1) h g f e := by
    rcases nextPorts with internal | exits
    · rcases internal with original | extension
      · exact Or.inl (Or.inl ⟨y-B,original,bounded.2⟩)
      · exact Or.inl (Or.inr ⟨y-B,extension,bounded.2⟩)
    · rcases exits with nine | inlet
      · exact Or.inr (Or.inl ⟨nine.1,by simpa only [nine.2] using bounded.2⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨inlet.1,by simpa only [inlet.2] using bounded.2⟩))
  have reflectedBound := balance.2.2.1
  change carry h ((N-1)-i)≤1 at reflectedBound
  have equation := bounded.1
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have carried := off_neutral_p_carries (N-1) i q h cell
    (by omega) (by omega) (by omega)
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h
    pAd pEnd pMap nextDomain
  refine ⟨Or.inr ⟨B,ports,balance⟩,nextBefore,next,
    Or.inr ⟨B,ports,balance,column,fHigh,?_,?_,?_,?_,?_⟩,
    cell,carried.1,carried.2,nextCell⟩
  · omega
  · omega
  · omega
  · omega
  · simpa only [output] using bounded.2

private theorem actual_one_low_eight_impossible
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (domain : i<N-1)
    (tail : OneLowTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 8) : False := by
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have lower := balance_output_lower _ _ (h i) 8 (g i) balance hm
  have choices := one_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  rcases choices with two | six
  · omega
  · omega

theorem actual_extended_relative_step
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ExtendedRelativeCoreAt N i h g f e) :
    ExtendedRelativeStepAt N k i q h g f e d := by
  rcases given with original | extension
  · have step := actual_relative_core_step N k i q h g f e d
      rows center pAd pEnd pMap before original
    have retained := step
    obtain ⟨_old,nextBefore,next,_column,_equation,cell,nonNine,cross,nextCell⟩ := step
    have successor : ExtendedRelativeCoreAt N (i+1) h g f e ∨
        ReducedRelativeExitAt N (i+1) h g f e := by
      rcases next with core | escape
      · exact Or.inl (Or.inl core)
      · obtain ⟨B,ports,balance⟩ := escape
        rcases ports with twelve | bridge | six
        · obtain ⟨tail,four⟩ := twelve
          subst B
          exact Or.inl (Or.inr ⟨4,Or.inl ⟨tail,rfl⟩,balance⟩)
        · obtain ⟨tail,one⟩ := bridge
          subst B
          exact Or.inl (Or.inr ⟨1,Or.inr (Or.inl ⟨tail,rfl⟩),balance⟩)
        · obtain ⟨tail,three⟩ := six
          subst B
          exact Or.inr (Or.inr (Or.inr ⟨tail,balance⟩))
    exact ⟨Or.inl original,nextBefore,successor,Or.inl retained,
      cell,nonNine,cross,nextCell⟩
  · obtain ⟨width,_gCenter,_hCenter,_hAfter⟩ :=
      center_balances N k h g f e d rows center
    have domain : i<N-1 := by omega
    have nextDomain : i+1<N-1 := by omega
    obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
      physical_steps N i h g f e d rows domain
    have finish := actual_extension_transfer N k i q h g f e d
      rows center pAd pEnd pMap before
    obtain ⟨B,ports,balance⟩ := extension
    rcases ports with twelve | bridge | sixLow | nine | high | seven
    · obtain ⟨tail,four⟩ := twelve
      subst B
      have lower := balance_output_lower _ _ (h i) 4 (g i) balance hm
      have choices := twelve_high_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      rcases choices with two | six | four | nine
      · omega
      · obtain ⟨g6,f14,e10,d0,fHigh,returned⟩ := six
        have column : EscapeAdvanceColumnAt N i 4 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 4 6 (Or.inl ⟨tail,rfl⟩) balance g6 column fHigh
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨returned,rfl⟩)))))
      · exact False.elim (actual_nine_alias_impossible N i 0 h g f e d
          rows (by omega) four.2.1 four.2.2.2.2.2)
      · exact False.elim (actual_nine_alias_impossible N i 1 h g f e d
          rows (by omega) nine.2.1 nine.2.2.2.2.2)
    · obtain ⟨tail,one⟩ := bridge
      subst B
      have choices := bridge_zero_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      have fHigh : (actualState N f i).high=1 := tail.2.1.2.2
      rcases choices with four | seven
      · obtain ⟨g4,f9,e0,d0,returned⟩ := four
        have column : EscapeAdvanceColumnAt N i 1 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 1 4 (Or.inr (Or.inl ⟨tail,rfl⟩)) balance g4 column fHigh
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨returned,Or.inl rfl⟩))))))
      · obtain ⟨g7,f14,e5,d11,returned⟩ := seven
        have column : EscapeAdvanceColumnAt N i 1 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 1 7 (Or.inr (Or.inl ⟨tail,rfl⟩)) balance g7 column fHigh
          (by decide) (by decide) (by decide)
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr ⟨returned,rfl⟩)))))))
    · obtain ⟨tail,two⟩ := sixLow
      subst B
      have choices := six_low_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      have upper := balance_output_upper _ _ (h i) 2 (g i) ht balance hm
      rcases choices with nine | ten | fourteen
      · obtain ⟨g9,f9,e5,d11,fHigh,returned⟩ := nine
        have column : EscapeAdvanceColumnAt N i 2 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 2 9 (Or.inr (Or.inr (Or.inl ⟨tail,rfl⟩)))
          balance g9 column fHigh (by decide) (by decide) (by decide)
          (Or.inr (Or.inl ⟨returned,rfl⟩))
      · obtain ⟨g10,_f0,_e5,_d11,_fHigh,returned⟩ := ten
        have nextBalance := balance_step _ _ (h i) 2 10 ht balance
          (hm.trans g10) (by decide) (by decide)
        exact False.elim (actual_one_low_eight_impossible N (i+1) h g f e d
          rows nextDomain returned (by simpa using nextBalance))
      · omega
    · obtain ⟨tail,modes⟩ := nine
      have choices := nine_tail_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      have fHigh : (actualState N f i).high=1 := tail.2.1.2.2
      rcases modes with three | six
      · subst B
        have upper := balance_output_upper _ _ (h i) 3 (g i) ht balance hm
        rcases choices with stay | fourteen | seventeen
        · obtain ⟨g9,f9,e0,d0,returned⟩ := stay
          have column : EscapeAdvanceColumnAt N i 3 g f e d := by
            dsimp [EscapeAdvanceColumnAt]
            omega
          exact finish 3 9
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,Or.inl rfl⟩))))
            balance g9 column fHigh (by decide) (by decide) (by decide)
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨returned,Or.inr rfl⟩))))))
        · omega
        · omega
      · subst B
        have upper := balance_output_upper _ _ (h i) 6 (g i) ht balance hm
        rcases choices with stay | fourteen | seventeen
        · obtain ⟨g9,f9,e0,d0,returned⟩ := stay
          have column : EscapeAdvanceColumnAt N i 6 g f e d := by
            dsimp [EscapeAdvanceColumnAt]
            omega
          exact finish 6 9
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,Or.inr rfl⟩))))
            balance g9 column fHigh (by decide) (by decide) (by decide)
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨returned,Or.inl rfl⟩))))))
        · obtain ⟨g14,f9,e0,d0,returned⟩ := fourteen
          have column : EscapeAdvanceColumnAt N i 6 g f e d := by
            dsimp [EscapeAdvanceColumnAt]
            omega
          exact finish 6 14
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,Or.inr rfl⟩))))
            balance g14 column fHigh (by decide) (by decide) (by decide)
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨returned,rfl⟩)))))))
        · omega
    · obtain ⟨tail,eight⟩ := high
      subst B
      have choices := high_tail_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      have fHigh : (actualState N f i).high=1 := tail.2.1.2.2
      rcases choices with fourteen | sixteen
      · obtain ⟨g14,f9,e0,d0,returned⟩ := fourteen
        have column : EscapeAdvanceColumnAt N i 8 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 8 14
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,rfl⟩)))))
          balance g14 column fHigh (by decide) (by decide) (by decide)
          (Or.inl (Or.inl (Or.inr (Or.inl ⟨returned,Or.inr rfl⟩))))
      · obtain ⟨g16,f14,e5,d11,returned⟩ := sixteen
        have column : EscapeAdvanceColumnAt N i 8 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 8 16
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,rfl⟩)))))
          balance g16 column fHigh (by decide) (by decide) (by decide)
          (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨returned,rfl⟩)))))
    · obtain ⟨tail,six⟩ := seven
      subst B
      have choices := seven_exit_step _ _ _ _ _ _ _ _ _ _ tail
        gt ft et gm fm em (rows.binary i (by omega))
      have lower := balance_output_lower _ _ (h i) 6 (g i) balance hm
      rcases choices with two | seven
      · omega
      · obtain ⟨g7,f14,e10,d0,fHigh,returned⟩ := seven
        have column : EscapeAdvanceColumnAt N i 6 g f e d := by
          dsimp [EscapeAdvanceColumnAt]
          omega
        exact finish 6 7
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨tail,rfl⟩)))))
          balance g7 column fHigh (by decide) (by decide) (by decide)
          (Or.inr (Or.inr ⟨returned,rfl⟩))


def ExtendedEscapePathAt
    (N k start stop : Nat) (q h g f e d : Nat → Nat) : Prop :=
  start<stop ∧ stop<k ∧ ReducedRelativeExitAt N stop h g f e ∧
  (∀ v, start≤v → v<stop → ExtendedRelativeStepAt N k v q h g f e d) ∧
  PCarryCellAt (N-1) stop q h

def BoundedExtendedExitAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ ExtendedRelativeCoreAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ∃ stop, ExtendedEscapePathAt N k i stop q h g f e d ∧
    SynchronizedCarryInterval (N-1) start stop q h

theorem actual_extended_core_exit
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ExtendedRelativeCoreAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    BoundedExtendedExitAt N k start i q h g f e d := by
  refine ⟨before,given,history,?_⟩
  have aux : ∀ fuel u, k-u=fuel → u<k →
      ExtendedRelativeCoreAt N u h g f e →
      SynchronizedCarryInterval (N-1) start u q h →
      ∃ stop, ExtendedEscapePathAt N k u stop q h g f e d ∧
        SynchronizedCarryInterval (N-1) start stop q h := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro u distance currentBefore current history
      have step := actual_extended_relative_step N k u q h g f e d
        rows center pAd pEnd pMap currentBefore current
      have retained := step
      obtain ⟨_core,nextBefore,next,_column,cell,nonNine,cross,nextCell⟩ := step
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

def ActualNeutralAliasAt (W i : Nat) (q h : Nat → Nat) : Prop :=
  PCarryCellAt W i q h ∧ q i=9 ∧
  carry q (i+1)=carry q i ∧ carry q (W-i)=carry q (W-1-i) ∧
  h i+9*(carry q i+carry q (W-1-i))=18 ∧
  (h i=0 ∨ h i=9 ∨ h i=18)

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

def SixThreePhysicalAt
    (N k i : Nat) (h g f e d : Nat → Nat) : Prop :=
  i<k ∧ SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 3 ∧
  i+1<k ∧ i+2<k ∧
  g i=12 ∧ f i=5 ∧ e i=10 ∧ d i=0 ∧
  (actualState N f i).high=0 ∧ (actualState N g (i+1)).high=1 ∧
  TwelveUpperTail (actualState N g (i+1)) (actualState N f (i+1))
      (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 9 ∧
  g (i+1)=9 ∧ f (i+1)=0 ∧ e (i+1)=5 ∧ d (i+1)=11 ∧
  (actualState N f (i+1)).high=0 ∧
  HighZeroTail (actualState N g (i+2)) (actualState N f (i+2))
      (actualState (N+1) e (i+2)) ∧
  Balance (actualState (N-1) h (i+2)) 0 ∧
  h i+3=12+9*carry h ((N-1)-i) ∧ (h i=9 ∨ h i=18) ∧
  h (i+1)=9*carry h ((N-1)-(i+1)) ∧ (h (i+1)=0 ∨ h (i+1)=9)

def SixThreeReturnAt
    (N k i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixThreePhysicalAt N k i h g f e d ∧
  InteriorReturnControl N (i+2) h g f e ∧
  RelativeHighZeroReturn N k (i+2) h g f e d ∧
  PCarryCellAt (N-1) i q h ∧ PCarryCellAt (N-1) (i+1) q h ∧
  PCarryCellAt (N-1) (i+2) q h ∧
  ((q i≠9 ∧ q (i+1)≠9 ∧ carry q (i+1)=carry q ((N-1)-i) ∧
      carry q ((i+1)+1)=carry q ((N-1)-(i+1))) ∨
    ActualNeutralAliasAt (N-1) i q h ∨
    (q i≠9 ∧ ActualNeutralAliasAt (N-1) (i+1) q h))

theorem actual_six_three_return
    (N k i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (tail : SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 3) :
    SixThreeReturnAt N k i q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N i h g f e d rows domain
  have choices := six_exit_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  have upper := balance_output_upper _ _ (h i) 3 (g i) ht balance hm
  have selected : g i=12 ∧ f i=5 ∧ e i=10 ∧ d i=0 ∧
      (actualState N g (i+1)).high=1 := by
    rcases choices with twelve | seventeen
    · exact twelve
    · omega
  obtain ⟨g12,f5,e10,d0,gHigh⟩ := selected
  have parts := tail
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := parts
  have fEquation : (f i+1)%10+(4+(actualState N f i).high)=e i := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd] using fm
  have eEquation : (e i)%10+(e i+(actualState (N+1) e (i+1)).high)%10=d i := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have eBit := et.2.2.1
  have fHigh : (actualState N f i).high=0 := by omega
  have eHigh : (actualState (N+1) e (i+1)).high=0 := by omega
  obtain ⟨ng,nl⟩ := next_fields _ _ (g i) gt
  obtain ⟨nf,flNext⟩ := next_fields _ _ (f i) ft
  obtain ⟨ne,elNext⟩ := next_fields _ _ (e i) et
  have fDelay := growing_delay _ _ (f i) ft fo
  have fBit := ft.2.2.1
  have nextTail : TwelveUpperTail (actualState N g (i+1))
      (actualState N f (i+1)) (actualState (N+1) e (i+1)) := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,fBit,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  have firstColumn := actual_bounded_h_column N i 3 12 h g f e d
    rows domain balance g12 (by decide) (by decide)
  have nextBalance : Balance (actualState (N-1) h (i+1)) 9 := by
    simpa using firstColumn.2
  have nextBefore : i+1<k := by
    have weak : i+1≤k := by omega
    by_cases equal : i+1=k
    · have atCenter : Balance (actualState (N-1) h k) 9 := by
        simpa only [equal] using nextBalance
      have leftEquation := atCenter.2.2.2
      have rightEquation := hCenter.2.2.2
      omega
    · omega
  have nextDomain : i+1<N-1 := by omega
  obtain ⟨htNext,gtNext,ftNext,etNext,hmNext,gmNext,fmNext,emNext⟩ :=
    physical_steps N (i+1) h g f e d rows nextDomain
  obtain ⟨g9,f0,e5,d11,fNextHigh,returned⟩ := twelve_upper_step
    _ _ _ _ _ _ _ _ _ _ nextTail gtNext ftNext etNext
    gmNext fmNext emNext (rows.binary (i+1) (by omega))
  have secondColumn := actual_bounded_h_column N (i+1) 9 9 h g f e d
    rows nextDomain nextBalance g9 (by decide) (by decide)
  have twoIndex : (i+1)+1=i+2 := by omega
  have returnTail : HighZeroTail (actualState N g (i+2))
      (actualState N f (i+2)) (actualState (N+1) e (i+2)) := by
    simpa only [twoIndex] using returned
  have returnBalance : Balance (actualState (N-1) h (i+2)) 0 := by
    simpa only [twoIndex,Nat.sub_self] using secondColumn.2
  have returnBefore : i+2<k := by
    have weak : i+2≤k := by omega
    by_cases equal : i+2=k
    · have atCenter : Balance (actualState (N-1) h k) 0 := by
        simpa only [equal] using returnBalance
      have leftEquation := atCenter.2.2.2
      have rightEquation := hCenter.2.2.2
      omega
    · omega
  have firstReflected := balance.2.2.1
  change carry h ((N-1)-i)≤1 at firstReflected
  have secondReflected := nextBalance.2.2.1
  change carry h ((N-1)-(i+1))≤1 at secondReflected
  have firstEquation := firstColumn.1
  have secondEquation := secondColumn.1
  have firstValues : h i=9 ∨ h i=18 := by omega
  have secondValues : h (i+1)=0 ∨ h (i+1)=9 := by omega
  have physical : SixThreePhysicalAt N k i h g f e d :=
    ⟨before,tail,balance,nextBefore,returnBefore,g12,f5,e10,d0,fHigh,gHigh,
      nextTail,nextBalance,g9,f0,e5,d11,fNextHigh,returnTail,returnBalance,
      firstEquation,firstValues,by omega,secondValues⟩
  have control : InteriorReturnControl N (i+2) h g f e :=
    Or.inr (Or.inr (Or.inl ⟨returnTail,returnBalance⟩))
  have reentry := actual_relative_high_zero_return N k (i+2) h g f e d
    rows center returnBefore returnTail returnBalance
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap domain
  have nextCell := actual_p_carry_cell (N-1) (i+1) q h pAd pEnd pMap nextDomain
  have returnCell := actual_p_carry_cell (N-1) (i+2) q h pAd pEnd pMap (by omega)
  refine ⟨physical,control,reentry,cell,nextCell,returnCell,?_⟩
  by_cases firstNine : q i=9
  · exact Or.inr (Or.inl (actual_neutral_alias (N-1) i q h cell firstNine))
  · by_cases nextNine : q (i+1)=9
    · exact Or.inr (Or.inr
        ⟨firstNine,actual_neutral_alias (N-1) (i+1) q h nextCell nextNine⟩)
    · exact Or.inl ⟨firstNine,nextNine,non_nine_cross (N-1) i q h cell firstNine,
        non_nine_cross (N-1) (i+1) q h nextCell nextNine⟩

def SixThreeHistoryAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SynchronizedCarryInterval (N-1) start i q h ∧
  SixThreeReturnAt N k i q h g f e d ∧
  (SynchronizedCarryInterval (N-1) start (i+2) q h ∨
    ActualNeutralAliasAt (N-1) i q h ∨
    (SynchronizedCarryInterval (N-1) start (i+1) q h ∧
      ActualNeutralAliasAt (N-1) (i+1) q h))

theorem actual_six_three_history
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k)
    (tail : SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 3)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    SixThreeHistoryAt N k start i q h g f e d := by
  have returned := actual_six_three_return N k i q h g f e d
    rows center pAd pEnd pMap before tail balance
  have retained := returned
  obtain ⟨_physical,_control,_reentry,cell,nextCell,_returnCell,carryOptions⟩ := returned
  refine ⟨history,retained,?_⟩
  rcases carryOptions with regular | firstAlias | laterAlias
  · obtain ⟨firstNonNine,nextNonNine,cross,nextCross⟩ := regular
    have one := synchronized_append (N-1) start i q h history cell firstNonNine cross
    have two := synchronized_append (N-1) start (i+1) q h
      one nextCell nextNonNine nextCross
    exact Or.inl (by simpa only [show (i+1)+1=i+2 by omega] using two)
  · exact Or.inr (Or.inl firstAlias)
  · obtain ⟨firstNonNine,alias⟩ := laterAlias
    have cross := non_nine_cross (N-1) i q h cell firstNonNine
    have one := synchronized_append (N-1) start i q h history cell firstNonNine cross
    exact Or.inr (Or.inr ⟨one,alias⟩)

def ReducedExitConsumedAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ ReducedRelativeExitAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  PCarryCellAt (N-1) i q h ∧
  ((NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 7 ∧
      ∃ v, UniformRelativeNineAt N i v 7 q h g f e d) ∨
   (Inlet (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 1) ∨
   (SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧ Balance (actualState (N-1) h i) 3 ∧
      SixThreeHistoryAt N k start i q h g f e d))

theorem actual_reduced_exit_consumed
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : ReducedRelativeExitAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    ReducedExitConsumedAt N k start i q h g f e d := by
  obtain ⟨width,_gCenter,_hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have cell := actual_p_carry_cell (N-1) i q h pAd pEnd pMap (by omega)
  refine ⟨before,given,history,cell,?_⟩
  rcases given with nine | inlet | six
  · obtain ⟨tail,balance⟩ := nine
    exact Or.inl ⟨tail,balance,actual_uniform_relative_nine N i 7 q h g f e d
      rows pAd pEnd pMap (by omega) (by decide) (by decide) tail balance⟩
  · exact Or.inr (Or.inl inlet)
  · obtain ⟨tail,balance⟩ := six
    exact Or.inr (Or.inr ⟨tail,balance,actual_six_three_history N k start i
      q h g f e d rows center pAd pEnd pMap before tail balance history⟩)

def A20ExitContinuedAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  i<k ∧ RelativeEscapeAt N i h g f e ∧
  SynchronizedCarryInterval (N-1) start i q h ∧
  ∃ stop, i≤stop ∧
    (∀ v, i≤v → v<stop → ExtendedRelativeStepAt N k v q h g f e d) ∧
    ReducedExitConsumedAt N k start stop q h g f e d

theorem actual_a20_exit_continued
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (before : i<k) (given : RelativeEscapeAt N i h g f e)
    (history : SynchronizedCarryInterval (N-1) start i q h) :
    A20ExitContinuedAt N k start i q h g f e d := by
  refine ⟨before,given,history,?_⟩
  obtain ⟨B,ports,balance⟩ := given
  have finish : ExtendedRelativeCoreAt N i h g f e →
      ∃ stop, i≤stop ∧
        (∀ v, i≤v → v<stop → ExtendedRelativeStepAt N k v q h g f e d) ∧
        ReducedExitConsumedAt N k start stop q h g f e d := by
    intro current
    obtain ⟨_before,_current,_history,stop,path,synchronized⟩ :=
      actual_extended_core_exit N k start i q h g f e d
        rows center pAd pEnd pMap before current history
    obtain ⟨strict,upper,atExit,pathCells,_endpoint⟩ := path
    exact ⟨stop,by omega,pathCells,actual_reduced_exit_consumed N k start stop
      q h g f e d rows center pAd pEnd pMap upper atExit synchronized⟩
  rcases ports with twelve | bridge | six
  · obtain ⟨tail,four⟩ := twelve
    subst B
    exact finish (Or.inr ⟨4,Or.inl ⟨tail,rfl⟩,balance⟩)
  · obtain ⟨tail,one⟩ := bridge
    subst B
    exact finish (Or.inr ⟨1,Or.inr (Or.inl ⟨tail,rfl⟩),balance⟩)
  · obtain ⟨tail,three⟩ := six
    subst B
    refine ⟨i,by omega,?_,actual_reduced_exit_consumed N k start i
      q h g f e d rows center pAd pEnd pMap before
      (Or.inr (Or.inr ⟨tail,balance⟩)) history⟩
    intro v lower upper
    omega

def BoundedExitContinuedAt
    (N k start i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  BoundedCoreExitAt N k start i q h g f e d ∧
  ∃ stop, RelativeEscapePathAt N k i stop q h g f e d ∧
    SynchronizedCarryInterval (N-1) start stop q h ∧
    A20ExitContinuedAt N k start stop q h g f e d

theorem actual_bounded_exit_continued
    (N k start i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : BoundedCoreExitAt N k start i q h g f e d) :
    BoundedExitContinuedAt N k start i q h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨_before,_core,_history,stop,path,synchronized⟩ := given
  exact ⟨stop,path,synchronized,actual_a20_exit_continued N k start stop
    q h g f e d rows center pAd pEnd pMap path.2.1 path.2.2.1 synchronized⟩

def SixNineExitContinuedAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineCoreEscapedAt N k start j q h g f e d ∧
  (g (j+1)=16 →
    HighEightNextAt N k (j+2) q h g f e d ∧
    ((g (j+3)=9 ∧ BoundedExitContinuedAt N k start (j+4) q h g f e d) ∨
      (g (j+3)=14 ∧ LowSixAdvanceAt N k (j+4) q h g f e d ∧
        BoundedExitContinuedAt N k start (j+5) q h g f e d)))

theorem actual_six_nine_exit_continued
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ v, v<N-1 → nextColumns q (N-1) v=h v)
    (given : SixNineCoreEscapedAt N k start j q h g f e d) :
    SixNineExitContinuedAt N k start j q h g f e d := by
  refine ⟨given,?_⟩
  intro selectedSeven
  obtain ⟨advanced,alternatives⟩ := given.2 selectedSeven
  refine ⟨advanced,?_⟩
  rcases alternatives with zero | low
  · exact Or.inl ⟨zero.1,actual_bounded_exit_continued N k start (j+4)
      q h g f e d rows center pAd pEnd pMap zero.2⟩
  · exact Or.inr ⟨low.1,low.2.1,actual_bounded_exit_continued N k start (j+5)
      q h g f e d rows center pAd pEnd pMap low.2.2⟩

def OriginalMixedEscapeReentryAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedRelativeEscapeAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D ∧
    (G (r+1)=12 → G (r+3)=9 →
      ∃ j, SixNineExitContinuedAt (L-1) k (r+4) j q H G F E D))

theorem actual_mixed_escape_reentry
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedEscapeReentryAt t L m k d e f g h p := by
  have old := actual_mixed_relative_core_escape t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have relative := old.2 r before tail balance
  refine ⟨relative.1,?_⟩
  intro twelve nine
  obtain ⟨j,continuation⟩ := relative.2 twelve nine
  refine ⟨j,?_⟩
  exact actual_six_nine_exit_continued (L-1) k (r+4) j
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center
    pAd pEnd pMap continuation

end Direct196Overflow.AZeroMixedEscapeReentry
