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


end Direct196Overflow.AZeroMixedEscapeReentry
