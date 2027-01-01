import P196.Direct196Overflow.AZeroMixedBoundaryReturns
import P196.Direct196Overflow.AZeroTwelveHighTransfer
import P196.Direct196Overflow.AZeroNineBalance

/-!
Relative re-entry on the SAME complete physical rows. The original global
first-high prefix is not used after its selected return. The p-to-H carries
are supplied by the original nongrowing map, including the genuine H9
coefficient9 exception. All results in this source are uncompiled.
-/
namespace Direct196Overflow.AZeroMixedReentrantCarry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCarryTelescoping
open Direct196Overflow.AZeroMixedGrowingInterval
open Direct196Overflow.AZeroMixedPostHighCorridor
open Direct196Overflow.AZeroMixedBoundaryReturns

set_option autoImplicit false
set_option Elab.async false

/-- Literal center-balance donor from the whole A15 parent. -/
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

/-- All four actual p carries and both quotient equations are retained.
A failure of cross-port equality is possible only at the genuine H9/q9
alias, with the two correlated opposite bit pairs displayed explicitly. -/
def PCarryCellAt (W i : Nat) (q h : Nat → Nat) : Prop :=
  i<W ∧ q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
  carry q (W-i)≤1 ∧ carry q (W-1-i)≤1 ∧
  carry q (i+1)=(q i+carry q i)/10 ∧
  carry q (W-i)=(q i+carry q (W-1-i))/10 ∧
  h i+10*(carry q (i+1)+carry q (W-i))=
    2*q i+carry q i+carry q (W-1-i) ∧
  (carry q (i+1)=carry q (W-i) ∨
    (h i=9 ∧ q i=9 ∧ carry q i=carry q (i+1) ∧
      carry q (W-1-i)=carry q (W-i) ∧
      carry q (i+1)+carry q (W-i)=1))

theorem actual_p_carry_cell
    (W i : Nat) (q h : Nat → Nat) (ha : Admissible W q)
    (ending : carry q W=0)
    (mapping : ∀ j, j<W → nextColumns q W j=h j)
    (room : i<W) : PCarryCellAt W i q h := by
  have cap := ha.2.2.1 i room
  have ordinary := carry_bounded q W ha.2.2.1 i (by omega)
  have outgoing := carry_bounded q W ha.2.2.1 (i+1) (by omega)
  have reflected := carry_bounded q W ha.2.2.1 (W-i) (by omega)
  have inner := carry_bounded q W ha.2.2.1 (W-1-i) (by omega)
  obtain ⟨forward,backward⟩ := folded_carry_transition q W i room ha.2.2.2.1
  have cell := next_column_no_overflow q W i room ha.2.2.2.1 ending
  rw [mapping i room] at cell
  have ports :
      carry q (i+1)=carry q (W-i) ∨
      (h i=9 ∧ q i=9 ∧ carry q i=carry q (i+1) ∧
        carry q (W-1-i)=carry q (W-i) ∧
        carry q (i+1)+carry q (W-i)=1) := by
    by_cases equal : carry q (i+1)=carry q (W-i)
    · exact Or.inl equal
    · exact Or.inr (by omega)
  exact ⟨room,cap,ordinary,outgoing,reflected,inner,forward,backward,cell,ports⟩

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

/-- This uses the already public balance identity, not a new inverse
classifier. Both original H coefficient choices remain correlated with B. -/
private theorem nine_output_columns
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : i<N-1)
    (balance : Balance (actualState (N-1) h i) B)
    (modes : B=4 ∨ B=5) (output : g i=9) :
    h i+B=9+9*carry h ((N-1)-i) ∧
    ((B=4 ∧ (h i=5 ∨ h i=14)) ∨
     (B=5 ∧ (h i=4 ∨ h i=13))) := by
  have step := actual_transition_full (N-1) h rows.hAd i room
  have emitted := (actual_emit_full (N-1) h rows.hAd i room).trans
    (rows.hMap i (by omega))
  have emission : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=9 := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false,output] using emitted
  obtain ⟨sameQuotient,_nextBalance⟩ :=
    AZeroNineBalance.bounded_output_balance
      (h i) (actualState (N-1) h (i+1)).high
      (actualState (N-1) h i).low (actualState (N-1) h i).high
      (actualState (N-1) h i).delay.toNat B 9
      step.1 step.2.2.1 balance.2.1 step.2.2.2.1 balance.2.2.2
      emission (by omega) (by omega)
  have bound := balance.2.2.1
  have joined := balance.2.2.2
  have exactColumn :
      h i+B=9+9*(actualState (N-1) h i).high := by omega
  have alternatives :
      (B=4 ∧ (h i=5 ∨ h i=14)) ∨
      (B=5 ∧ (h i=4 ∨ h i=13)) := by omega
  exact ⟨exactColumn,alternatives⟩

/-- The SAME relative interval eliminates reflected carries only where
actual H is off0/9/18. The endpoint cell remains separately retained.
No condition on a newly selected arbitrary carry word is assumed. -/
def SynchronizedCarryInterval
    (W start stop : Nat) (q h : Nat → Nat) : Prop :=
  ∀ i, start≤i → i<stop →
    PCarryCellAt W i q h ∧ q i≠9 ∧
    carry q (i+1)=carry q (W-i) ∧
    (i+1<stop →
      h i+20*carry q (i+1)=2*q i+carry q i+carry q (i+2))

private theorem actual_synchronized_interval
    (W start stop : Nat) (q h : Nat → Nat) (ha : Admissible W q)
    (ending : carry q W=0)
    (mapping : ∀ j, j<W → nextColumns q W j=h j)
    (room : stop≤W)
    (columns : ∀ i, start≤i → i<stop →
      h i≠0 ∧ h i≠9 ∧ h i≠18) :
    SynchronizedCarryInterval W start stop q h := by
  intro i lower upper
  have cell := actual_p_carry_cell W i q h ha ending mapping (by omega)
  have values := columns i lower upper
  have ports := off_neutral_p_carries W i q h cell values.1 values.2.1 values.2.2
  refine ⟨cell,ports.1,ports.2,?_⟩
  intro nextRoom
  have nextCell := actual_p_carry_cell W (i+1) q h ha ending mapping (by omega)
  have nextValues := columns (i+1) (by omega) nextRoom
  have nextPorts := off_neutral_p_carries W (i+1) q h nextCell
    nextValues.1 nextValues.2.1 nextValues.2.2
  have nextCross : carry q (i+2)=carry q (W-(i+1)) := by
    simpa only [show i+1+1=i+2 by omega] using nextPorts.2
  obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
    _forward,_backward,equation,_ports⟩ := cell
  have reflectedIndex : W-1-i=W-(i+1) := by omega
  rw [reflectedIndex,←ports.2,←nextCross] at equation
  omega

end Direct196Overflow.AZeroMixedReentrantCarry
