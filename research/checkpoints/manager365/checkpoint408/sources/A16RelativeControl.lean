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

/-- Actual H coefficients along a relative G9 corridor retain their
balance phase and the SAME reflected H carry. -/
def BalancedNineColumnsAt
    (N start stop : Nat) (phase : Nat → Nat) (h : Nat → Nat) : Prop :=
  ∀ i, start≤i → i<stop →
    h i+phase (i-start)=9+9*carry h ((N-1)-i) ∧
    ((phase (i-start)=4 ∧ (h i=5 ∨ h i=14)) ∨
     (phase (i-start)=5 ∧ (h i=4 ∨ h i=13)))

/-- The witness is obtained from the existing actual relative NineBlock.
Its complete physical prefix, HighTail, and HighSuccessor are retained,
then coupled to the SAME p carries. The G14 endpoint is not assumed small. -/
def RelativeNineCarryBlock
    (N k start : Nat) (q h g f e d : Nat → Nat) : Prop :=
  NineBlock N start h g f e d ∧
  ∃ j, start<j ∧ j≤k ∧ (j-start)%2=1 ∧
    (∀ i, start≤i → i<j →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g j=14 ∧ f j=9 ∧ e j=0 ∧ d j=0 ∧
    HighTail (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 9 ∧
    HighSuccessor N (j+1) h g f e d ∧
    BalancedNineColumnsAt N start j nineBalance h ∧
    SynchronizedCarryInterval (N-1) start j q h ∧
    PCarryCellAt (N-1) j q h

theorem actual_relative_nine_carry_block
    (N k start : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (given : NineBlock N start h g f e d) :
    RelativeNineCarryBlock N k start q h g f e d := by
  obtain ⟨width,_gCenter,_hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have size : 3≤N := by
    have positive := rows.hAd.1
    have gap := given
    obtain ⟨j,ordered,inside,odd,_rest⟩ := gap
    omega
  have controlled := (actual_controlled_nine_block N start h g f e d
    rows size given).2
  obtain ⟨j,ordered,inside,odd,ninePrefix,g14,f9,e0,d0,high,balance,successor⟩ :=
    controlled
  have later : start<j := by omega
  have bound : j≤k := by omega
  have columns : BalancedNineColumnsAt N start j nineBalance h := by
    intro i lower upper
    obtain ⟨g9,_tail,hBalance⟩ := ninePrefix i lower upper
    have modes : nineBalance (i-start)=4 ∨ nineBalance (i-start)=5 := by
      unfold nineBalance
      split <;> omega
    exact nine_output_columns N i (nineBalance (i-start)) h g f e d rows
      (by omega) hBalance modes g9
  have synchronized : SynchronizedCarryInterval (N-1) start j q h := by
    apply actual_synchronized_interval (N-1) start j q h pAd pEnd pMap (by omega)
    intro i lower upper
    have values := (columns i lower upper).2
    omega
  have endpoint := actual_p_carry_cell (N-1) j q h pAd pEnd pMap (by omega)
  exact ⟨given,j,later,bound,odd,ninePrefix,g14,f9,e0,d0,high,balance,
    successor,columns,synchronized,endpoint⟩

/-- The original LowNine exit witness and full center/interior result
remain first. Its genuine G4 endpoint cannot be the retained G14 center.
The relative G9 segment has its own phase; it is not cast to NineTail. -/
def RelativeLowNineCarryReturn
    (N k start : Nat) (q h g f e d : Nat → Nat) : Prop :=
  ∃ j B, ExistingLowNineWitness N start j B h g ∧
    CompleteLowNineAt N start j B h g f e d ∧
    j+2<k ∧ BridgeInterior N (j+1) h g f e d ∧
    BalancedNineColumnsAt N start j lowBalance h ∧
    SynchronizedCarryInterval (N-1) start j q h ∧
    PCarryCellAt (N-1) j q h

theorem actual_relative_low_nine_return
    (N k start : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (before : start<k)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5) :
    RelativeLowNineCarryReturn N k start q h g f e d := by
  obtain ⟨width,gCenter,hCenter,hAfter⟩ :=
    center_balances N k h g f e d rows center
  obtain ⟨j,B,witness⟩ := actual_low_nine_exit N start h g f e d rows
    (by omega) low balance
  have completed := actual_complete_low_nine_at_witness N start j B
    h g f e d rows low balance witness
  have exit := completed.1
  obtain ⟨retained,bFour,odd,walk,values,g4,ff9,ee0,dd0,bridge,hb0,
    nextRoom,allCenters⟩ := exit
  have jBound : j≤k := by have bound := witness.2.1; omega
  have strictExit : j<k := by
    by_cases equal : j=k
    · rw [equal] at g4
      omega
    · omega
  have interior : BridgeInterior N (j+1) h g f e d := by
    rcases completed.2 with terminal | inner
    · have terminalWidth := terminal.1
      omega
    · exact inner.2
  have bridgeBefore : j+1<k := by
    rcases interior with four | seven
    · have value := four.1
      by_cases equal : j+1=k
      · rw [equal] at value
        omega
      · omega
    · have value := seven.1
      by_cases equal : j+1=k
      · rw [equal] at value
        omega
      · omega
  have returnBefore : j+2<k := by
    rcases interior with four | seven
    · obtain ⟨_g,_f,_e,_d,_tail,hb4,room⟩ := four
      have domain : j+2≤k := by omega
      by_cases equal : j+2=k
      · have supplied : Balance (actualState (N-1) h k) 4 := by
          simpa only [show j+1+1=j+2 by omega,equal] using hb4
        have leftBalance := supplied.2.2.2
        have rightBalance := hCenter.2.2.2
        omega
      · omega
    · obtain ⟨_g,_f,_e,_d,_tail,hb7,room,_domain⟩ := seven
      have domain : j+2≤k+1 := by omega
      by_cases equal : j+2=k
      · have supplied : Balance (actualState (N-1) h k) 7 := by
          simpa only [show j+1+1=j+2 by omega,equal] using hb7
        have leftBalance := supplied.2.2.2
        have rightBalance := hCenter.2.2.2
        omega
      · by_cases after : j+2=k+1
        · have supplied : Balance (actualState (N-1) h (k+1)) 7 := by
            simpa only [show j+1+1=j+2 by omega,after] using hb7
          have leftBalance := supplied.2.2.2
          have rightBalance := hAfter.2.2.2
          omega
        · omega
  have columns : BalancedNineColumnsAt N start j lowBalance h := by
    intro i lower upper
    have g9 := (values i lower upper).1
    have hBalance := (walk i lower (by omega)).2
    have modes : lowBalance (i-start)=4 ∨ lowBalance (i-start)=5 := by
      unfold lowBalance
      split <;> omega
    exact nine_output_columns N i (lowBalance (i-start)) h g f e d rows
      (by omega) hBalance modes g9
  have synchronized : SynchronizedCarryInterval (N-1) start j q h := by
    apply actual_synchronized_interval (N-1) start j q h pAd pEnd pMap (by omega)
    intro i lower upper
    have column := (columns i lower upper).2
    omega
  have endpoint := actual_p_carry_cell (N-1) j q h pAd pEnd pMap (by omega)
  exact ⟨j,B,witness,completed,returnBefore,interior,columns,synchronized,endpoint⟩

/-- This is the SAME resolved zero-block witness. The original G14 at k
rules out a terminal zero run; the H5/H9 center balances also keep the
returned SevenExit and Inlet strictly before k. -/
def RelativeZeroSevenReturn
    (N k start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroBlock N start h g f e d ∧ ResolvedZeroBlock N start h g f e d ∧
  ∃ j, start≤j ∧ j≤N/2 ∧
    (∀ i, start≤i → i<j →
      g i=0 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      ZeroTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) 0) ∧
    ZeroTail (actualState N g j) (actualState N f j)
      (actualState (N+1) e j) ∧
    Balance (actualState (N-1) h j) 0 ∧ j<N/2 ∧
    g j=7 ∧ f j=14 ∧ e j=5 ∧ d j=11 ∧
    SevenExit (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 7 ∧
    g (j+1)=7 ∧ f (j+1)=14 ∧ e (j+1)=10 ∧ d (j+1)=0 ∧
    carry f (N-(j+1))=1 ∧
    Inlet (actualState N g (j+2)) (actualState N f (j+2))
      (actualState (N+1) e (j+2)) ∧
    Balance (actualState (N-1) h (j+2)) 0 ∧ j+2<k

theorem actual_relative_zero_return
    (N k start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (before : start≤k) (given : ZeroBlock N start h g f e d) :
    RelativeZeroSevenReturn N k start h g f e d := by
  obtain ⟨width,gCenter,hCenter,hAfter⟩ :=
    center_balances N k h g f e d rows center
  have size : 3≤N := by
    have retainedCenter := center
    obtain ⟨_width,_centers,_hInput,_gInput,_fInput,_eInput,_dInput,
      h18,_hLow,_hNext,previous,_rest⟩ := retainedCenter
    by_cases positive : 0<k
    · omega
    · have zero : k=0 := by omega
      rw [zero] at previous h18
      simp only [Nat.zero_sub,carry,Nat.mul_zero,Nat.add_zero] at previous
      omega
  have resolved := (actual_zero_block_resolved N start h g f e d rows size given).2
  have retained := resolved
  obtain ⟨j,ordered,weak,ninePrefix,zero,balance,ending⟩ := resolved
  have bound : j≤k := by
    by_cases beyond : k<j
    · have conflict := (ninePrefix k before beyond).1
      omega
    · omega
  have strict : j<k := by
    by_cases equal : j=k
    · have supplied : Balance (actualState (N-1) h k) 0 := by
        simpa only [equal] using balance
      have leftBalance := supplied.2.2.2
      have rightBalance := hCenter.2.2.2
      omega
    · omega
  rcases ending with meeting | exits
  · omega
  · obtain ⟨inside,g7,f14,e5,d11,seven,hb7,gNext,fNext,eNext,dNext,
      fRef,inlet,hb0⟩ := exits
    have returnBefore : j+2<k := by
      have domain : j+2≤k+1 := by omega
      by_cases equal : j+2=k
      · have supplied : Balance (actualState (N-1) h k) 0 := by
          simpa only [equal] using hb0
        have leftBalance := supplied.2.2.2
        have rightBalance := hCenter.2.2.2
        omega
      · by_cases after : j+2=k+1
        · have supplied : Balance (actualState (N-1) h (k+1)) 0 := by
            simpa only [after] using hb0
          have leftBalance := supplied.2.2.2
          have rightBalance := hAfter.2.2.2
          omega
        · omega
    exact ⟨given,retained,j,ordered,weak,ninePrefix,zero,balance,inside,
      g7,f14,e5,d11,seven,hb7,gNext,fNext,eNext,dNext,fRef,inlet,hb0,returnBefore⟩

/-- Both actual F reflected-bit arms at the returned Inlet survive.
The zero arm returns strictly; the nine arm enters the original relative
NineBlock consumer with its SAME produced witness. -/
def RelativeSevenCarryReturn
    (N k r : Nat) (q h g f e d : Nat → Nat) : Prop :=
  g r=7 ∧ f r=14 ∧ e r=10 ∧ d r=0 ∧ carry f (N-r)=1 ∧
  Inlet (actualState N g (r+1)) (actualState N f (r+1))
    (actualState (N+1) e (r+1)) ∧
  Balance (actualState (N-1) h (r+1)) 0 ∧ r+1<k ∧
  e (r+1)=5 ∧ d (r+1)=11 ∧
  ((carry f (N-(r+1))=0 ∧ g (r+1)=0 ∧ f (r+1)=0 ∧
      RelativeZeroSevenReturn N k (r+2) h g f e d) ∨
   (carry f (N-(r+1))=1 ∧ g (r+1)=4 ∧ f (r+1)=9 ∧
      RelativeNineCarryBlock N k (r+2) q h g f e d))

theorem actual_relative_seven_return
    (N k r : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (before : r<k)
    (seven : SevenExit (actualState N g r) (actualState N f r)
      (actualState (N+1) e r))
    (balance : Balance (actualState (N-1) h r) 7) :
    RelativeSevenCarryReturn N k r q h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  obtain ⟨g7,f14,e10,d0,fRef,inlet,hb0⟩ :=
    actual_seven_exit_returns N r h g f e d rows (by omega) seven balance
  have beforeNext : r+1<k := by
    have bound : r+1≤k := by omega
    by_cases equal : r+1=k
    · have supplied : Balance (actualState (N-1) h k) 0 := by
        simpa only [equal] using hb0
      have leftBalance := supplied.2.2.2
      have rightBalance := hCenter.2.2.2
      omega
    · omega
  obtain ⟨eFive,dEleven,arms⟩ :=
    actual_inlet_blocks N (r+1) h g f e d rows (by omega) inlet hb0
  refine ⟨g7,f14,e10,d0,fRef,inlet,hb0,beforeNext,eFive,dEleven,?_⟩
  rcases arms with zero | nine
  · obtain ⟨fZero,gZero,fColumn,block⟩ := zero
    have actualBlock : ZeroBlock N (r+2) h g f e d := by
      simpa only [show r+1+1=r+2 by omega] using block
    exact Or.inl ⟨fZero,gZero,fColumn,
      actual_relative_zero_return N k (r+2) h g f e d rows center (by omega) actualBlock⟩
  · obtain ⟨fOne,gFour,fNine,block⟩ := nine
    have actualBlock : NineBlock N (r+2) h g f e d := by
      simpa only [show r+1+1=r+2 by omega] using block
    exact Or.inr ⟨fOne,gFour,fNine,
      actual_relative_nine_carry_block N k (r+2) q h g f e d
        rows center pAd pEnd pMap actualBlock⟩

/-- HighZero/H0 has an actual G9 step into the already public complete
H9 control. The TwelveHigh/H3 refinement is retained literally; it is
not asserted to belong to the four-control return family. -/
def RelativeHighZeroReturn
    (N k r : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroAdvanceAt N r h g f e d ∧ r+1<k ∧
  g r=9 ∧ f r=0 ∧ e r=0 ∧ d r=0 ∧
  (actualState N f r).high=0 ∧
  TwelveRefinedControlAt N (r+1) 9 h g f e d

theorem actual_relative_high_zero_return
    (N k r : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (before : r<k)
    (tail : HighZeroTail (actualState N g r) (actualState N f r)
      (actualState (N+1) e r))
    (balance : Balance (actualState (N-1) h r) 0) :
    RelativeHighZeroReturn N k r h g f e d := by
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  have control := actual_high_zero_control N r 0 h g f e d rows
    (by omega) tail (Or.inl rfl) balance
  have advanced := actual_zero_advance N r h g f e d rows control
  rcases advanced.2 with meeting | interior
  · have meetingWidth := meeting.1
    omega
  · obtain ⟨rank,g9,f0,e0,d0,fHigh,next⟩ := interior
    have nextControl := next.1
    obtain ⟨_tail,_modes,hb9,_room,_centers,_arms⟩ := nextControl
    have strict : r+1<k := by
      have domain : r+1≤k := by omega
      by_cases equal : r+1=k
      · have supplied : Balance (actualState (N-1) h k) 9 := by
          simpa only [equal] using hb9
        have leftBalance := supplied.2.2.2
        have rightBalance := hCenter.2.2.2
        omega
      · omega
    exact ⟨advanced,strict,g9,f0,e0,d0,fHigh,next⟩

/-- The four supplied return controls retain their exact original fields.
Only the relative Nine/LowNine intervals receive the synchronized p law.
HighZero returns the complete existing H9/TwelveHigh interface; no closed
four-control traversal or terminal contradiction is asserted for it. -/
def ReentrantActualControl
    (N k r : Nat) (q h g f e d : Nat → Nat) : Prop :=
  InteriorReturnControl N r h g f e ∧
  ((NineTail (actualState N g r) (actualState N f r)
       (actualState (N+1) e r) ∧
     Balance (actualState (N-1) h r) 4 ∧
     RelativeNineCarryBlock N k r q h g f e d) ∨
   (SevenExit (actualState N g r) (actualState N f r)
       (actualState (N+1) e r) ∧
     Balance (actualState (N-1) h r) 7 ∧
     RelativeSevenCarryReturn N k r q h g f e d) ∨
   (HighZeroTail (actualState N g r) (actualState N f r)
       (actualState (N+1) e r) ∧
     Balance (actualState (N-1) h r) 0 ∧
     RelativeHighZeroReturn N k r h g f e d) ∨
   (LowNine (actualState N g r) (actualState N f r)
       (actualState (N+1) e r) ∧
     Balance (actualState (N-1) h r) 5 ∧
     RelativeLowNineCarryReturn N k r q h g f e d))

theorem actual_reentrant_control
    (N k r : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (before : r<k) (given : InteriorReturnControl N r h g f e) :
    ReentrantActualControl N k r q h g f e d := by
  refine ⟨given,?_⟩
  rcases given with nine | seven | zero | low
  · obtain ⟨tail,balance⟩ := nine
    have width := center.1
    have block : NineBlock N r h g f e d :=
      actual_nine_block N r h g f e d rows (by omega) tail balance
    exact Or.inl ⟨tail,balance,
      actual_relative_nine_carry_block N k r q h g f e d
        rows center pAd pEnd pMap block⟩
  · obtain ⟨tail,balance⟩ := seven
    exact Or.inr (Or.inl ⟨tail,balance,
      actual_relative_seven_return N k r q h g f e d
        rows center pAd pEnd pMap before tail balance⟩)
  · obtain ⟨tail,balance⟩ := zero
    exact Or.inr (Or.inr (Or.inl ⟨tail,balance,
      actual_relative_high_zero_return N k r h g f e d
        rows center before tail balance⟩))
  · obtain ⟨tail,balance⟩ := low
    exact Or.inr (Or.inr (Or.inr ⟨tail,balance,
      actual_relative_low_nine_return N k r q h g f e d
        rows center pAd pEnd pMap before tail balance⟩))

/-- Whole A15 and every original actual-orbit/clock/first-hit/center field
remain first. The universal local implication applies in particular to
A15's SAME selected r; it selects no new row or global-first-high event. -/
def OriginalMixedReentrantAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  OriginalMixedBoundaryReturnsAt t L m k d e f g h p ∧
  (∀ i, i<W → PCarryCellAt W i q H) ∧
  (∀ r, r<k →
    InteriorReturnControl (L-1) r H G (columnSum f (L-1)) (columnSum e L) →
    ReentrantActualControl (L-1) k r q H G
      (columnSum f (L-1)) (columnSum e L) (columnSum d L))

theorem actual_mixed_reentrant_carries
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedReentrantAt t L m k d e f g h p := by
  have old := actual_mixed_boundary_returns t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_,?_⟩
  · intro i room
    exact actual_p_carry_cell ((L-1)-1) i
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      pAd pEnd pMap room
  · intro r before control
    exact actual_reentrant_control (L-1) k r
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      (columnSum g (L-1)) (columnSum f (L-1))
      (columnSum e L) (columnSum d L)
      given.post.1 given.center pAd pEnd pMap before control

end Direct196Overflow.AZeroMixedReentrantCarry
