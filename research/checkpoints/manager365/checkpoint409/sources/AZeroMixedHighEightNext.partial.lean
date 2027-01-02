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

end Direct196Overflow.AZeroMixedHighEightNext
