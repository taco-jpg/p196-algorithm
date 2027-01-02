import P196.Direct196Overflow.AZeroMixedReturnAlias
import P196.Direct196Overflow.AZeroMixedCenterPhysicalModel
import P196.Direct196Overflow.AZeroMixedCenterActualClockObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The saved physical model is not a model of the guarded A21/A22 return:
its G(r+1)=12 premise fails at every r before the retained center, and its
width is incompatible with the actual late-clock conjunction.

The exact final two p cells below synchronize under either retained center
mode. This is a conditional compatibility consequence of the original record,
not an actual196 example, center exclusion, or proof that older history is
necessary. The final four center-closing propositions are explicitly unresolved.
No new physical model, tail transition, width search or native run is introduced.
-/
namespace Direct196Overflow.AZeroMixedReturnTerminalScope

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroFirstHighHPredecessor
open Direct196Overflow.AZeroFirstHighHeadEightRoute
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCenterPhysicalModel
open Direct196Overflow.AZeroMixedBoundaryReturns
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedRelativeNine
open Direct196Overflow.AZeroMixedLowSixNext
open Direct196Overflow.AZeroMixedHighEightNext
open Direct196Overflow.AZeroMixedOneThreeEscape
open Direct196Overflow.AZeroMixedEscapeReentry
open Direct196Overflow.AZeroMixedReturnAlias
open Direct196Overflow.AZeroHighSevenTransfer

set_option autoImplicit false
set_option Elab.async false

theorem saved_model_selected_center_column :
    exampleColumns 2 12=14 := by
  obtain ⟨b,K,lower,ordered,room,odd,_prior,_run,atHigh,_rest⟩ :=
    example_post.2.2
  have selected : K=12 := by omega
  simpa only [selected] using atHigh

theorem saved_model_no_twelve_trigger
    (r : Nat) (before : r<12) :
    exampleColumns 2 (r+1)≠12 := by
  intro twelve
  by_cases strict : r+1<12
  · have small := example_prior_small (r+1) strict
    omega
  · have atCenter : r+1=12 := by omega
    have fourteen := saved_model_selected_center_column
    rw [atCenter] at twelve
    omega

theorem saved_model_no_original_center (t : Nat) :
    ¬ OriginalMixedCenterAt t 27 5 12
      (exampleDigits 5) (exampleDigits 4) (exampleDigits 3)
      (exampleDigits 2) (exampleDigits 1) (exampleDigits 0) := by
  intro original
  obtain ⟨_whole,_late,age,widthUpper,_widthLower⟩ :=
    actual_mixed_center_clocks t 27 5 12
      (exampleDigits 5) (exampleDigits 4) (exampleDigits 3)
      (exampleDigits 2) (exampleDigits 1) (exampleDigits 0) original
  omega

theorem saved_model_scope :
    (PhysicalWindow exampleValue exampleWidth exampleDigits ∧
      MixedPhysicalFrontier 26 5 12 (exampleColumns 0) (exampleColumns 1)
        (exampleColumns 2) (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) ∧
      HeadEightCenterGapAt 26 5 12 (exampleColumns 0) (exampleColumns 1) ∧
      carry (exampleColumns 0) 12=1 ∧ exampleColumns 0 12=8) ∧
    (∀ r, r<12 → exampleColumns 2 (r+1)≠12) ∧
    (∀ t, ¬ OriginalMixedCenterAt t 27 5 12
      (exampleDigits 5) (exampleDigits 4) (exampleDigits 3)
      (exampleDigits 2) (exampleDigits 1) (exampleDigits 0)) := by
  exact ⟨exact_physical_obstruction,saved_model_no_twelve_trigger,
    saved_model_no_original_center⟩

/-- Both true p-center modes have two genuine nonneutral final cells.
The reflected carry indices are the original width indices. -/
theorem actual_final_center_pair
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    let W := (L-1)-1
    let q := columnSum p W
    let H := columnSum h W
    ClockedMixedCenterAt t L m k d e f g h p ∧
    SynchronizedCarryInterval W (k-1) (k+1) q H ∧
    ((q k=8 ∧ carry q (k+1)=0) ∨
      (q k=18 ∧ carry q (k+1)=1)) := by
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  change ClockedMixedCenterAt t L m k d e f g h p ∧
    SynchronizedCarryInterval W (k-1) (k+1) q H ∧
    ((q k=8 ∧ carry q (k+1)=0) ∨
      (q k=18 ∧ carry q (k+1)=1))
  have predecessor : HCenterPreviousAt (L-1) k q H := given.gap.1
  obtain ⟨width,pAd,pEnd,pMap,_accepts,_terminal,incoming,outCap,
    centerValue,_center,previousLower,_previousCap,_previousEquation,
    _symmetric,afterCarry,_ports⟩ := predecessor
  have positive : 0<k := by
    have lower := given.gap.2.1
    omega
  have widthW : W=2*k+1 := by dsimp only [W]; omega
  have previousRoom : k-1<W := by omega
  have centerRoom : k<W := by omega
  have previousCell := actual_p_carry_cell W (k-1) q H
    pAd pEnd pMap previousRoom
  have centerCell := actual_p_carry_cell W k q H pAd pEnd pMap centerRoom
  have previousNonNine : q (k-1)≠9 := by omega
  have centerNonNine : q k≠9 := by omega
  have previousCross : carry q ((k-1)+1)=carry q (W-(k-1)) := by
    rw [show (k-1)+1=k by omega,show W-(k-1)=k+2 by omega]
    omega
  have centerCross : carry q (k+1)=carry q (W-k) := by
    rw [show W-k=k+1 by omega]
  have synchronized : SynchronizedCarryInterval W (k-1) (k+1) q H := by
    intro i lower upper
    have alternatives : i=k-1 ∨ i=k := by omega
    rcases alternatives with previous | center
    · subst i
      refine ⟨previousCell,previousNonNine,previousCross,?_⟩
      intro _nextRoom
      obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
        _forward,_backward,equation,_choices⟩ := previousCell
      have nextIndex : (k-1)+1=k := by omega
      have afterIndex : (k-1)+2=k+1 := by omega
      have outerIndex : W-(k-1)=k+2 := by omega
      have innerIndex : W-1-(k-1)=k+1 := by omega
      rw [nextIndex,outerIndex,innerIndex,incoming,afterCarry] at equation
      rw [nextIndex,afterIndex,incoming]
      omega
    · subst i
      refine ⟨centerCell,centerNonNine,centerCross,?_⟩
      intro impossible
      omega
  refine ⟨actual_mixed_center_clocks t L m k d e f g h p given,
    synchronized,?_⟩
  rcases given.gap.2.2.2.2 with eight | eighteen
  · exact Or.inl ⟨eight.1,eight.2.1⟩
  · exact Or.inr ⟨eighteen.1,eighteen.2.1⟩

end Direct196Overflow.AZeroMixedReturnTerminalScope
