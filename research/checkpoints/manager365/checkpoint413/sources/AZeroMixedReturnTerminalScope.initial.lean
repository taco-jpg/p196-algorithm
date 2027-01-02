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

/-- Exact projection path from the given A22 j. The existential indices below
are taken from that supplied record; they are not a replacement traversal. -/
def SelectedA22TerminalAt
    (N k start j i : Nat) (q h g f e d : Nat → Nat) : Prop :=
  SixNineReturnAttachedAt N k start j q h g f e d ∧ g (j+1)=16 ∧
  ∃ base a c,
    ((g (j+3)=9 ∧ base=j+4) ∨
      (g (j+3)=14 ∧ base=j+5 ∧
        LowSixAdvanceAt N k (j+4) q h g f e d)) ∧
    BoundedReturnAttachedAt N k start base q h g f e d ∧
    RelativeEscapePathAt N k base a q h g f e d ∧
    SynchronizedCarryInterval (N-1) start a q h ∧
    A20ReturnAttachedAt N k start a q h g f e d ∧
    a≤c ∧
    (∀ u, a≤u → u<c → ExtendedRelativeStepAt N k u q h g f e d) ∧
    InletClosedReturnAt N k start c q h g f e d ∧
    c≤i ∧
    (∀ u, c≤u → u<i → ReentrantStepAt N k u q h g f e d) ∧
    TerminalReturnAt N k start i q h g f e d

theorem actual_selected_a22_terminal
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (given : SixNineReturnAttachedAt N k start j q h g f e d)
    (selected : g (j+1)=16) :
    ∃ i, SelectedA22TerminalAt N k start j i q h g f e d := by
  obtain ⟨_advanced,alternatives⟩ := given.2 selected
  have selectedBase :
      ∃ base,
        ((g (j+3)=9 ∧ base=j+4) ∨
          (g (j+3)=14 ∧ base=j+5 ∧
            LowSixAdvanceAt N k (j+4) q h g f e d)) ∧
        BoundedReturnAttachedAt N k start base q h g f e d := by
    rcases alternatives with zero | low
    · exact ⟨j+4,Or.inl ⟨zero.1,rfl⟩,zero.2⟩
    · exact ⟨j+5,Or.inr ⟨low.1,rfl,low.2.1⟩,low.2.2⟩
  obtain ⟨base,choice,bounded⟩ := selectedBase
  obtain ⟨_old,a,path,history,continued⟩ := bounded
  obtain ⟨_prior,c,lower,extended,closed⟩ := continued
  obtain ⟨_consumed,i,ordered,reentrant,terminal⟩ := closed
  exact ⟨i,given,selected,base,a,c,choice,bounded,path,history,continued,
    lower,extended,closed,ordered,reentrant,terminal⟩

/-- Full original actual-orbit, first-hit, selected-row, clock and A22 guards.
The supplied uniform v is the witness inside the selected TerminalReturnAt.
The SixExit sibling remains outside this H7-specific proposition. -/
def GuardedOriginalH7At
    (t L m k r j i v : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  ClockedMixedCenterAt t L m k d e f g h p ∧
  OriginalMixedReturnAliasAt t L m k d e f g h p ∧
  r<k ∧
  HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
    (actualState L E r) ∧
  Balance (actualState W H r) 0 ∧ G (r+1)=12 ∧ G (r+3)=9 ∧
  SelectedA22TerminalAt (L-1) k (r+4) j i q H G F E D ∧
  NineSevenHistoryAt (L-1) k (r+4) i v q H G F E D

/-- This supplier only projects the existing r/j/i/v chain. It preserves the
SixExit sibling and proves the clock from the actual record. -/
theorem actual_guarded_original_terminal
    (t L m k r j : Nat) (d e f g h p : Nat → Nat)
    (original : OriginalMixedCenterAt t L m k d e f g h p)
    (parent : OriginalMixedReturnAliasAt t L m k d e f g h p)
    (before : r<k)
    (tail : HighZeroTail
      (actualState (L-1) (columnSum g (L-1)) r)
      (actualState (L-1) (columnSum f (L-1)) r)
      (actualState L (columnSum e L) r))
    (balance : Balance (actualState ((L-1)-1)
      (columnSum h ((L-1)-1)) r) 0)
    (twelve : columnSum g (L-1) (r+1)=12)
    (nine : columnSum g (L-1) (r+3)=9)
    (given : SixNineReturnAttachedAt (L-1) k (r+4) j
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      (columnSum g (L-1)) (columnSum f (L-1))
      (columnSum e L) (columnSum d L))
    (selected : columnSum g (L-1) (j+1)=16) :
    ∃ i,
      SelectedA22TerminalAt (L-1) k (r+4) j i
        (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
        (columnSum g (L-1)) (columnSum f (L-1))
        (columnSum e L) (columnSum d L) ∧
      ((∃ v, GuardedOriginalH7At t L m k r j i v d e f g h p) ∨
        SixThreeSynchronizationAt (L-1) k (r+4) i
          (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
          (columnSum g (L-1)) (columnSum f (L-1))
          (columnSum e L) (columnSum d L)) := by
  obtain ⟨i,supplied⟩ := actual_selected_a22_terminal
    (L-1) k (r+4) j (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given selected
  obtain ⟨_given,_selected,base,a,c,_choice,_bounded,_path,_history,
    _continued,_lower,_extended,_closed,_ordered,_reentrant,terminal⟩ := supplied
  refine ⟨i,supplied,?_⟩
  rcases terminal.2.2.2 with seven | six
  · obtain ⟨_tail,_balance,v,uniform⟩ := seven
    exact Or.inl ⟨v,actual_mixed_center_clocks t L m k d e f g h p original,
      parent,before,tail,balance,twelve,nine,supplied,uniform⟩
  · exact Or.inr six.2.2

/-- Exact four remaining H7-tail/center cases. tailMode=0 is the supplied
HighTail at v+1; tailMode=1 is the supplied SixLowTail at v+2. centerMode=0/1
is the actual outgoing p-center carry, with coefficient8/18 respectively.
Both SeventeenSevenReturnAt q9 alternatives remain inside the record. -/
def ActualH7CenterCaseAt
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  GuardedOriginalH7At t L m k r j i v d e f g h p ∧
  ((tailMode=0 ∧
      FourteenSevenReturnAt (L-1) k i v q H G F E D ∧
      SynchronizedCarryInterval W (r+4) (v+1) q H ∧
      ¬ InteriorReturnControl (L-1) (v+1) H G F E) ∨
    (tailMode=1 ∧
      SeventeenSevenReturnAt (L-1) k i v q H G F E D ∧
      (q v≠9 → SynchronizedCarryInterval W (r+4) (v+2) q H) ∧
      ¬ InteriorReturnControl (L-1) (v+2) H G F E)) ∧
  ((centerMode=0 ∧ q k=8 ∧ carry q (k+1)=0) ∨
    (centerMode=1 ∧ q k=18 ∧ carry q (k+1)=1))

theorem actual_guarded_h7_center_cases
    (t L m k r j i v : Nat) (d e f g h p : Nat → Nat)
    (given : GuardedOriginalH7At t L m k r j i v d e f g h p) :
    SynchronizedCarryInterval ((L-1)-1) (k-1) (k+1)
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1)) ∧
    (ActualH7CenterCaseAt 0 0 t L m k r j i v d e f g h p ∨
      ActualH7CenterCaseAt 0 1 t L m k r j i v d e f g h p ∨
      ActualH7CenterCaseAt 1 0 t L m k r j i v d e f g h p ∨
      ActualH7CenterCaseAt 1 1 t L m k r j i v d e f g h p) := by
  obtain ⟨clocked,_parent,_before,_tail,_balance,_twelve,_nine,
    _selected,uniform⟩ := given
  obtain ⟨_clock,finalPair,centers⟩ :=
    actual_final_center_pair t L m k d e f g h p clocked.1
  refine ⟨finalPair,?_⟩
  rcases uniform.2.2 with high | six
  · rcases centers with eight | eighteen
    · exact Or.inl ⟨given,Or.inl ⟨rfl,high⟩,Or.inl ⟨rfl,eight⟩⟩
    · exact Or.inr (Or.inl
        ⟨given,Or.inl ⟨rfl,high⟩,Or.inr ⟨rfl,eighteen⟩⟩)
  · rcases centers with eight | eighteen
    · exact Or.inr (Or.inr (Or.inl
        ⟨given,Or.inr ⟨rfl,six⟩,Or.inl ⟨rfl,eight⟩⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨given,Or.inr ⟨rfl,six⟩,Or.inr ⟨rfl,eighteen⟩⟩))

/-- UNRESOLVED. A proof of each instantiated (tailMode,centerMode) proposition
would eliminate that exact original guarded case. No such proof is asserted.

The HighTail branch already synchronizes through v+1. The SixLow branch
synchronizes through v+2 exactly under its retained q(v) != 9 condition;
the q(v)=9 branch is preserved literally. The full clock/first-hit/orbit
fields remain in GuardedOriginalH7At. The final two center cells synchronize
in both modes, so neither a terminal q9 alias nor a clock failure is available
merely from the local endpoint. No earlier-history necessity is claimed. -/
def OriginalH7CenterClosureNeeded (tailMode centerMode : Nat) : Prop :=
  ∀ (t L m k r j i v : Nat) (d e f g h p : Nat → Nat),
    ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p →
      False

end Direct196Overflow.AZeroMixedReturnTerminalScope
