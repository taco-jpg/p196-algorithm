import P196.UniformCapLeftTailDynamics.RootEightClosingTailFiniteCover
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneFinalFourEight

/-! The short closing alternative identifies the complete actual Q1 word.
Its final coefficient, forward carry and terminal suffix therefore supply
three additional necessary target guards. The canonical closing row,
original Q1 endpoints, both finite covers and complete maps are retained.
The long alternative is unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingShortOneAnnotatedCut
open ClosingTailFiniteCover PhaseOneFinalFourEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailGuardedShortFiniteCover

def ClosingShortTargetGuard (Y : List Nat) : Bool :=
  decide ((Y.reverse.headD 0=4 ∨ Y.reverse.headD 0=8) ∧
    exitCarry Y 1=0 ∧ terminal16ExactPrefixPossible Y 4 1=true)

def ClosingGuardedShortRowPossible (Y : List Nat) (row : EndpointRow) : Bool :=
  ClosingShortRowPossible Y row && ClosingShortTargetGuard Y

def ClosingGuardedFinitePossible
    (oneRow : EndpointRow) (shortRows longRows : List EndpointRow) : Bool :=
  (decide (oneRow.2.1=0 ∧ oneRow.2.2=0) &&
      shortRows.any (ClosingGuardedShortRowPossible oneRow.1)) ||
    longRows.any ClosingLongRowPossible

theorem closing_short_target_guard_of_whole
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hShort : ClosingNineWholeMap Q Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingNineWholeMap Q Y ∧
      (Y.reverse.headD 0=4 ∨ Y.reverse.headD 0=8) ∧
      exitCarry Y 1=0 ∧ terminal16ExactPrefixPossible Y 4 1=true ∧
      ClosingShortTargetGuard Y=true := by
  have hLastQ : (Q 1).reverse.headD 0=4 ∨ (Q 1).reverse.headD 0=8 := by
    obtain ⟨_,P,hP⟩ := phase1_final_four_eight Q B n hWhole.1.1
    rcases hP with ⟨hP,_⟩ | ⟨hP,_⟩
    · left
      rw [hP]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.headD_cons]
    · right
      rw [hP]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.headD_cons]
  have hLast : Y.reverse.headD 0=4 ∨ Y.reverse.headD 0=8 := by
    simpa only [hShort.target_whole_word] using hLastQ
  have hForward : exitCarry Y 1=0 := by
    simpa only [hShort.target_whole_word] using hWhole.1.1.2.2.one_forward
  have hYBound : bounded Y := by
    simpa only [hShort.target_whole_word] using hWhole.1.1.2.2.one_bounded
  have hBound : bounded (Y++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hYBound x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      decide
  have hState : Terminal16State (Y++[10]) 4 := by
    simpa only [hShort.target_whole_word] using hWhole.2.one_short_terminal
  have hPort : (1 : Nat)=exitCarry ([10] : List Nat).reverse 1 := rfl
  have hCheck : terminal16ExactPrefixPossible Y 4 1=true :=
    terminal16_exact_prefix_possible_of_state Y [10] 4 1 hBound hState hPort
  have hGuard : ClosingShortTargetGuard Y=true := by
    unfold ClosingShortTargetGuard
    exact decide_eq_true ⟨hLast,hForward,hCheck⟩
  exact ⟨hWhole,hShort,hLast,hForward,hCheck,hGuard⟩

theorem closing_tail_guarded_finite_alternatives
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧
      exitCarry (ClosingTail Q).reverse 1=0 ∧ ClosingCanonicalHeadRows Q ∧
      ((ClosingNineWholeMap Q Y ∧ ClosingShortOneAnnotation Q Y ∧
          (ClosingTail Q,1,0)∈shortRows ∧
          ClosingShortRowPossible Y (ClosingTail Q,1,0)=true ∧
          ClosingShortTargetGuard Y=true ∧
          ClosingGuardedShortRowPossible Y (ClosingTail Q,1,0)=true) ∨
       (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
          Q 1=Y++(Q 1).drop 10 ∧
          ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] ∧
          ClosingTailEndpoint Q 10∈longRows ∧
          ClosingLongRowPossible (ClosingTailEndpoint Q 10)=true)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_finite_alternatives Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  refine ⟨hParent,hNine,hForward,hReverse,hHeads,?_⟩
  rcases hCases with ⟨hShort,hOne,hMember,hCheck⟩ |
      ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩
  · obtain ⟨_,_,hLast,hOneForward,hOneCheck,hGuard⟩ :=
      closing_short_target_guard_of_whole Q B Y n hWhole hShort
    have hGuarded : ClosingGuardedShortRowPossible Y (ClosingTail Q,1,0)=true := by
      calc
        ClosingGuardedShortRowPossible Y (ClosingTail Q,1,0) =
            (ClosingShortRowPossible Y (ClosingTail Q,1,0) &&
              ClosingShortTargetGuard Y) := rfl
        _ = (true && ClosingShortTargetGuard Y) :=
          congrArg (fun v : Bool => v && ClosingShortTargetGuard Y) hCheck
        _ = (true && true) := congrArg (fun v : Bool => true && v) hGuard
        _ = true := rfl
    exact Or.inl ⟨hShort,hOne,hMember,hCheck,hGuard,hGuarded⟩
  · exact Or.inr ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩

theorem closing_tail_guarded_finite_possible_of_whole
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧
      ClosingGuardedFinitePossible (ClosingActualOneRow Q) shortRows longRows=true := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_guarded_finite_alternatives Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  refine ⟨hParent,?_⟩
  rcases hCases with ⟨hShort,hOne,hMember,hBaseCheck,hGuard,hCheck⟩ |
      ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩
  · have hPair :
        decide ((ClosingActualOneRow Q).2.1=0 ∧
          (ClosingActualOneRow Q).2.2=0)=true :=
      decide_eq_true ⟨hOne.source_endpoint_zero,hOne.image_endpoint_zero⟩
    have hAny :
        shortRows.any (ClosingGuardedShortRowPossible (ClosingActualOneRow Q).1)=true := by
      apply List.any_eq_true.mpr
      refine ⟨(ClosingTail Q,1,0),hMember,?_⟩
      change ClosingGuardedShortRowPossible ((Q 1).take 10) (ClosingTail Q,1,0)=true
      rw [hTake]
      exact hCheck
    unfold ClosingGuardedFinitePossible
    rw [hPair,hAny]
    exact Bool.true_or _
  · have hAny : longRows.any ClosingLongRowPossible=true :=
      List.any_eq_true.mpr ⟨ClosingTailEndpoint Q 10,hMember,hCheck⟩
    unfold ClosingGuardedFinitePossible
    rw [hAny]
    exact Bool.or_true _

theorem closing_tail_guarded_finite_possible_at_actual_row
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (oneRow : EndpointRow) (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hRow : ClosingActualOneRow Q=oneRow)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧ ClosingActualOneRow Q=oneRow ∧
      ClosingGuardedFinitePossible oneRow shortRows longRows=true := by
  obtain ⟨hParent,hPossible⟩ :=
    closing_tail_guarded_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  exact ⟨hParent,hRow,by simpa only [hRow] using hPossible⟩

theorem closing_tail_guarded_rejected_by_finite_check
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows)
    (hReject :
      ClosingGuardedFinitePossible (ClosingActualOneRow Q) shortRows longRows=false) :
    False := by
  have hPossible :=
    (closing_tail_guarded_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover).2
  rw [hPossible] at hReject
  cases hReject

#print axioms UniformCapLeftTailDynamics.ClosingTailGuardedShortFiniteCover.closing_short_target_guard_of_whole
#print axioms UniformCapLeftTailDynamics.ClosingTailGuardedShortFiniteCover.closing_tail_guarded_finite_alternatives
#print axioms UniformCapLeftTailDynamics.ClosingTailGuardedShortFiniteCover.closing_tail_guarded_finite_possible_of_whole
#print axioms UniformCapLeftTailDynamics.ClosingTailGuardedShortFiniteCover.closing_tail_guarded_finite_possible_at_actual_row
#print axioms UniformCapLeftTailDynamics.ClosingTailGuardedShortFiniteCover.closing_tail_guarded_rejected_by_finite_check
end ClosingTailGuardedShortFiniteCover
end UniformCapLeftTailDynamics
