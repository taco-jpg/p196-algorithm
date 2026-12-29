import P196.UniformCapLeftTailDynamics.RootEightClosingOriginalOneEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightClosingTerminalFilteredCoverage

/-! Finite compatibility consumers for the same original and closing words.
The complete terminal cover is a premise. Original source/image endpoints
remain attached to the same Q1 cut; the synthetic short origin is retained.
No inverse or checker is evaluated by these generic proofs.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingTenSameZeroOrigin ClosingOriginalOneEndpointCompatibility
open ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOriginalEndpointFiniteCover

def closingOriginalFinitePossible
    (original : EndpointRow) (rows : List EndpointRow) : Bool :=
  rows.any (fun row =>
    ClosingLongRowPossible row && closingOriginalEndpointPossible original row)

theorem closing_ten_original_finite_witness
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ClosingTerminalCover Y [] rows) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧ exitCarry (ClosingTail Q).reverse 1=0 ∧
      ClosingCanonicalHeadRows Q ∧
      ∃ row : EndpointRow, row∈ClosingTerminalRows Y [] ∧ row∈rows ∧
        ClosingLongRowPossible row=true ∧ ClosingRowZeroOrigin Q row ∧
        closingOriginalEndpointPossible (OriginalOneEndpoint Q 10) row=true ∧
        ((ClosingNineWholeMap Q Y ∧ ClosingSyntheticTenMap Q Y ∧
            row=ClosingSyntheticRow Q) ∨
         (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
            Q 1=Y++(Q 1).drop 10 ∧ row=ClosingTailEndpoint Q 10)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hLong,
      hZero,hCompatible,hOrigin⟩ :=
    closing_ten_original_endpoint_compatibility Q B Y n hWhole hY hTake
  exact ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,
    hCover row hMember,hLong,hZero,hCompatible,hOrigin⟩

theorem closing_ten_original_finite_possible
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ClosingTerminalCover Y [] rows) :
    ClosingOpeningWholeState Q B n ∧
      closingOriginalFinitePossible (OriginalOneEndpoint Q 10) rows=true := by
  obtain ⟨hParent,_,_,_,_,row,_,hMember,hLong,_,hCompatible,_⟩ :=
    closing_ten_original_finite_witness Q B Y n rows hWhole hY hTake hCover
  refine ⟨hParent,?_⟩
  change rows.any (fun row => ClosingLongRowPossible row &&
    closingOriginalEndpointPossible (OriginalOneEndpoint Q 10) row)=true
  apply List.any_eq_true.mpr
  refine ⟨row,hMember,?_⟩
  rw [hLong,hCompatible]
  rfl

theorem closing_ten_original_finite_possible_at_row
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (original : EndpointRow) (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hOriginal : OriginalOneEndpoint Q 10=original)
    (hCover : ClosingTerminalCover Y [] rows) :
    ClosingOpeningWholeState Q B n ∧ OriginalOneEndpoint Q 10=original ∧
      closingOriginalFinitePossible original rows=true := by
  obtain ⟨hParent,hPossible⟩ :=
    closing_ten_original_finite_possible Q B Y n rows hWhole hY hTake hCover
  exact ⟨hParent,hOriginal,by simpa only [hOriginal] using hPossible⟩

theorem closing_ten_original_rejected_by_finite_compatibility
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (original : EndpointRow) (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hOriginal : OriginalOneEndpoint Q 10=original)
    (hCover : ClosingTerminalCover Y [] rows)
    (hReject : closingOriginalFinitePossible original rows=false) :
    False := by
  have hPossible :=
    (closing_ten_original_finite_possible_at_row Q B Y n original rows
      hWhole hY hTake hOriginal hCover).2.2
  rw [hPossible] at hReject
  cases hReject

end ClosingOriginalEndpointFiniteCover
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingOriginalEndpointFiniteCover.closing_ten_original_finite_witness
#print axioms UniformCapLeftTailDynamics.ClosingOriginalEndpointFiniteCover.closing_ten_original_finite_possible
#print axioms UniformCapLeftTailDynamics.ClosingOriginalEndpointFiniteCover.closing_ten_original_finite_possible_at_row
#print axioms UniformCapLeftTailDynamics.ClosingOriginalEndpointFiniteCover.closing_ten_original_rejected_by_finite_compatibility
