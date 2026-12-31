import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.EighthBoundaryTrace

/-!
SOURCE_ONLY_UNCOMPILED.
Four actual seven-prefix families cannot have coefficient7 equal to9.
All127 raw three-step paths are retained:124 empty eighth projections
with final allowed=[9], plus3 original4194 oldest-prefix exclusions.
Only saved rows are used; no new inverse or orbit enumeration.
-/
namespace Direct196Overflow.COneAOneG42FourConditionalNineCaps
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42ConditionalPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def familyHead (variant : Fin 4) : List Nat :=
  if variant.val=0 then [14,2,8,9,4,12,17] else if variant.val=1 then [14,11,8,9,4,3,17] else if variant.val=2 then [14,11,8,18,4,12,17] else [14,11,17,18,13,12,17]

def recordedBlocks (variant : Fin 4) : List (List (List Nat)) :=
  if variant.val=0 then [[[1,15,5,5,17,15,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,7,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,4,16,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,7,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,7,13,16,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,7,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,4,16,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,7,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,8,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,8,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,8,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,8,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,17,4,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,17,4,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,17,13,4],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]],[[12,16,13,16,17,13,13],[3,10,11,11,15,12,8],[7,1,4,4,12,5,18],[14,2,8,9,4,12,17]]] else if variant.val=1 then [[[1,16,7,15,14,14,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,6,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,6,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,6,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,6,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,15,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,15,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,15,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,4,15,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,6,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,6,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,6,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,6,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,15,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,15,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,15,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,7,13,15,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,6,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,6,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,6,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,6,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,15,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,15,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,15,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,4,15,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,6,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,6,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,6,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,6,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,15,4,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,15,4,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,15,13,4],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]],[[12,18,16,13,15,13,13],[3,12,16,11,10,10,8],[7,5,14,4,2,1,18],[14,11,8,9,4,3,17]]] else if variant.val=2 then [[[1,16,7,16,17,5,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,9,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,9,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,18,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,18,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,18,12,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,6,18,12,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,15,18,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,15,18,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,15,18,12,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,7,15,18,12,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,9,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,9,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,18,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,18,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,18,12,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,6,18,12,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,15,18,3,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,15,18,3,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,15,18,12,5],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]],[[12,18,16,15,18,12,14],[3,12,16,13,15,12,8],[7,5,14,8,12,5,18],[14,11,8,18,4,12,17]]] else [[[12,18,18,18,8,4,4],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,8,4,13],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,8,13,4],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,8,13,13],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,17,4,4],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,17,4,13],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,17,13,4],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]],[[12,18,18,18,17,13,13],[3,12,18,18,17,12,8],[7,5,18,18,16,5,18],[14,11,17,18,13,12,17]]]

set_option maxHeartbeats 0 in
private theorem all_raw_paths_checked :
    ∀ variant : Fin 4,
      (fastPrefixPredecessors (familyHead variant)).all (fun a =>
        (fastPrefixPredecessors a).all (fun b =>
          (fastPrefixPredecessors b).all (fun c =>
            decide ([c,b,a,familyHead variant] ∈ recordedBlocks variant)))) = true := by
  decide +kernel

theorem cached_tree_coverage (variant : Fin 4) (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors (familyHead variant))
    (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,familyHead variant] ∈ recordedBlocks variant := by
  have checkA := (List.all_eq_true.mp (all_raw_paths_checked variant)) a ha
  have checkB := (List.all_eq_true.mp checkA) b hb
  exact of_decide_eq_true ((List.all_eq_true.mp checkB) c hc)

set_option maxHeartbeats 0 in
private theorem all_recorded_cases :
    ∀ variant : Fin 4,
      (recordedBlocks variant).all (fun hs =>
        decide (¬ (lookupC Agent124.FwdW3.fset
            (SevenColumn.Certificate.wordCode ((hs.getD 0 []).take 3))).isSome = true ∨
          propagate hs [9]=[])) = true := by
  decide +kernel

theorem recorded_case (variant : Fin 4) (a b c : List Nat)
    (member : [c,b,a,familyHead variant] ∈ recordedBlocks variant) :
    ¬ Mem Agent124.FwdW3.fset (c.take 3) ∨
      propagate [c,b,a,familyHead variant] [9]=[] := by
  change ¬ (lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (c.take 3))).isSome = true ∨
    propagate [c,b,a,familyHead variant] [9]=[]
  exact of_decide_eq_true ((List.all_eq_true.mp (all_recorded_cases variant))
    [c,b,a,familyHead variant] member)

set_option maxHeartbeats 0 in
private theorem family_fields :
    ∀ variant : Fin 4,
      (familyHead variant).getD 0 0=14 ∧
      ((familyHead variant).getD 1 0=2 ∨ (familyHead variant).getD 1 0=11) ∧
      ((familyHead variant).getD 2 0=8 ∨ (familyHead variant).getD 2 0=17) ∧
      ((familyHead variant).getD 3 0=9 ∨ (familyHead variant).getD 3 0=18) ∧
      ((familyHead variant).getD 4 0=4 ∨ (familyHead variant).getD 4 0=13) ∧
      ((familyHead variant).getD 5 0=3 ∨ (familyHead variant).getD 5 0=12) ∧
      (familyHead variant).getD 6 0=17 := by
  decide +kernel

private theorem fourteen_columns_of_head
    (variant : Fin 4) (q : Nat → Nat) (n : Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=familyHead variant) : 14≤n := by
  by_cases large : 14≤n
  · exact large
  obtain ⟨f0,f1,f2,f3,f4,f5,f6⟩ := family_fields variant
  have h0 : q 0=14 := by
    rw [show q 0=(familyHead variant).getD 0 0 from
      congrArg (fun w : List Nat => w.getD 0 0) head]
    exact f0
  have h1 : q 1=2 ∨ q 1=11 := by
    rw [show q 1=(familyHead variant).getD 1 0 from
      congrArg (fun w : List Nat => w.getD 1 0) head]
    exact f1
  have h2 : q 2=8 ∨ q 2=17 := by
    rw [show q 2=(familyHead variant).getD 2 0 from
      congrArg (fun w : List Nat => w.getD 2 0) head]
    exact f2
  have h3 : q 3=9 ∨ q 3=18 := by
    rw [show q 3=(familyHead variant).getD 3 0 from
      congrArg (fun w : List Nat => w.getD 3 0) head]
    exact f3
  have h4 : q 4=4 ∨ q 4=13 := by
    rw [show q 4=(familyHead variant).getD 4 0 from
      congrArg (fun w : List Nat => w.getD 4 0) head]
    exact f4
  have h5 : q 5=3 ∨ q 5=12 := by
    rw [show q 5=(familyHead variant).getD 5 0 from
      congrArg (fun w : List Nat => w.getD 5 0) head]
    exact f5
  have h6 : q 6=17 := by
    rw [show q 6=(familyHead variant).getD 6 0 from
      congrArg (fun w : List Nat => w.getD 6 0) head]
    exact f6
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨
      n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,h0] at symmetric
    rcases h2 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,h0] at symmetric
    rcases h3 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,h0] at symmetric
    rcases h4 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,h0] at symmetric
    rcases h5 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,h0,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,h6] at symmetric
    rcases h1 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=5 by omega] at symmetric
    rcases h3 with case0 | case0 <;> rcases h5 with case1 | case1 <;> omega
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,h6] at symmetric
    rcases h3 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,h6] at symmetric
    rcases h4 with case0 | case0 <;> omega
  · have symmetric := ad.2.2.2.1 5 (by omega)
    rw [show n-1-5=6 by omega,h6] at symmetric
    rcases h5 with case0 | case0 <;> omega
  · have center := ad.2.2.2.2 6 (by omega) (by omega)
    rw [h6] at center
    omega

theorem actual_four_heads_eighth_ne_nine
    (variant : Fin 4) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=familyHead variant) :
    columnSum d n 7≠9 := by
  intro nine
  obtain ⟨e,W,canE,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have adD := canonical_admissible _ _ _ can
  have room : 14≤n :=
    fourteen_columns_of_head variant (columnSum d n) n (by omega) adD head
  have clock : 21≤t := by omega
  obtain ⟨a,nA,canA,widthA,sevenA,adA,memberA,stepA⟩ :=
    reuseG42ConditionalPrevious[previous_with_fast_head] t n d (familyHead variant)
      (by omega) (by omega) can head
  obtain ⟨b,nB,canB,widthB,sevenB,adB,memberB,stepB⟩ :=
    reuseG42ConditionalPrevious[previous_with_fast_head] (t-1) nA a
      (wordPrefix (columnSum a nA) 7) (by omega) (by omega) canA rfl
  obtain ⟨c,nC,canC,widthC,sevenC,adC,memberC,stepC⟩ :=
    reuseG42ConditionalPrevious[previous_with_fast_head] ((t-1)-1) nB b
      (wordPrefix (columnSum b nB) 7) (by omega) (by omega) canB rfl
  have coverage := cached_tree_coverage variant
    (wordPrefix (columnSum a nA) 7) (wordPrefix (columnSum b nB) 7)
    (wordPrefix (columnSum c nC) 7) memberA memberB memberC
  rcases recorded_case variant _ _ _ coverage with rejected | empty
  · have earlierMember :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (((t-1)-1)-1) nC c canC (by omega)).2
    change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3) at rejected
    exact rejected earlierMember
  · have emptyActual :
        propagate [wordPrefix (columnSum c nC) 7,wordPrefix (columnSum b nB) 7,
          wordPrefix (columnSum a nA) 7,wordPrefix (columnSum d n) 7] [9]=[] := by
      rw [head]
      exact empty
    have trace : PhysicalTrace nC (columnSum c nC)
        [wordPrefix (columnSum b nB) 7,wordPrefix (columnSum a nA) 7,
          wordPrefix (columnSum d n) 7] (columnSum d n) := by
      refine ⟨by omega,adC,nB,columnSum b nB,stepC.1,stepC.2,rfl,?_⟩
      refine ⟨by omega,adB,nA,columnSum a nA,stepB.1,stepB.2,rfl,?_⟩
      refine ⟨by omega,adA,n,columnSum d n,stepA.1,stepA.2,rfl,?_⟩
      rfl
    have permitted : columnSum d n 7 ∈ [9] := by
      simpa only [List.mem_singleton] using nine
    exact physical_trace_empty_impossible nC (columnSum c nC)
      [wordPrefix (columnSum b nB) 7,wordPrefix (columnSum a nA) 7,
        wordPrefix (columnSum d n) 7] (columnSum d n)
      trace [9] permitted emptyActual

#print axioms familyHead
#print axioms recordedBlocks
#print axioms cached_tree_coverage
#print axioms recorded_case
#print axioms actual_four_heads_eighth_ne_nine
end Direct196Overflow.COneAOneG42FourConditionalNineCaps
