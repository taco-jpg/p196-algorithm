import P196.CapActualFirstHitFirstFamilyZeroSixthLink

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneGrowthFirstHitNine
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenSelectedSeventhOriginal
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
open Actual196SixThirteenOneNineFirstFamily
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitFirstFamilyZeroSixthLink

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback
example
    (tau W F L n : Nat) (g final r : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : SelectedSeventhActualAncestors (tau-28) L n r) :
    SelectedFirstFamilyOriginalPullback tau W F (tau-28) L n g final r := by
  exact @CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback tau W F L n g final r segment0 old

#print CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback
#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback

#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link
example
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s := by
  exact @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link tau W F P V R S v g final p c s segment0 old

#print CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link
#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link

#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance
example
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K,
      IncomingSeventeenC2BOneHighReturnSuccessor tau W F K g final p ∧
      (∀ (P V R S v : Nat) (a c s : Nat → Nat),
        FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v a c s →
        OriginalFirstHitFirstFamilyLink tau W F P V R S v g final a c s) := by
  exact @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance tau W F g final segment0

#print CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance
#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance

#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link
example
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K, FirstHitSameFirstFamilyLink tau W F K g final p := by
  exact @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link tau W F g final segment0

#print CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link
#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link

#check @CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback
#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link
#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance
#check @CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link
