import P196.CapActualFirstHitFirstFamilyZeroSixthLink
import P196.CapActualFifteenNineTwelveSelectedNinePredecessorHistory

/-!
Attach the accepted selected-Nine ancestry to the original FirstHit entrance.
The whole original FirstHit link and every accepted old ancestry record remain.
The two global callbacks refer only to canonical representations of the SAME
actual196 values at the fixed original times. They retain the original terminal
GrowingLow condition at tau-1; no earlier GrowingLow or shifted FirstHitSegment
is introduced. All nineteen retained predecessor words remain open.
This module composes accepted interfaces and carries no new scalar or inverse
enumeration credit.
-/
namespace CapActualFirstHitSelectedNineGlobalLink

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFifteenNineTwelveSelectedNinePredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The original segment is retained literally. The future is expressed from
the value of the supplied SAME actual ancestor, with its exact original offset.
This record is not a new FirstHitSegment based at a different actual196 time. -/
def OriginalFutureAtSameAncestor
    (tau W F t L k : Nat) (g final d : Nat → Nat) : Prop :=
  FirstHitSegment tau W F g final ∧
  Canonical (orbit 196 t) d L ∧ t+k=tau ∧ 0<k ∧
  Canonical (orbit (value d L) (k-1)) g W ∧
  Canonical (orbit (value d L) k) final F ∧
  (∀ j, j≤k → ¬ Palindrome (orbit (value d L) j)) ∧
  Palindrome (orbit (value d L) (k+1)) ∧
  GrowingLow (columnSum g W) W

/-- Exact composition of the accepted orbit_add identity with the original
canonical rows and first-hit fields. No new orbit-occurrence assertion is used. -/
theorem original_first_hit_future_at_same_ancestor
    (tau W F t L k : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hd : Canonical (orbit 196 t) d L)
    (time0 : t+k=tau) (hk : 0<k) :
    OriginalFutureAtSameAncestor tau W F t L k g final d := by
  have hvalue : value d L=orbit 196 t := hd.2.2.2
  have hincoming := segment0.incoming
  have htimeIncoming : tau-1=t+(k-1) := by omega
  rw [htimeIncoming,LychrelCertificates.orbit_add,← hvalue] at hincoming
  have hfinal := segment0.final_source
  rw [← time0,LychrelCertificates.orbit_add,← hvalue] at hfinal
  have hpalindrome := segment0.first_palindrome
  have htimePalindrome : tau+1=t+(k+1) := by omega
  rw [htimePalindrome,LychrelCertificates.orbit_add,← hvalue] at hpalindrome
  refine ⟨segment0,hd,time0,hk,hincoming,hfinal,?_,hpalindrome,
    (first_hit_k1_entry_restrictions tau W F g final segment0).low_output⟩
  intro j hj
  have hnot := segment0.no_earlier_palindrome (t+j) (by omega)
  rw [LychrelCertificates.orbit_add,← hvalue] at hnot
  exact hnot

private theorem same_zero_sixth_selected_history
    (t L T : Nat) (d : Nat → Nat)
    (old : ZeroSixthGrowingHistory t L T d) :
    CZeroSelectedNinePredecessorActualHistory t L T d := by
  have h1 := Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third
    t L T d old
  have h2 := Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head
    t L T d h1
  have h3 := Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth
    t L T d h2
  have h4 := Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual
    t L T d h3
  have h5 := Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_actual
    t L T d h4
  have h6 := Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual
    t L T d h5
  have h7 := Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_actual
    t L T d h6
  have h8 := Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_actual
    t L T d h7
  have h9 := Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual
    t L T d h8
  have h10 := Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual
    t L T d h9
  have h11 := Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual
    t L T d h10
  exact refine_c_zero_selected_nine_predecessor_actual t L T d h11

/-- Both complete old histories remain. The callbacks apply to the very same
actual values at the selected Nine time and its predecessor time; canonical
representations may vary, but neither the actual orbit nor the time can vary.
The accepted ancestry record retains all conditional arms and all nineteen
predecessors. No assertion says that every first-hit segment has this branch. -/
def OriginalFirstHitSelectedNineZeroHistory
    (tau W F t L T : Nat) (g final d : Nat → Nat) : Prop :=
  ZeroSixthGrowingHistory t L T d ∧
  CZeroSelectedNinePredecessorActualHistory t L T d ∧
  OriginalFutureAtSameAncestor tau W F t L 35 g final d ∧
  ((t-9)+44=tau) ∧ ((t-10)+45=tau) ∧
  (∀ (M : Nat) (q : Nat → Nat),
    Canonical (orbit 196 (t-9)) q M →
    OriginalFutureAtSameAncestor tau W F (t-9) M 44 g final q) ∧
  (∀ (N : Nat) (p : Nat → Nat),
    Canonical (orbit 196 (t-10)) p N →
    OriginalFutureAtSameAncestor tau W F (t-10) N 45 g final p)

theorem refine_original_first_hit_selected_nine_zero
    (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d)
    (time0 : t+35=tau) :
    OriginalFirstHitSelectedNineZeroHistory tau W F t L T g final d := by
  have hselected := same_zero_sixth_selected_history t L T d old
  have htau : 100≤tau := by
    by_cases hsmall : tau+1≤100
    · exact False.elim
        (Lychrel196.no_palindrome_through_100 (tau+1) hsmall segment0.first_palindrome)
    · omega
  have htimeNine : (t-9)+44=tau := by omega
  have htimePredecessor : (t-10)+45=tau := by omega
  have hzero := original_first_hit_future_at_same_ancestor
    tau W F t L 35 g final d segment0 old.1 time0 (by decide)
  refine ⟨old,hselected,hzero,htimeNine,htimePredecessor,?_,?_⟩
  · intro M q hq
    exact original_first_hit_future_at_same_ancestor
      tau W F (t-9) M 44 g final q segment0 hq htimeNine (by decide)
  · intro N p hp
    exact original_first_hit_future_at_same_ancestor
      tau W F (t-10) N 45 g final p segment0 hp htimePredecessor (by decide)

/-- The only entrance premise is still the original FirstHitSegment. Its
already-selected ZeroSixth callback can be passed directly to this additional
callback; all original guards and all original existential witnesses remain
inside the complete previous record. -/
def FirstHitSelectedNineGlobalLink
    (tau W F K : Nat) (g final p : Nat → Nat) : Prop :=
  FirstHitSameFirstFamilyLink tau W F K g final p ∧
  (∀ (t L T : Nat) (d : Nat → Nat),
    ZeroSixthGrowingHistory t L T d → t+35=tau →
    OriginalFirstHitSelectedNineZeroHistory tau W F t L T g final d)

theorem first_hit_k1_selected_nine_global_link
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K, FirstHitSelectedNineGlobalLink tau W F K g final p := by
  obtain ⟨p,K,old⟩ :=
    first_hit_k1_same_first_family_link tau W F g final segment0
  refine ⟨p,K,old,?_⟩
  intro t L T d hzero htime
  exact refine_original_first_hit_selected_nine_zero
    tau W F t L T g final d segment0 hzero htime

end CapActualFirstHitSelectedNineGlobalLink

#print axioms CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor
#print axioms CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero
#print axioms CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link
