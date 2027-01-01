import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7PositiveFollowing
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeZeroFollowingHistory

/-! Join the two original-K7 following-port cases on the SAME phase51
history. The actual Q47 bound is derived from Returning, so no new
boundedness or arrival hypothesis is supplied. The positive port is
excluded by the existing theorem; the zero port retains both original
opening records and the complete residual map. This is a necessary
history, not an exclusion of the remaining zero-port branch.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyOneSevenLargeOriginalK7PositiveFollowing
open PhaseFiftySevenLargeZeroFollowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyOneSevenLargeOriginalK7CompleteHistory

private theorem bounded_drop_three (L : List Nat) (hL : bounded L) :
    bounded (L.drop 3) := by
  intro x hx
  cases L with
  | nil => cases hx
  | cons a A =>
    cases A with
    | nil => cases hx
    | cons b B =>
      cases B with
      | nil => cases hx
      | cons c C =>
        exact hL x (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)))

private theorem bit_cases (c : Nat) (hc : c≤1) :
    c=0 ∨ c=1 := by omega

/-- The actual following port is forced to zero without adding a
source-bound hypothesis. All original guards remain explicit. -/
theorem phase51_seven_large_original_k7_following_zero
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    exitCarry ((Q 47).drop 3).reverse 1=0 := by
  obtain ⟨hEdges,L,h45,hL,hLne,hLr,h45r,h46,h46b,h47b,hRest⟩ :=
    (returning_phase46_fifty_complete Q h51.returning).2.2.2.2
  have hBound : bounded ((Q 47).drop 3) :=
    bounded_drop_three (Q 47) h47b
  have hBit : exitCarry ((Q 47).drop 3).reverse 1≤1 :=
    exit_bound ((Q 47).drop 3).reverse 1 (by decide)
      (fun x hx => hBound x (List.mem_reverse.mp hx))
  rcases bit_cases _ hBit with hZero | hOne
  · exact hZero
  · exact False.elim
      (phase51_seven_large_original_k7_positive_following_impossible
        Q C X Y v hv h51 hX hsix hp hk7 hOne)

/-- The exhaustive port join preserves the complete same-history
record, including both actual prefixes and the original terminal tail. -/
theorem phase51_seven_large_original_k7_complete_history
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    SeventeenZeroFollowingOriginalHistoryData Q C X := by
  have hZero := phase51_seven_large_original_k7_following_zero
    Q C X Y v hv h51 hX hsix hp hk7
  exact phase51_seven_large_zero_following_original_history
    Q C X Y v hv h51 hX hsix hp hk7 hZero

#print axioms phase51_seven_large_original_k7_following_zero
#print axioms phase51_seven_large_original_k7_complete_history
end PhaseFiftyOneSevenLargeOriginalK7CompleteHistory
end UniformCapLeftTailDynamics
