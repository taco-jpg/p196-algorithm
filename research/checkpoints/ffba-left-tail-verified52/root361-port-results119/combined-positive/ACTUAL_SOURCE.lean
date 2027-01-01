import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7PositiveFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase52

/-! Both retained C14 rows are excluded in the original K7
positive-following arm. The complete earlier C/D/E/F/K/X/R/A/B history
is retained as the input record, and its phase51 projection supplies
Returning. The original phase37/39/43 guards and the Q47.drop3 following
port remain explicit. No K3 trace or independent arrival is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseSixtyOneThirteenFifteenNineSix
open PhaseSixtyOneThirteenFourteenFollowing
open PhaseSixtyOneThirteenFourteenPhase52
open PhaseFiftyOneSevenLargeOriginalK7PositiveFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenOriginalK7PositiveFollowing

/-- The two complete C14 rows supply X=7::9::Y or X=7::10::Y.
Their phase47 prefix is derived by the shared original-K7 theorem. -/
theorem phase52_fourteen_original_k7_positive_following_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y : List Nat)
    (h : ThirteenFourteenPhase52Data
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) : False := by
  have hFourteen := h.earlier
  have hSix := hFourteen.earlier
  have hEleven := hSix.earlier
  have hPositive := hEleven.earlier
  have hSixSeven := hPositive.earlier
  have h51 : SeventeenPhase51PrefixData Q C X := hSixSeven.earlier.phase51
  rcases h.rows with hSixRow|hSevenRow
  · exact phase51_seven_large_original_k7_positive_following_impossible
      Q C X Y 9 (by decide) h51 hSixRow.2.1 hsix hp hk7 hFollowing
  · exact phase51_seven_large_original_k7_positive_following_impossible
      Q C X Y 10 (by decide) h51 hSevenRow.2.1 hsix hp hk7 hFollowing

/-- The full existing C14 carrier generates its own phase52 record. -/
theorem fourteen_rows_original_k7_positive_following_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 : List Nat)
    (h : ThirteenFifteenNineFourteenData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) : False := by
  obtain ⟨Y,h52⟩ := phase51_following_of_fourteen_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 h
  exact phase52_fourteen_original_k7_positive_following_impossible
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y h52
    hsix hp hk7 hFollowing

/-- The C.head=14 guard is discharged through the existing complete
following-row producer, with the same original Q and following port. -/
theorem phase53_fourteen_original_k7_positive_following_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 : List Nat)
    (h : ThirteenFifteenNineSixElevenData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1)
    (hFourteen : C.headD 0=14)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) : False := by
  obtain ⟨C2,D2,E2,hRows⟩ := phase53_fourteen_following_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 h hFourteen
  exact fourteen_rows_original_k7_positive_following_impossible
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 hRows
    hsix hp hk7 hFollowing

#print axioms phase52_fourteen_original_k7_positive_following_impossible
#print axioms fourteen_rows_original_k7_positive_following_impossible
#print axioms phase53_fourteen_original_k7_positive_following_impossible
end PhaseSixtyOneThirteenFourteenOriginalK7PositiveFollowing
end UniformCapLeftTailDynamics
