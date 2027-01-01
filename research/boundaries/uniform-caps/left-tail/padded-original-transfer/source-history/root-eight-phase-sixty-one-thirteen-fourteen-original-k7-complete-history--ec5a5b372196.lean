import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7CompleteHistory
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase52

/-! Both existing C14 rows supply the SAME phase51 tail 7,9 or7,10.
The exhaustive original-K7 port join retains the entire C14 record and
the original zero-following history; no following-port, boundedness or
phase47 arrival premise is added. The original37/39/43 guards remain.
The complementary zero-port branch is not excluded here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseSixtyOneThirteenFifteenNineSix
open PhaseSixtyOneThirteenFourteenFollowing
open PhaseSixtyOneThirteenFourteenPhase52
open PhaseFiftySevenLargeZeroFollowingHistory
open PhaseFiftyOneSevenLargeOriginalK7CompleteHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixtyOneThirteenFourteenOriginalK7CompleteHistory

structure ThirteenFourteenOriginalK7CompleteHistoryData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y : List Nat) : Prop where
  earlier : ThirteenFourteenPhase52Data
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y
  original_history : SeventeenZeroFollowingOriginalHistoryData Q C X

theorem phase52_fourteen_original_k7_complete_history
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y : List Nat)
    (h : ThirteenFourteenPhase52Data
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ThirteenFourteenOriginalK7CompleteHistoryData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y := by
  have hFourteen := h.earlier
  have hSix := hFourteen.earlier
  have hEleven := hSix.earlier
  have hPositive := hEleven.earlier
  have hSixSeven := hPositive.earlier
  have h51 : SeventeenPhase51PrefixData Q C X := hSixSeven.earlier.phase51
  have hHistory : SeventeenZeroFollowingOriginalHistoryData Q C X := by
    rcases h.rows with hSixRow | hSevenRow
    · exact phase51_seven_large_original_k7_complete_history
        Q C X Y 9 (by decide) h51 hSixRow.2.1 hsix hp hk7
    · exact phase51_seven_large_original_k7_complete_history
        Q C X Y 10 (by decide) h51 hSevenRow.2.1 hsix hp hk7
  exact { earlier := h, original_history := hHistory }

theorem fourteen_rows_original_k7_complete_history
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 : List Nat)
    (h : ThirteenFifteenNineFourteenData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ∃ Y : List Nat, ThirteenFourteenOriginalK7CompleteHistoryData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y := by
  obtain ⟨Y,h52⟩ := phase51_following_of_fourteen_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 h
  exact ⟨Y,phase52_fourteen_original_k7_complete_history
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y h52 hsix hp hk7⟩

theorem phase53_fourteen_original_k7_complete_history
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 : List Nat)
    (h : ThirteenFifteenNineSixElevenData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1)
    (hFourteen : C.headD 0=14)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ∃ C2 D2 E2 Y : List Nat, ThirteenFourteenOriginalK7CompleteHistoryData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y := by
  obtain ⟨C2,D2,E2,hRows⟩ := phase53_fourteen_following_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 h hFourteen
  obtain ⟨Y,hHistory⟩ := fourteen_rows_original_k7_complete_history
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 hRows hsix hp hk7
  exact ⟨C2,D2,E2,Y,hHistory⟩

#print axioms phase52_fourteen_original_k7_complete_history
#print axioms fourteen_rows_original_k7_complete_history
#print axioms phase53_fourteen_original_k7_complete_history
end PhaseSixtyOneThirteenFourteenOriginalK7CompleteHistory
end UniformCapLeftTailDynamics
