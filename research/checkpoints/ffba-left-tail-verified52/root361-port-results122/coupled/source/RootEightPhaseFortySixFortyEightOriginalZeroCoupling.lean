import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFortyEightZeroCoupling
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFourThreeActualPreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeZeroFollowingHistory

/-! Retain the complete original zero-following history and the complete
earlier inverse record while coupling every one of its three rows to
the SAME phase48 map. Original37/39/43 guards remain explicit.
SOURCE_ONLY_NATIVE_PENDING; no whole-branch exclusion is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftySevenLargeZeroFollowingHistory
open PhaseFortySixFourThreeActualPreimage
open PhaseFortySixFortyEightZeroCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortySixFortyEightOriginalZeroCoupling

structure OriginalZeroCoupledData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : SeventeenZeroFollowingOriginalHistoryData Q C X
  joint :
    ∃ (z : Nat) (Cout T P V : List Nat),
      z≤9 ∧ Q 49=7::8::12::15::z::Cout ∧ Q 47=16::11::4::3::T ∧
      bounded T ∧ exitCarry T.reverse 1=0 ∧
      Terminal16State (T++[10,13]) 1 ∧ bounded (aligned T 0 1) ∧
      paddedScan (aligned T 0 1) 0 0
        (6+exitCarry (aligned T 0 1).reverse 0) 2=(z::Cout)++[4] ∧
      FourThreeEarlierData Q T ∧
      Q 45=8::9::5::P ∧ bounded P ∧ exitCarry P.reverse 1=1 ∧
      Terminal16State (P++[16,16]) 10 ∧ bounded (aligned P 0 1) ∧
      paddedScan (aligned P 0 1) 1 1
        (1+exitCarry (aligned P 0 1).reverse 1) 4=4::3::T ∧
      bounded V ∧
      ((P=11::4::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 3 ∧ bounded (aligned V 0 1) ∧
        paddedScan (aligned V 0 1) 1 1
          (exitCarry (aligned V 0 1).reverse 1) 4=T ∧
        ∃ v A t B, CoupledZeroTailCut V T Cout z 3 0 1 0 v t A B) ∨
       (P=15::10::V ∧ exitCarry V.reverse 1=0 ∧
        Terminal16State (V++[16,16]) 5 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 0 1
          (1+exitCarry (aligned V 1 1).reverse 1) 4=T ∧
        ∃ v A t B, CoupledZeroTailCut V T Cout z 5 1 0 1 v t A B) ∨
       (P=15::14::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 9 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 1 1
          (exitCarry (aligned V 1 1).reverse 1) 4=T ∧
        ∃ v A t B, CoupledZeroTailCut V T Cout z 9 1 1 0 v t A B))

theorem original_k7_zero_following_coupled
    (Q : Nat → List Nat) (C X : List Nat)
    (hHistory : SeventeenZeroFollowingOriginalHistoryData Q C X)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    OriginalZeroCoupledData Q C X := by
  obtain ⟨z,Cout,T,hz,h49,h47,hT,hTr,hTState,hJ,h48⟩ :=
    hHistory.same_preimage
  have h8 : (Q 49).tail.headD 0=8 := by
    simp only [h49,List.tail_cons,List.headD_cons]
  have hInv := returning_phase47_four_three_actual_preimage
    Q T hHistory.earlier.returning hsix hp hk7 h8 h47
  obtain ⟨P,h45,hP,hPr,hPState,hPI,h46,V,hV,hRows⟩ := hInv.actual_preimage
  refine { earlier := hHistory, joint := ?_ }
  refine ⟨z,Cout,T,P,V,hz,h49,h47,hT,hTr,hTState,hJ,h48,hInv,
    h45,hP,hPr,hPState,hPI,h46,hV,?_⟩
  rcases hRows with hFirst | hSecond | hThird
  · obtain ⟨hPV,hVr,hVState,hI,hMap⟩ := hFirst
    have hCut := phase46_phase48_zero_following_coupled V T Cout z
      3 0 1 0 1 (by decide) hV hI hVr hVState hT hJ hTr hTState hz
      (by simpa only [Nat.zero_add] using hMap) h48
    exact Or.inl ⟨hPV,hVr,hVState,hI,hMap,hCut⟩
  · obtain ⟨hPV,hVr,hVState,hI,hMap⟩ := hSecond
    have hCut := phase46_phase48_zero_following_coupled V T Cout z
      5 1 0 1 0 (by decide) hV hI hVr hVState hT hJ hTr hTState hz hMap h48
    exact Or.inr (Or.inl ⟨hPV,hVr,hVState,hI,hMap,hCut⟩)
  · obtain ⟨hPV,hVr,hVState,hI,hMap⟩ := hThird
    have hCut := phase46_phase48_zero_following_coupled V T Cout z
      9 1 1 0 1 (by decide) hV hI hVr hVState hT hJ hTr hTState hz
      (by simpa only [Nat.zero_add] using hMap) h48
    exact Or.inr (Or.inr ⟨hPV,hVr,hVState,hI,hMap,hCut⟩)

#print axioms original_k7_zero_following_coupled
end PhaseFortySixFortyEightOriginalZeroCoupling
end UniformCapLeftTailDynamics
