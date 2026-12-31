import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenRemaining

/-! Compose existing actual-word producers. The fourth16 alternative is
retained; no MiddleTargets assumption is introduced. This source has not
been compiled or checked by a Lean runtime. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenEightElevenOneMiddleActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581U9SevenElevenZeroSourcePartition

abbrev ElevenZeroSourceMiddleOrSixteen (Q : Nat → List Nat) : Prop :=
  (MiddleTargets Q ∧ ElevenOneMiddleActualTrace Q) ∨
    ((Q 49).tail.tail.tail.headD 0=16 ∧
      ElevenOneSixteenRemainingJoinedTrace Q ∧
      ((Q 47).drop 3).headD 0=8 ∧
      exitCarry ((Q 47).drop 4).reverse 1=1 ∧
      ((Q 48).drop 3).headD 0=17 ∧
      (((Q 45).drop 4).headD 0=0 ∨ ((Q 45).drop 4).headD 0=5) ∧
      (Q 49).drop 4≠[] ∧
      exitCarry ((Q 49).drop 4).reverse 0=0 ∧
      7≤((Q 49).drop 4).headD 0 ∧ ((Q 49).drop 4).headD 0≤9)

theorem eleven_zero_source_middle_or_sixteen
    (Q : Nat → List Nat)
    (hJoin : ElevenOneThirteenJoinedTrace Q)
    (hSameJ : SevenSevenSameJTrace Q)
    (hThirteen : (Q 45).tail.tail.tail.headD 0=13) :
    ElevenOneThirteenJoinedTrace Q ∧ SevenSevenSameJTrace Q ∧
      (Q 45).tail.tail.tail.headD 0=13 ∧
      ElevenZeroSourceMiddleOrSixteen Q := by
  refine ⟨hJoin,hSameJ,hThirteen,?_⟩
  have hCases := hJoin.2.2.2.2.2
  rcases hCases with h9 | h10 | h11 | h14 | h15 | h16
  · have hNine := eleven_one_nine_phase46_three_rows Q
      (eleven_one_nine_sources Q hJoin hSameJ h9)
    exact False.elim (hNine.1.2 hThirteen)
  · have hTen := eleven_one_ten_preimage_sources Q
      (eleven_one_ten_sources Q hJoin hSameJ h10)
    exact False.elim (hTen.2.2.2.1 hThirteen)
  · have hMiddle : MiddleTargets Q := Or.inl h11
    exact Or.inl ⟨hMiddle,eleven_one_middle_actual_sources Q hJoin hMiddle⟩
  · have hMiddle : MiddleTargets Q := Or.inr (Or.inl h14)
    exact Or.inl ⟨hMiddle,eleven_one_middle_actual_sources Q hJoin hMiddle⟩
  · have hMiddle : MiddleTargets Q := Or.inr (Or.inr h15)
    exact Or.inl ⟨hMiddle,eleven_one_middle_actual_sources Q hJoin hMiddle⟩
  · have hRemaining := eleven_one_sixteen_remaining_sources Q
      (eleven_one_sixteen_preimage_sources Q hJoin h16)
    obtain ⟨o,t,a,b,V,C,J,E,S,h45,h46,h47,h48,h49,
      hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hRows,
      hCword,hCf,hJword,hEword,hJf,hJr,hMap,hSf,hSr,hLo,hHi⟩ :=
      hRemaining.2
    have ho : o=13 := by
      simpa only [h45,List.tail_cons,List.headD_cons] using hThirteen
    have ht : t=0 ∨ t=5 := by
      rcases hRows with h0 | h5 | h10 | h15
      · exact Or.inl h0.2.1
      · exact Or.inr h5.2.1
      · exact False.elim ((by decide : (13:Nat)≠17) (ho.symm.trans h10.1))
      · exact False.elim ((by decide : (13:Nat)≠17) (ho.symm.trans h15.1))
    have hSourceHead : ((Q 47).drop 3).headD 0=8 := by
      simp only [h47,List.drop,List.headD_cons]
    have hSourceNextReverse : exitCarry ((Q 47).drop 4).reverse 1=1 := by
      simpa only [h47,List.drop] using hJr
    have hImageHead : ((Q 48).drop 3).headD 0=17 := by
      simp only [h48,List.drop,List.headD_cons]
    have hEarlierHead :
        ((Q 45).drop 4).headD 0=0 ∨ ((Q 45).drop 4).headD 0=5 := by
      simpa only [h45,List.drop,List.headD_cons] using ht
    have hTargetNextNe : (Q 49).drop 4≠[] := by
      simpa only [h49,List.drop] using hSne
    have hTargetNextReverse : exitCarry ((Q 49).drop 4).reverse 0=0 := by
      simpa only [h49,List.drop] using hSr
    have hTargetNextLower : 7≤((Q 49).drop 4).headD 0 := by
      simpa only [h49,List.drop] using hLo
    have hTargetNextUpper : ((Q 49).drop 4).headD 0≤9 := by
      simpa only [h49,List.drop] using hHi
    exact Or.inr ⟨h16,hRemaining,hSourceHead,hSourceNextReverse,hImageHead,
      hEarlierHead,hTargetNextNe,hTargetNextReverse,hTargetNextLower,hTargetNextUpper⟩

end B581U9SevenElevenZeroSourcePartition
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581U9SevenElevenZeroSourcePartition.eleven_zero_source_middle_or_sixteen
