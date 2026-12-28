import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThreeFiveSecondLower
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourEighteenNineUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenOneSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixTenSources

/-! Exclude the actual sixth5 row by incompatible bounds on the identical
phase35 predecessor: phase36 forces its second coefficient at least12,
while the retained phase34 word forces it at most10. Both supplied next1
and next6 covers narrow to two prefixes. Full actual parents are retained.
SOURCE_ONLY: independent review and native compilation are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixFourCellSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources
open PhaseThirtySixThirtyEightTenThirteenSevenOneSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixTenSources
open PhaseThirtySixThreeFiveSecondLower PhaseThirtyFourEighteenNineUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixThreeFiveExclusion

theorem phase37_three_five_actual_impossible
    (Q : Nat → List Nat) (u : Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q u W)
    (hA5 : (Q 37).tail.tail.tail.tail.tail.headD 0=5) : False := by
  obtain ⟨hCoupled,d,c,a,b0,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have ha5 : a=5 := by
    simpa only [hQ37,hTfull,List.tail_cons,List.headD_cons] using hA5
  have hd3 : d=3 := by
    rcases hThree with h0 | h5 | h10
    · have hbad := h0.2.2.1
      omega
    · exact h5.1
    · have hbad := h10.2.2.1
      omega
  obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour
  obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
    hMap34,hUword,hMap36,hDeep⟩ := hOpen
  obtain ⟨z,m,B,M,A4,G,hKshape,hLshape,hJshape,hB,hM,hA4,hA4ne,
    hMword,hBf,hOldRows,hA4f,hA4r,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
  have hCutFive : (3::5::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) := by
    simpa only [hd3,ha5] using hTailCut
  obtain ⟨hSavedG,hSaved36,b,C,hAfull,hC,hbLower,hbUpper18⟩ :=
    phase36_three_five_aligned_second_lower A4 G D
      hA4 hA4ne hG hA4f hA4r hGword hCutFive
  have h34full : phase34AfterCell m M=(11::9::b::C)++[10] := by
    simpa only [hAfull] using hMap34deep
  have hArms : (m=2 ∧ exitCarry B.reverse 1=1) ∨
      (m=11 ∧ exitCarry B.reverse 1=0) := by
    rcases hOldRows with h10 | h15
    · exact Or.inl ⟨h10.2.1,h10.2.2.1⟩
    · exact Or.inr ⟨h15.2.1,h15.2.2.1⟩
  obtain ⟨hSavedM,hSaved34,p,C0,H34,hBfull,hMfull,hC0,hC0ne,
    hH34,hH34ne,hCr,hNewRows,h34tail⟩ :=
    phase34_eleven_nine_aligned_sources B M (b::C) m
      hB hM hBf hMword hArms h34full
  have hUpperTen := phase34_eighteen_nine_following_upper H34 C b hH34 h34tail
  exact (by decide : ¬(12:Nat)≤10) (Nat.le_trans hbLower hUpperTen.2)

theorem phase39_seven_actual_zero_or_ten
    (Q : Nat → List Nat) (u : Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q u W) :
    SevenEarlierActualTrace Q u W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=0 ∨
       (Q 37).tail.tail.tail.tail.tail.headD 0=10) := by
  refine ⟨hKeep,?_⟩
  have hNotFive : (Q 37).tail.tail.tail.tail.tail.headD 0≠5 :=
    fun h5 => phase37_three_five_actual_impossible Q u W hKeep h5
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hActual : (Q 37).tail.tail.tail.tail.tail.headD 0=a := by
    simp only [hQ37,hTfull,List.tail_cons,List.headD_cons]
  rcases hThree with h0 | h5 | h10
  · exact Or.inl (hActual.trans h0.2.2.1)
  · exact False.elim (hNotFive (hActual.trans h5.2.2.1))
  · exact Or.inr (hActual.trans h10.2.2.1)

theorem phase39_seven_one_actual_two_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenEarlierActualTrace Q 1 W ∧
      ((Q 37).take 7=[8,6,6,8,3,0,10] ∨
       (Q 37).take 7=[8,6,6,8,7,10,9]) := by
  refine ⟨hKeep,?_⟩
  rcases (phase39_seven_actual_zero_or_ten Q 1 W hKeep).2 with h0 | h10
  · have hZero := phase39_seven_one_earlier_zero_sources Q W hKeep
    obtain ⟨z,m,b,B,M,C,H,E,F,D1,V,hFour,hOpen,h33,h34,h35,h36,h37,hRest⟩ :=
      hZero.2 h0
    exact Or.inl (congrArg (List.take 7) h37)
  · obtain ⟨hSaved,D1,A,hD1,hA,h37,hRest⟩ :=
      phase39_seven_one_actual_ten_next_nine Q W hKeep h10
    exact Or.inr (congrArg (List.take 7) h37)

theorem phase39_seven_six_actual_two_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      (Q 37).tail.tail.tail.tail.tail.headD 0=10 ∧
      ((Q 37).take 7=[8,6,6,8,7,10,12] ∨
       (Q 37).take 7=[8,6,6,8,7,10,16]) := by
  have hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10 := by
    rcases (phase39_seven_six_earlier_zero_excluded Q W hKeep).2 with h5 | h10
    · exact False.elim (phase37_three_five_actual_impossible Q 6 W hKeep h5)
    · exact h10
  refine ⟨hKeep,hTen,?_⟩
  obtain ⟨hSaved,x,g,D1,A,hD1,hA,h37,h38,hAword,hSelected,hRest⟩ :=
    phase39_seven_six_actual_ten_next_sources Q W hKeep hTen
  rcases hSelected with h12 | h16
  · exact Or.inl (by simpa only [h12.1] using congrArg (List.take 7) h37)
  · exact Or.inr (by simpa only [h16.1] using congrArg (List.take 7) h37)

#print axioms phase37_three_five_actual_impossible
#print axioms phase39_seven_actual_zero_or_ten
#print axioms phase39_seven_one_actual_two_prefixes
#print axioms phase39_seven_six_actual_two_prefixes

end PhaseThirtyFourThirtySixThreeFiveExclusion
end UniformCapLeftTailDynamics
