import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoLowThreeExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! The actual next6 earlier row with t9/a11 is excluded by the complete
same-Q phase30/32 words. Both remaining parent rows and every original
phase34/36/38 residual remain in the first conjunct.
SOURCE_ONLY_UNCOMPILED; no claim of a complete c3 exclusion is made. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyOneFourFiveNineNineSources PhaseThirtyThirtyTwoLowThreeExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh

theorem returning_phase33_seventeen_nine_eleven_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::9::11::B) : False := by
  have hHead12 := returning_phase33_head12_complete_coupling Q h
  obtain ⟨hHead,hEarly,hTerminal,h40,h4145,h4650,hInner,
    hPre,hPreTerminal,hLate,hCoupling⟩ := hHead12
  obtain ⟨hThirty,hPreSaved,hMap30,R,A,hR,hA,h31,h32word,
    hRr,hRf,hAword,hMap32⟩ :=
    returning_phase31_four_five_nine_nine_sources Q h (17::9::11::B) hPre h33
  obtain ⟨hP,h27,hPf,hPr,h28,hB28,hCut28,hB29,h30,h29f,h29r,
    hB30,hCut30,h29ne,hHeads⟩ := hThirty
  have hFull30 : phase30Prefix (Q 30)=6::4::5::9::9::R := by
    simpa only [h31] using hMap30
  exact phase30_phase32_seventeen_nine_eleven_impossible
    (Q 30) R A B hB30 hR hA hRr hAword hFull30 hMap32

abbrev SevenSixEarlierHighFacts (Q : Nat → List Nat) : Prop :=
  (Q 33).tail.tail.tail.tail.tail.headD 0=14 ∧
    (Q 34).tail.tail.tail.tail.tail.headD 0=9 ∧
    (((Q 35).tail.tail.tail.tail.tail.tail.headD 0=3 ∧
      (Q 33).tail.tail.tail.tail.tail.tail.headD 0=5 ∧
      (Q 34).tail.tail.tail.tail.tail.tail.headD 0=12) ∨
     ((Q 35).tail.tail.tail.tail.tail.tail.headD 0=7 ∧
      (Q 33).tail.tail.tail.tail.tail.tail.headD 0=7 ∧
      (Q 34).tail.tail.tail.tail.tail.tail.headD 0=16))

abbrev SevenSixEarlierHighTrace (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixSourceSixteenEarlierThreeTrace Q W ∧ SevenSixEarlierHighFacts Q

theorem phase39_seven_six_earlier_high_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenSixSourceSixteenEarlierThreeTrace Q W) :
    SevenSixEarlierHighTrace Q W := by
  have hWholeSaved := hKeep
  obtain ⟨hFollowing,c,w,t,k,a,v,B,F,E,Z,D1,A,u,i,L,
    hB,hF,hE,hZ,hD1,hA,hL,hLne,hEne,hD1ne,hui,
    h33,h34,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,
    hRows,hMap36,hMap38,hSmall,hMap32,hFirst34,hLast34,
    hAligned,hEarlier,hArms⟩ := hKeep
  refine ⟨hWholeSaved,?_⟩
  rcases hEarlier with ⟨hc3,ht9,hk0,ha11,hv3⟩ |
    ⟨hc3,ht14,hk9,ha5,hv12⟩ | ⟨hc7,ht14,hk9,ha7,hv16⟩
  · have h33bad : Q 33=12::9::10::18::17::9::11::B := by
      simpa only [ht9,ha11] using h33
    exact False.elim (returning_phase33_seventeen_nine_eleven_impossible Q h B h33bad)
  · refine ⟨?_,?_,Or.inl ⟨?_,?_,?_⟩⟩
    · simp only [h33,ht14,List.tail_cons,List.headD_cons]
    · simp only [h34,hk9,List.tail_cons,List.headD_cons]
    · simp only [h35,hc3,List.tail_cons,List.headD_cons]
    · simp only [h33,ha5,List.tail_cons,List.headD_cons]
    · simp only [h34,hv12,List.tail_cons,List.headD_cons]
  · refine ⟨?_,?_,Or.inr ⟨?_,?_,?_⟩⟩
    · simp only [h33,ht14,List.tail_cons,List.headD_cons]
    · simp only [h34,hk9,List.tail_cons,List.headD_cons]
    · simp only [h35,hc7,List.tail_cons,List.headD_cons]
    · simp only [h33,ha7,List.tail_cons,List.headD_cons]
    · simp only [h34,hv16,List.tail_cons,List.headD_cons]

theorem returning_phase39_seven_six_actual_earlier_high_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixEarlierHighTrace Q W := by
  exact phase39_seven_six_earlier_high_sources Q h W
    (phase39_seven_six_actual_earlier_three_sources Q W hKeep)

theorem returning_phase39_seven_six_earlier_high_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixEarlierHighTrace Q W := by
  exact phase39_seven_six_earlier_high_sources Q h W
    (returning_phase39_seven_six_earlier_three_sources Q h W hPrefix)

#print axioms returning_phase33_seventeen_nine_eleven_impossible
#print axioms phase39_seven_six_earlier_high_sources
#print axioms returning_phase39_seven_six_actual_earlier_high_sources
#print axioms returning_phase39_seven_six_earlier_high_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh
end UniformCapLeftTailDynamics
