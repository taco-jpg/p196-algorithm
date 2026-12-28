import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh

/-! Physical attachment of the high-c3 phase30/32 prefix selection.
The original high-row trace, complete phase27--31 producer, and complete
head12 coupling remain present. The c3 guard is explicit.
SOURCE_ONLY_UNCOMPILED; no complete c3 exclusion is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyOneFourFiveNineNineSources PhaseThirtyThirtyTwoHighThreeSources
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHighPrefix

abbrev FourFiveNineNineHighThreePreimage (Q : Nat → List Nat) (B : List Nat) : Prop :=
  ∃ R A P V, bounded R ∧ bounded A ∧ bounded P ∧ bounded V ∧
    Q 31=4::5::9::9::R ∧ Q 32=8::10::18::18::A ∧
    exitCarry R.reverse 0=0 ∧ exitCarry R 0=0 ∧
    A=aligned R 0 0 ∧
    phase30Prefix (Q 30)=6::4::5::9::9::R ∧
    phase32AfterSecond A 18 1=(17::14::5::B)++[16] ∧
    R=4::7::9::P ∧ A=8::15::9::V ∧
    exitCarry P.reverse 0=1 ∧ exitCarry P 0=0 ∧
    exitCarry V.reverse 0=0 ∧ V=aligned P 0 0 ∧
    phase32AfterSecond V 9 1=B++[16]

abbrev HighThreeActualPreimage (Q : Nat → List Nat) (B : List Nat) : Prop :=
  (PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    Phase33TwelvePreimageTrace Q ∧
    phase30Prefix (Q 30)=6::Q 31 ∧
    FourFiveNineNinePreimage Q (17::14::5::B)) ∧
  Head12CompleteTrace Q ∧ Q 33=12::9::10::18::17::14::5::B ∧
  FourFiveNineNineHighThreePreimage Q B

theorem returning_phase33_seventeen_fourteen_five_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::5::B) :
    HighThreeActualPreimage Q B := by
  have hHead12 := returning_phase33_head12_complete_coupling Q h
  have hHead12Saved := hHead12
  obtain ⟨hHead,hEarly,hTerminal,h40,h4145,h4650,hInner,
    hPre,hPreTerminal,hLate,hCoupling⟩ := hHead12
  have hParent :=
    returning_phase31_four_five_nine_nine_sources Q h (17::14::5::B) hPre h33
  have hParentSaved := hParent
  obtain ⟨hThirty,hPreSaved,hMap30,R,A,hR,hA,h31,h32word,
    hRr,hRf,hAword,hMap32⟩ := hParent
  obtain ⟨hP,h27,hPf,hPr,h28,hB28,hCut28,hB29,h30,h29f,h29r,
    hB30,hCut30,h29ne,hHeads⟩ := hThirty
  have hFull30 : phase30Prefix (Q 30)=6::4::5::9::9::R := by
    simpa only [h31] using hMap30
  obtain ⟨h30keep,hAkeep,h32keep,P,V,hPbound,hV,hRshape,hAshape,
    hPrOne,hVr,hVword,hTail32⟩ :=
    phase30_phase32_seventeen_fourteen_five_sources (Q 30) R A B
      hB30 hR hA hRr hAword hFull30 hMap32
  have hPfZero : exitCarry P 0=0 := by
    simpa only [hRshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  exact ⟨hParentSaved,hHead12Saved,h33,R,A,P,V,hR,hA,hPbound,hV,
    h31,h32word,hRr,hRf,hAword,hFull30,hMap32,hRshape,hAshape,
    hPrOne,hPfZero,hVr,hVword,hTail32⟩

abbrev SevenSixEarlierHighThreeTrace (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixEarlierHighTrace Q W ∧
    ∃ B, Q 33=12::9::10::18::17::14::5::B ∧ HighThreeActualPreimage Q B

theorem phase39_seven_six_earlier_high_three_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenSixEarlierHighTrace Q W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeTrace Q W := by
  have hWholeSaved := hKeep
  have hFacts := hKeep.2
  have hA5 : (Q 33).tail.tail.tail.tail.tail.tail.headD 0=5 := by
    rcases hFacts.2.2 with hThree | hSeven
    · exact hThree.2.1
    · have hBad : (3:Nat)=7 := hc3.symm.trans hSeven.1
      exact False.elim ((by decide : (3:Nat)≠7) hBad)
  obtain ⟨hFollowing,c,w,t,k,a,v,B,F,E,Z,D1,A,u,i,L,
    hB,hF,hE,hZ,hD1,hA,hL,hLne,hEne,hD1ne,hui,
    h33,h34,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,
    hRows,hMap36,hMap38,hSmall,hMap32,hFirst34,hLast34,
    hAligned,hEarlier,hArms⟩ := hKeep.1
  have ht14 : t=14 := by
    simpa only [h33,List.tail_cons,List.headD_cons] using hFacts.1
  have ha5 : a=5 := by
    simpa only [h33,List.tail_cons,List.headD_cons] using hA5
  have h33High : Q 33=12::9::10::18::17::14::5::B := by
    simpa only [ht14,ha5] using h33
  exact ⟨hWholeSaved,B,h33High,
    returning_phase33_seventeen_fourteen_five_sources Q h B h33High⟩

theorem returning_phase39_seven_six_actual_earlier_high_three_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeTrace Q W := by
  exact phase39_seven_six_earlier_high_three_sources Q h W
    (returning_phase39_seven_six_actual_earlier_high_sources Q h W hKeep) hc3

theorem returning_phase39_seven_six_earlier_high_three_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeTrace Q W := by
  exact phase39_seven_six_earlier_high_three_sources Q h W
    (returning_phase39_seven_six_earlier_high_sources Q h W hPrefix) hc3

#print axioms returning_phase33_seventeen_fourteen_five_sources
#print axioms phase39_seven_six_earlier_high_three_sources
#print axioms returning_phase39_seven_six_actual_earlier_high_three_sources
#print axioms returning_phase39_seven_six_earlier_high_three_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHighPrefix
end UniformCapLeftTailDynamics
