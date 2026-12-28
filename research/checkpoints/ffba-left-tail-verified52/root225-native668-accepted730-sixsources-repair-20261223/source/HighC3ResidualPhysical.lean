import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeResidualHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierPhaseTwentyNine
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixNext6ResidualHeadRestrictions

/-! The residual heads belong to the SAME actual phase29/31/33/35 words.
The entire previous physical trace is retained. No complete high-c3
exclusion or native result is asserted. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyOneFourFiveNineNineSources
open PhaseThirtyFourThirtySixCommonSources PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHighPrefix
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierPhaseTwentyNine
open PhaseThirtySixNext6ResidualHeadRestrictions
open PhaseTwentyEightThirtyHighThreeResidualHeads
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualHeads

abbrev SevenSixEarlierHighThreeResidualTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixEarlierHighThreeTwentyNineTrace Q W ∧
    10≤(Q 29).length ∧
    ∃ B S L P V F E,
      HighThreePhaseTwentyNinePreimage Q B ∧
      Q 33=12::9::10::18::17::14::5::B ∧
      Q 35=7::5::2::11::16::7::3::E ∧
      Q 29=10::6::5::4::5::6::6::12::S ∧
      Q 30=0::13::10::8::10::12::13::5::L ∧
      Q 31=4::5::9::9::4::7::9::P ∧
      bounded S ∧ bounded L ∧ bounded P ∧ bounded V ∧
      bounded B ∧ bounded F ∧ bounded E ∧
      exitCarry S.reverse 1=1 ∧ exitCarry S 1=1 ∧
      exitCarry P.reverse 0=1 ∧ exitCarry P 0=0 ∧
      exitCarry V.reverse 0=0 ∧ exitCarry B.reverse 1=1 ∧
      ResidualHeadChoices 3 E ∧
      L=aligned S 1 1 ∧ phase36Scan L 0 (5+exitCarry L.reverse 0)=P ∧
      V=aligned P 0 0 ∧ phase32AfterSecond V 9 1=B++[16] ∧
      F=aligned B 0 1 ∧
      paddedScan F 1 1 ((12+exitCarry F.reverse 1)%10) 4=E++[10] ∧
      HighThreeResidualHeadActual S L P V B F E

theorem phase39_seven_six_high_three_residual_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenSixEarlierHighThreeTwentyNineTrace Q W) :
    SevenSixEarlierHighThreeResidualTrace Q W := by
  have hWholeSaved := hKeep
  obtain ⟨hHighKeep,B0,h33Base,hTwentyNine⟩ := hKeep
  have hEarlier := hHighKeep.1.1
  obtain ⟨hFollowing,c,w,t,k,a,v,B,F,E,Z,D1,A38,u,i,L32,
    hB,hF,hE,hZ,hD1,hA38,hL32,hL32ne,hEne,hD1ne,hui,
    h33,h34,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hA38word,
    hRows,hMap36,hMap38,hSmall,hMap32,hFirst34,hLast34,
    hAligned,hEarlierRows,hArms⟩ := hEarlier
  have ht14 : t=14 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail.tail.tail.headD 0)
        (h33.symm.trans h33Base)
  have ha5 : a=5 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.headD 0)
        (h33.symm.trans h33Base)
  have hBsame : B=B0 := by
    simpa only [List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail)
        (h33.symm.trans h33Base)
  subst B0
  have hcv : c=3 ∧ v=12 := by
    rcases hEarlierRows with ⟨hc,ht,hk,ha,hv⟩ |
      ⟨hc,ht,hk,ha,hv⟩ | ⟨hc,ht,hk,ha,hv⟩
    · exact False.elim ((by decide : (5:Nat)≠11) (ha5.symm.trans ha))
    · exact ⟨hc,hv⟩
    · exact False.elim ((by decide : (5:Nat)≠7) (ha5.symm.trans ha))
  have hHighMaps : exitCarry B.reverse 1=1 ∧ F=aligned B 0 1 ∧
      paddedScan F 1 1 ((12+exitCarry F.reverse 1)%10) 4=E++[10] := by
    rcases hArms with ⟨ht9,hk0,hAr,hBr,hFword,hPad,hTail⟩ |
      ⟨ht,hk,hAr,hFr,hBr,hFword,hPad,hTail⟩
    · exact False.elim ((by decide : (14:Nat)≠9) (ht14.symm.trans ht9))
    · exact ⟨hBr,hFword,by simpa only [hcv.2] using hTail⟩
  have hEchoice : ResidualHeadChoices 3 E := by
    simpa only [hcv.1] using
      (residual_head_restrictions E Z D1 c w hE hZ hEne hD1ne
        hRows hZword hD1r hMap36).2
  have hEheads : E.headD 0=0 ∨ E.headD 0=1 ∨ E.headD 0=5 ∨ E.headD 0=6 := by
    rcases hEchoice with ⟨hc,hHeads,hSix⟩ | ⟨hc,hHeads,hFourteen,hSixteen⟩
    · exact hHeads
    · exact False.elim ((by decide : (3:Nat)≠7) hc)
  have hTwentyNineSaved := hTwentyNine
  obtain ⟨hHighActual,P,S,L,J,iJ,pJ,hP,hS,hL,hJ,hSne,hLne,hiJ,
    h31,h29,h30,hPr,hPf,hSr,hSf,hLword,hFull28,hFull30,hPword,hStateJ,hCutJ⟩ :=
      hTwentyNine
  obtain ⟨hEarlierWhole,hHead12,h33Saved,R,A32,P0,V,hR,hA32,hP0,hV,
    h31Base,h32,hRr,hRf,hA32word,hFull30Base,hFull32,hRshape,hA32shape,
    hP0r,hP0f,hVr,hVword,hTail32⟩ := hHighActual
  have h31P0 : Q 31=4::5::9::9::4::7::9::P0 := by
    simpa only [hRshape] using h31Base
  have hPsame : P0=P := by
    simpa only [List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail)
        (h31P0.symm.trans h31)
  subst P0
  obtain ⟨hLkeep,hPkeep,hVkeep,hBkeep,hFkeep,hEkeep,hActual⟩ :=
    high_three_residual_head_sources S L P V B F E
      hS hL hP hV hB hF hE hSne hEne hSr hPr hVr hHighMaps.1
      hLword hPword hVword hTail32 hHighMaps.2.1 hHighMaps.2.2 hEheads
  have hActualSaved := hActual
  obtain ⟨s,S1,l,L1,p,P1,v0,V1,b,B1,g,F1,e,E1,
    hSshape,hLshape,hPshape,hVshape,hBshape,hFshape,hEshape,
    hS1,hL1,hP1,hV1,hB1,hF1,hE1,hS1ne,
    hL1word,hV1word,hF1word,hP1map,hB1map,hE1map,
    hSourceRows,hMiddleRows,hLateRows⟩ := hActual
  have hLength : 10≤(Q 29).length := by
    have hPositive : 1≤S1.length := by
      obtain ⟨x,X,hShape⟩ := List.exists_cons_of_ne_nil hS1ne
      rw [hShape,List.length_cons]
      exact Nat.succ_le_succ (Nat.zero_le X.length)
    have hLower := Nat.add_le_add_right hPositive 9
    simpa only [h29,hSshape,List.length_cons,Nat.add_assoc,Nat.reduceAdd] using hLower
  refine ⟨hWholeSaved,hLength,B,S,L,P,V,F,E,hTwentyNineSaved,h33Base,?_,
    h29,h30,h31,hS,hL,hP,hV,hB,hF,hE,hSr,hSf,hPr,hPf,hVr,hHighMaps.1,
    hEchoice,hLkeep,hPkeep,hVkeep,hBkeep,hFkeep,hEkeep,hActualSaved⟩
  simpa only [hcv.1] using h35

theorem returning_phase39_seven_six_actual_high_three_residual_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualTrace Q W := by
  exact phase39_seven_six_high_three_residual_sources Q W
    (returning_phase39_seven_six_actual_earlier_high_three_phase29_sources Q h W hKeep hc3)

theorem returning_phase39_seven_six_high_three_residual_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualTrace Q W := by
  exact phase39_seven_six_high_three_residual_sources Q W
    (returning_phase39_seven_six_earlier_high_three_phase29_sources Q h W hPrefix hc3)

#print axioms phase39_seven_six_high_three_residual_sources
#print axioms returning_phase39_seven_six_actual_high_three_residual_sources
#print axioms returning_phase39_seven_six_high_three_residual_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualHeads
end UniformCapLeftTailDynamics
