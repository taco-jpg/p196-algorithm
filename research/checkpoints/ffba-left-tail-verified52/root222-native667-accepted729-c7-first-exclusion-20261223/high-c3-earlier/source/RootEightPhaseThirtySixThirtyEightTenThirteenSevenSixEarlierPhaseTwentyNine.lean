import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHighPrefix

/-! Actual-Q phase28/30 attachment of the high-c3 prefix restriction.
The complete previous high-c3 preimage and both physical wrappers stay
present. The actual P reverse exit1 discharges its empty case before the
last phase30 peel. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixCommonSources
open PhaseTwentyEightThirtyLowSources PhaseTwentyEightThirtyHighThreeSources
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyOneFourFiveNineNineSources
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHigh
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierHighPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierPhaseTwentyNine

abbrev HighThreePhaseTwentyNinePreimage (Q : Nat → List Nat) (B : List Nat) : Prop :=
  HighThreeActualPreimage Q B ∧
    ∃ P S L J i p, bounded P ∧ bounded S ∧ bounded L ∧ bounded J ∧
      S≠[] ∧ L≠[] ∧ i≤1 ∧
      Q 31=4::5::9::9::4::7::9::P ∧
      Q 29=10::6::5::4::5::6::6::12::S ∧
      Q 30=0::13::10::8::10::12::13::5::L ∧
      exitCarry P.reverse 0=1 ∧ exitCarry P 0=0 ∧
      exitCarry S.reverse 1=1 ∧ exitCarry S 1=1 ∧ L=aligned S 1 1 ∧
      phase28Prefix (Q 28)=(10::6::5::4::5::6::6::12::S)++[10] ∧
      phase30Prefix (Q 30)=6::4::5::9::9::4::7::9::P ∧
      phase36Scan L 0 (5+exitCarry L.reverse 0)=P ∧
      p+i=9+exitCarry J.reverse 1 ∧ phase34Scan J i p=S++[10]

theorem phase33_high_three_phase29_sources
    (Q : Nat → List Nat) (B : List Nat)
    (hHigh : HighThreeActualPreimage Q B) :
    HighThreePhaseTwentyNinePreimage Q B := by
  have hHighSaved := hHigh
  obtain ⟨hEarlier,hHead12,h33,R,A,P,V,hR,hA,hPbound,hV,
    h31,h32,hRr,hRf,hAword,hFull30,hFull32,hRshape,hAshape,
    hPr,hPf,hVr,hVword,hTail32⟩ := hHigh
  have hThirty := hEarlier.1
  have hThirtySaved := hThirty
  have h31Full : Q 31=4::5::9::9::4::7::9::P := by
    simpa only [hRshape] using h31
  have hHead31 : (Q 31).headD 0=4 := by
    simp only [h31Full,List.headD_cons]
  have hHead33 : (Q 33).headD 0=12 := by
    simp only [h33,List.headD_cons]
  have hTail31r : exitCarry (Q 31).tail.reverse 0=0 := by
    simp only [h31Full,List.tail_cons,List.reverse_cons,exit_append,
      exitCarry,hPr,Nat.reduceAdd,Nat.reduceDiv]
  have hState : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) := by
    simpa only [hHead31,hTail31r,hHead33] using
      (by decide : PhaseThirtyOneHeadState 4 0 12)
  have hPne : P≠[] := by
    intro hNil
    have hBad : (0:Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hPr
    exact (by decide : (0:Nat)≠1) hBad
  obtain ⟨hThirtyKeep,hStateKeep,T,U,h29,h30,hT,hU,hTf,hTr,
    hUword,hMap28,hScan30⟩ :=
    phase28_phase30_four_five_sources Q (9::9::4::7::9::P) hThirtySaved
      hState (List.cons_ne_nil 9 (9::4::7::9::P)) h31Full
  obtain ⟨h27bound,h27,h27f,h27r,h28word,hBound28,hOld28,hBound29,
    hOld30,h29f,h29r,hBound30,hOldCut30,h29ne,hOldHeads⟩ := hThirty
  obtain ⟨h28Saved,hWordSaved,h30Saved,S,L,J,i,p,
    hS,hL,hJ,hi,hTshape,hUshape,hSr,hLword,hPscan,hStateJ,hCutJ⟩ :=
    phase28_phase30_high_three_complete_sources (Q 28) T U P
      hBound28 hT hU hPne hTr hUword hMap28 hScan30
  have hSf : exitCarry S 1=1 := by
    simpa only [hTshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hSne : S≠[] := by
    intro hSnil
    have hLnil : L=[] := by
      simpa only [hSnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hLword
    have hPshape : P=[7] := by
      simpa only [hLnil,phase36Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hPscan.symm
    have hBad : (0:Nat)=1 := by
      simpa only [hPshape,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPr
    exact (by decide : (0:Nat)≠1) hBad
  have hLne : L≠[] := by
    intro hLnil
    cases S with
    | nil => exact hSne rfl
    | cons s C =>
      have hBad :
          ((s+1)%10+(s+exitCarry C.reverse 1)%10)::
            aligned C ((s+1)/10) 1=[] := by
        simpa only [aligned_cons] using hLword.symm.trans hLnil
      exact List.cons_ne_nil _ _ hBad
  refine ⟨hHighSaved,P,S,L,J,i,p,hPbound,hS,hL,hJ,hSne,hLne,hi,
    h31Full,?_,?_,hPr,hPf,hSr,hSf,hLword,?_,?_,hPscan,hStateJ,hCutJ⟩
  · simpa only [hTshape] using h29
  · simpa only [hUshape] using h30
  · simpa only [hTshape] using hMap28
  · simpa only [hRshape] using hFull30

theorem returning_phase33_seventeen_fourteen_five_phase29_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::5::B) :
    HighThreePhaseTwentyNinePreimage Q B := by
  exact phase33_high_three_phase29_sources Q B
    (returning_phase33_seventeen_fourteen_five_sources Q h B h33)

abbrev SevenSixEarlierHighThreeTwentyNineTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixEarlierHighThreeTrace Q W ∧
    ∃ B, Q 33=12::9::10::18::17::14::5::B ∧ HighThreePhaseTwentyNinePreimage Q B

theorem phase39_seven_six_earlier_high_three_phase29_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenSixEarlierHighThreeTrace Q W) :
    SevenSixEarlierHighThreeTwentyNineTrace Q W := by
  have hWholeSaved := hKeep
  obtain ⟨hHigh,B,h33,hActual⟩ := hKeep
  exact ⟨hWholeSaved,B,h33,phase33_high_three_phase29_sources Q B hActual⟩

theorem returning_phase39_seven_six_actual_earlier_high_three_phase29_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeTwentyNineTrace Q W := by
  exact phase39_seven_six_earlier_high_three_phase29_sources Q W
    (returning_phase39_seven_six_actual_earlier_high_three_sources Q h W hKeep hc3)

theorem returning_phase39_seven_six_earlier_high_three_phase29_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeTwentyNineTrace Q W := by
  exact phase39_seven_six_earlier_high_three_phase29_sources Q W
    (returning_phase39_seven_six_earlier_high_three_sources Q h W hPrefix hc3)

#print axioms phase33_high_three_phase29_sources
#print axioms returning_phase33_seventeen_fourteen_five_phase29_sources
#print axioms phase39_seven_six_earlier_high_three_phase29_sources
#print axioms returning_phase39_seven_six_actual_earlier_high_three_phase29_sources
#print axioms returning_phase39_seven_six_earlier_high_three_phase29_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierPhaseTwentyNine
end UniformCapLeftTailDynamics
