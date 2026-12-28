import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixSevenTenSixteenObstruction

/-! The actual next6 branch has one seven-coefficient phase37 prefix.
The same FourCell terminal4 cut eliminates x=16 using the existing
reverse-carry obstruction. Every output retains the supplied whole actual
trace. SOURCE_ONLY: independent source review and native compilation pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixFourCellSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixTenSources
open PhaseThirtyFourThirtySixThreeFiveExclusion
open PhaseThirtySixSevenTenSixteenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixTwelveActual

theorem phase39_seven_six_actual_twelve_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      ∃ D1 A : List Nat, bounded D1 ∧ bounded A ∧
        Q 37=8::6::6::8::7::10::12::D1 ∧
        Q 38=(12::12::16::15::1::5::A)++[8] ∧
        exitCarry D1.reverse 0=0 ∧ exitCarry D1 1=0 ∧ D1≠[] ∧
        A=aligned D1 1 0 ∧
        W=phase38Scan A 0 ((5+exitCarry A.reverse 0)%10) := by
  have hTen := (phase39_seven_six_actual_two_prefixes Q W hKeep).2.1
  obtain ⟨hSaved,x,g,D1,A,hD1,hA,h37,h38,hAword,hSelected,hRest⟩ :=
    phase39_seven_six_actual_ten_next_sources Q W hKeep hTen
  refine ⟨hKeep,?_⟩
  obtain ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hActualT : T=6::6::8::7::10::x::D1 :=
    congrArg List.tail (hQ37.symm.trans h37)
  rcases hSelected with h12 | h16
  · have hDf : exitCarry D1 1=0 := by
      have hf : exitCarry (6::6::8::7::10::12::D1) 0=0 := by
        simpa only [hActualT,h12.1] using hTf
      change exitCarry D1 1=0 at hf
      exact hf
    have hD1ne : D1≠[] := by
      intro hn
      have hbad : (1:Nat)=0 := by
        simpa only [hn,exitCarry] using hDf
      exact (by decide : (1:Nat)≠0) hbad
    refine ⟨D1,A,hD1,hA,?_,?_,h12.2.1,hDf,hD1ne,hAword,?_⟩
    · simpa only [h12.1] using h37
    · simpa only [h12.2.2] using h38
    · simpa only [h12.2.2,Nat.reduceDiv] using hRest
  · exfalso
    obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour
    obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
      hMap34,hUword,hMap36,hDeep⟩ := hOpen
    obtain ⟨z,m,B,M,A4,G,hKshape,hLshape,hJshape,hB,hM,hA4,hA4ne,
      hMword,hBf,hOldRows,hA4f,hA4r,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
    have hActual37 : Q 37=8::6::6::8::7::10::16::D1 := by
      simpa only [h16.1] using h37
    have hSame : d::a::D=7::10::16::D1 :=
      congrArg (fun L : List Nat => L.tail.tail.tail.tail)
        (h37four.symm.trans hActual37)
    have hSameCut : (7::10::16::D1)++[4]=
        phase36Scan G 0 (3+exitCarry G.reverse 0) := by
      simpa only [hSame] using hTailCut
    exact phase36_seven_ten_sixteen_reverse_one_impossible
      G D1 hG hD1 h16.2.1 hSameCut

theorem phase39_seven_six_actual_unique_prefix
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      (Q 37).take 7=[8,6,6,8,7,10,12] := by
  obtain ⟨hSaved,D1,A,hD1,hA,h37,hRest⟩ :=
    phase39_seven_six_actual_twelve_sources Q W hKeep
  exact ⟨hSaved,congrArg (List.take 7) h37⟩

#print axioms phase39_seven_six_actual_twelve_sources
#print axioms phase39_seven_six_actual_unique_prefix

end PhaseThirtySixThirtyEightTenThirteenSevenSixTwelveActual
end UniformCapLeftTailDynamics
