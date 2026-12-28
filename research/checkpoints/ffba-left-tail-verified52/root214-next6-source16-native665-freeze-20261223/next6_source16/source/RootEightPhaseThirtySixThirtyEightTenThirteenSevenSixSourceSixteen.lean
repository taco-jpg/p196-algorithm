import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixTwelveActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixElevenTenTwelveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourSmallOpeningActual

/-! The actual next6/unique12 trace selects the phase35 source16 arm.
The source11 arm uses the generic SAME-Q small-preimage theorem and
the exact equality-case phase34/36 obstruction. The complete supplied
actual trace, both full words, every residual map and the generic
preimage are retained. SOURCE_ONLY: independent/native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixFourCellSources
open PhaseThirtyFourThirtySixThreeSevenSources
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixTwelveActual
open PhaseThirtyFourThirtySixElevenTenTwelveExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixSourceSixteen

abbrev SevenSixTwelveSourceSixteenTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenEarlierActualTrace Q 6 W ∧
    ∃ B H D1 A : List Nat,
      bounded B ∧ bounded H ∧ bounded D1 ∧ bounded A ∧
      B≠[] ∧ H≠[] ∧ D1≠[] ∧
      Q 35=7::5::2::11::16::B ∧
      Q 36=14::10::5::3::13::H ∧
      Q 37=8::6::6::8::7::10::12::D1 ∧
      Q 38=(12::12::16::15::1::5::A)++[8] ∧
      exitCarry B 1=1 ∧ exitCarry B.reverse 1=0 ∧
      exitCarry D1.reverse 0=0 ∧ exitCarry D1 1=0 ∧
      H=aligned B 1 1 ∧ A=aligned D1 1 0 ∧
      W=phase38Scan A 0 ((5+exitCarry A.reverse 0)%10) ∧
      (10::12::D1)++[4]=
        phase36Scan H 1 ((13+exitCarry H.reverse 0)%10) ∧
      SmallPhase34Actual Q 16 B

theorem phase39_seven_six_actual_source_sixteen
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixTwelveSourceSixteenTrace Q W := by
  have hOriginal := hKeep
  obtain ⟨hSaved,D1,A,hD1,hA,h37,h38,hD1r,hD1f,hD1ne,hAword,hW⟩ :=
    phase39_seven_six_actual_twelve_sources Q W hKeep
  obtain ⟨hCoupled,d,c,a0,b0,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have hFourSaved := hFour
  obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour
  obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
    hMap34,hUword,hMap36,hDeep⟩ := hOpen
  obtain ⟨z,m,B0,M,A4,G,hKshape,hLshape,hJshape,hB0,hM,hA4,hA4ne,
    hMword,hB0f,hOldRows,hA4f,hA4r,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
  have hSame : d::a0::D=7::10::12::D1 :=
    congrArg (fun V : List Nat => V.tail.tail.tail.tail)
      (h37four.symm.trans h37)
  have hFullCut : (7::10::12::D1)++[4]=
      phase36Scan G 0 (3+exitCarry G.reverse 0) := by
    simpa only [hSame] using hTailCut
  obtain ⟨a,B,g,H,hAshape,hGshape,hB,hBne,hH,hHne,hHword,hBf,hRows,hStep⟩ :=
    phase36_aligned_three_seven_sources A4 G (10::12::D1) 7
      hA4 hA4ne hG hA4f hA4r hGword (Or.inr rfl) hFullCut
  rcases hRows with h3 | h11 | h16
  · exact False.elim ((by decide : (7:Nat)≠3) h3.1)
  · have h35eleven : Q 35=7::5::2::11::11::B := by
      simpa only [hJshape,hAshape,h11.2.1] using h35
    have hSmall :=
      (phase37_four_cell_small_preimages Q (d::a0::D) 11 B
        hCoupled hFourSaved h35eleven (by decide)).2.2
    obtain ⟨u,i,L,S0,X,hL,hLne,hui,h33small,h34small,h35small,
      hS0,hS0ne,hX,hXne,hS0f,hS0r,hXword,h32small,h34first,h34last⟩ := hSmall
    have hSame36 : (10::12::D1)++[4]=
        phase36Scan H 0 ((4+exitCarry H.reverse 0)%10) := by
      simpa only [h11.2.2.2,Nat.reduceDiv] using hStep
    exact False.elim (phase34_phase36_eleven_ten_twelve_impossible
      X B H D1 hX hB hH hBne h11.2.2.1 hHword h34last hSame36)
  · have h35sixteen : Q 35=7::5::2::11::16::B := by
      simpa only [hJshape,hAshape,h16.2.1] using h35
    have h36thirteen : Q 36=14::10::5::3::13::H := by
      simpa only [hGshape,h16.2.2.2] using hUshape
    have hSmall : SmallPhase34Actual Q 16 B :=
      (phase37_four_cell_small_preimages Q (d::a0::D) 16 B
        hCoupled hFourSaved h35sixteen (by decide)).2.2
    have hSame36 : (10::12::D1)++[4]=
        phase36Scan H 1 ((13+exitCarry H.reverse 0)%10) := by
      simpa only [h16.2.2.2,Nat.reduceDiv] using hStep
    exact ⟨hOriginal,B,H,D1,A,hB,hH,hD1,hA,hBne,hHne,hD1ne,
      h35sixteen,h36thirteen,h37,h38,hBf,h16.2.2.1,hD1r,hD1f,
      hHword,hAword,hW,hSame36,hSmall⟩

theorem phase39_seven_six_actual_source_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenEarlierActualTrace Q 6 W ∧
      (Q 35).take 5=[7,5,2,11,16] ∧ (Q 36).take 5=[14,10,5,3,13] := by
  obtain ⟨hSaved,B,H,D1,A,hB,hH,hD1,hA,hBne,hHne,hD1ne,h35,h36,hRest⟩ :=
    phase39_seven_six_actual_source_sixteen Q W hKeep
  exact ⟨hSaved,congrArg (List.take 5) h35,congrArg (List.take 5) h36⟩

#print axioms phase39_seven_six_actual_source_sixteen
#print axioms phase39_seven_six_actual_source_prefixes

end PhaseThirtySixThirtyEightTenThirteenSevenSixSourceSixteen
end UniformCapLeftTailDynamics
