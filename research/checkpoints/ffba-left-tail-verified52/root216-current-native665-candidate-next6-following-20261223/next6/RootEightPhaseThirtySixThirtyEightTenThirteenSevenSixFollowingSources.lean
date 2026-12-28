import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixSixteenTenTwelveSources

/-! Actual same-Q continuation after the source16 selection.
Both whole trace layers are retained before the new necessary words.
SOURCE_ONLY_UNCOMPILED: author/API and native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixSourceSixteen
open PhaseThirtyFourThirtySixSixteenTenTwelveSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources

abbrev SevenSixSourceSixteenFollowingTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixTwelveSourceSixteenTrace Q W ∧
    ∃ (c w : Nat) (E Z D1 A : List Nat),
      bounded E ∧ bounded Z ∧ bounded D1 ∧ bounded A ∧
      E≠[] ∧ D1≠[] ∧
      Q 35=7::5::2::11::16::7::c::E ∧
      Q 36=14::10::5::3::13::15::w::Z ∧
      Q 37=8::6::6::8::7::10::12::D1 ∧
      Q 38=(12::12::16::15::1::5::A)++[8] ∧
      exitCarry E 0=1 ∧ exitCarry D1.reverse 0=0 ∧ exitCarry D1 1=0 ∧
      Z=aligned E 0 1 ∧ A=aligned D1 1 0 ∧
      ((c=3 ∧ w=6 ∧ exitCarry E.reverse 1=0) ∨
       (c=7 ∧ w=15 ∧ exitCarry E.reverse 1=1)) ∧
      D1++[4]=phase36Scan Z ((w+1)/10) ((w+exitCarry Z.reverse 0)%10) ∧
      W=phase38Scan A 0 ((5+exitCarry A.reverse 0)%10) ∧
      SmallPhase34Actual Q 16 (7::c::E)

theorem phase39_seven_six_actual_following_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixSourceSixteenFollowingTrace Q W := by
  have hWhole := phase39_seven_six_actual_source_sixteen Q W hKeep
  have hWholeSaved := hWhole
  obtain ⟨hSaved,B,H,D1,A,hB,hH,hD1,hA,hBne,hHne,hD1ne,
    h35,h36,h37,h38,hBf,hBr,hD1r,hD1f,hHword,hAword,hW,hMap36,hSmall⟩ := hWhole
  have hSmallSaved := hSmall
  obtain ⟨u,i,L,S,X,hL,hLne,hui,h33small,h34small,h35small,
    hS,hSne,hX,hXne,hSf,hSr,hXword,h32,h34first,h34last⟩ := hSmall
  obtain ⟨C,Y,hBshape,hHshape,hC,hY,hCne,hCr,hYword,h34new,h36new⟩ :=
    phase34_phase36_sixteen_ten_sources X B H D1
      hX hB hH hBne hBr hHword h34last hMap36
  obtain ⟨c,w,E,Z,hCshape,hYshape,hE,hZ,hZword,hRows,hTail⟩ :=
    phase36_zero_aligned_twelve_sources C Y D1 hC hY hCne hCr hYword h36new
  have h35new : Q 35=7::5::2::11::16::7::c::E := by
    simpa only [hBshape,hCshape] using h35
  have h36full : Q 36=14::10::5::3::13::15::w::Z := by
    simpa only [hHshape,hYshape] using h36
  have hcq : c/10=0 := by
    rcases hRows with ⟨hc,hw,hr⟩ | ⟨hc,hw,hr⟩
    · simp only [hc,Nat.reduceDiv]
    · simp only [hc,Nat.reduceDiv]
  have hEf : exitCarry E 0=1 := by
    simpa only [hBshape,hCshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hcq] using hBf
  have hEne : E≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hEf
    omega
  have hSmallNew : SmallPhase34Actual Q 16 (7::c::E) := by
    simpa only [hBshape,hCshape] using hSmallSaved
  exact ⟨hWholeSaved,c,w,E,Z,D1,A,hE,hZ,hD1,hA,hEne,hD1ne,
    h35new,h36full,h37,h38,hEf,hD1r,hD1f,hZword,hAword,hRows,hTail,hW,hSmallNew⟩

theorem phase39_seven_six_actual_following_prefixes
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixSourceSixteenFollowingTrace Q W ∧
      (((Q 35).take 7=[7,5,2,11,16,7,3] ∧
         (Q 36).take 7=[14,10,5,3,13,15,6]) ∨
       ((Q 35).take 7=[7,5,2,11,16,7,7] ∧
         (Q 36).take 7=[14,10,5,3,13,15,15])) := by
  have hWhole := phase39_seven_six_actual_following_sources Q W hKeep
  refine ⟨hWhole,?_⟩
  obtain ⟨hSaved,c,w,E,Z,D1,A,hE,hZ,hD1,hA,hEne,hD1ne,
    h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,hRows,hRest⟩ := hWhole
  rcases hRows with ⟨hc,hw,hr⟩ | ⟨hc,hw,hr⟩
  · left
    constructor
    · simpa only [hc] using congrArg (List.take 7) h35
    · simpa only [hw] using congrArg (List.take 7) h36
  · right
    constructor
    · simpa only [hc] using congrArg (List.take 7) h35
    · simpa only [hw] using congrArg (List.take 7) h36

theorem returning_phase39_seven_six_following_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixSourceSixteenFollowingTrace Q W := by
  exact phase39_seven_six_actual_following_sources Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 6 W (Or.inr rfl) hPrefix)

#print axioms phase39_seven_six_actual_following_sources
#print axioms phase39_seven_six_actual_following_prefixes
#print axioms returning_phase39_seven_six_following_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources
end UniformCapLeftTailDynamics
