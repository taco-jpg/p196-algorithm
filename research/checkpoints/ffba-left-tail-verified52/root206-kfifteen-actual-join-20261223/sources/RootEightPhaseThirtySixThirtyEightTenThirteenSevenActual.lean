import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! The actual phase39 prefix 11,6,10,13,7,1/6 on one returning Q.
The complete accepted head12 trace and whole four-cell phase34/36 trace
are kept. Their phase36 next-head bound excludes the raw row d7/a15.
SOURCE_ONLY: independent review and native compilation remain required. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix PhaseEightSixteenPrefix
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyFourThirtySixFourCellSources
open PhaseThirtyFourThirtySixThreeSevenSources
open PhaseThirtySixThirtyEightTenThirteenSevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenActual

def SevenEarlierThreeRows (d c a b r : Nat) : Prop :=
  (d=3 ∧ c=6 ∧ a=0 ∧ b=1 ∧ r=1) ∨
  (d=3 ∧ c=6 ∧ a=5 ∧ b=10 ∧ r=0) ∨
  (d=7 ∧ c=15 ∧ a=10 ∧ b=1 ∧ r=1)

abbrev SevenEarlierActualTrace (Q : Nat → List Nat) (u : Nat) (W : List Nat) : Prop :=
  Head12CompleteTrace Q ∧
    ∃ (d c a b : Nat) (D R T S : List Nat),
      Q 37=8::T ∧ Q 38=S++[8] ∧ Q 39=11::6::10::13::7::u::W ∧
      bounded (Q 36) ∧ bounded T ∧ bounded S ∧ bounded D ∧ bounded R ∧
      exitCarry T 0=0 ∧ exitCarry T.reverse 0=0 ∧
      T=6::6::8::d::a::D ∧ S=12::12::16::c::b::R ∧
      S=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
      phase18Prefix (Q 36)=(8::T)++[4] ∧
      phase8Prefix S 8=11::6::10::13::7::u::W ∧
      Phase37FourCellOpeningTrace Q (d::a::D) ∧
      D≠[] ∧ R≠[] ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned D (a/10) 0 ∧
      (d=7 → a≤14) ∧
      SevenEarlierThreeRows d c a b (exitCarry D.reverse 0) ∧
      u::W=phase38Scan R (b/10) ((b+exitCarry R.reverse 0)%10)

theorem returning_phase39_ten_thirteen_seven_actual
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (u : Nat) (W : List Nat) (hu : u=1 ∨ u=6)
    (hPrefix : Q 39=11::6::10::13::7::u::W) :
    SevenEarlierActualTrace Q u W := by
  have hCoupled := returning_phase33_head12_complete_coupling Q h
  have hEarly := hCoupled.2.1
  have h37 := hCoupled.2.2.1
  obtain ⟨T,S,L,hQ37,hT,hTne,hTf,hTr,hSword,hS,hQ38,
    hLword,hL,hQ39,hRest37⟩ := h37
  have h36 : phase18Prefix (Q 36)=(8::T)++[4] := by
    simpa only [hQ37] using
      hEarly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : bounded (Q 36) :=
    hEarly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h38 : phase8Prefix S 8=11::6::10::13::7::u::W :=
    hLword.symm.trans (hQ39.symm.trans hPrefix)
  obtain ⟨hKeep36,hKeep38,d,c,a,b,D,R,hTfull,hSfull,hD,hR,
    hDne,hRne,hRword,hRows,hcut⟩ :=
    phase36_phase38_ten_thirteen_seven_one_six_sources (Q 36) T S W u
      hU hT hS hTr hSword h36 hu h38
  have h37full : Q 37=8::6::6::8::d::a::D := by
    simpa only [hTfull] using hQ37
  have hFour := returning_phase37_eight_six_six_eight_sources Q h (d::a::D) h37full
  have hUpper : d=7 → a≤14 := by
    intro hd7
    obtain ⟨K,L4,J,h33,h34,h35,h37four,hOpen⟩ := hFour.2
    obtain ⟨hK,hKne,hL4,hJ,hU4,hKr,hKf,hJf,hJr,hLword4,
      hMap34,hUword,hMap36,hDeep⟩ := hOpen
    obtain ⟨x,m,B,M,A,G,hKshape,hLshape,hJshape,hB,hM,hA,hAne,
      hMword,hBf,hOldRows,hAf,hAr,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
    have hCutSeven : (7::a::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) := by
      simpa only [hd7] using hTailCut
    have hBound := phase36_seven_following_upper G (a::D) hG hCutSeven
    simpa only [List.cons_append,List.headD_cons] using hBound
  have hThree : SevenEarlierThreeRows d c a b (exitCarry D.reverse 0) := by
    rcases hRows with h0 | h5 | h10 | h15
    · exact Or.inl h0
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h10)
    · have hBound := hUpper h15.1
      have ha15 := h15.2.2.1
      omega
  exact ⟨hCoupled,d,c,a,b,D,R,T,S,hQ37,hQ38,hPrefix,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour.2,
    hDne,hRne,hRword,hUpper,hThree,hcut⟩

#print axioms returning_phase39_ten_thirteen_seven_actual

end PhaseThirtySixThirtyEightTenThirteenSevenActual
end UniformCapLeftTailDynamics
