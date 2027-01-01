import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase45Prefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyFourSixSevenPreimage

/-! SAME C14 history: the complete original44 map forces Q43 prefix6,7
and third9 or14; the complete original42 map then forces Q41 head10 or14.
The earlier45 record and both complete raw carriers remain retained.
No independent realization premise is introduced. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyOneFortyFiveComplete
open PhaseSixtyOneThirteenFourteenPhase45Prefix
open PhaseFortyTwoFortyFourSixSevenPreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenPhase43Prefix

structure ThirteenFourteenPhase43PrefixData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat) : Prop where
  earlier : ThirteenFourteenPhase45PrefixData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
  history41_45 : FortyOneFortyFiveTrace Q
  phase43_preimage : SixSevenPreimageData (Q 43) ((Q 45).drop 3) ((Q 43).drop 2)
  phase41_preimage : TenOrFourteenPreimageData (Q 41) (7::(Q 43).drop 2)
  word43 : Q 43=6::7::(Q 43).drop 2
  third43_heads : ((Q 43).drop 2).headD 0=9 ∨ ((Q 43).drop 2).headD 0=14
  head41_cases : (Q 41).headD 0=10 ∨ (Q 41).headD 0=14
  forward41 : exitCarry (Q 41) 1=1
  reverse41 : exitCarry (Q 41).reverse 1=1

theorem fourteen_phase45_prefix_forces_phase43_six_seven
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase45PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    ThirteenFourteenPhase43PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V := by
  have hHistory := h.history41_45
  have hSaved := hHistory
  obtain ⟨hEdges,L0,h42,h43,h44,h45,h41f,h42word,h42prefix,h43f,h43r,h44word,
    h44prefix,h45image,h45word0,hL0,hL0Ne,hL0r,h45r0,h46word0⟩ := hHistory
  have h43I : bounded (aligned (Q 43) 0 0) := by
    simpa only [← h44word] using h44
  have hMap44Image : paddedScan (aligned (Q 43) 0 0) 1 0
      (4+exitCarry (aligned (Q 43) 0 0).reverse 0) 8=Q 45++[16] := by
    simpa only [h44word] using h.map44
  have hTarget45 : Q 45++[16]=(8::9::5::(Q 45).drop 3)++[16] :=
    congrArg (fun W : List Nat => W++[16]) h.word45
  obtain ⟨J,hRaw⟩ := phase44_eight_nine_five_six_seven (Q 43) ((Q 45).drop 3)
    h43 h43I h43r h.state43 (hMap44Image.trans hTarget45)
  have hCanonical : SixSevenPreimageData (Q 43) ((Q 45).drop 3) ((Q 43).drop 2) :=
    Eq.mp (congrArg (fun W : List Nat => SixSevenPreimageData (Q 43) ((Q 45).drop 3) W)
      hRaw.canonical) hRaw
  have hWord43 : Q 43=6::7::(Q 43).drop 2 := hCanonical.source_word
  have h41 : bounded (Q 41) := by
    intro x hx
    exact hEdges.1.1 x (List.mem_append_left _ hx)
  have h41I : bounded (aligned (Q 41) 1 1) := by
    simpa only [← h42word] using h42
  have h41r : exitCarry (Q 41).reverse 1=1 :=
    (phase41_ten_aligned (Q 41) (Q 42) hEdges.1).2.1
  have hMap42Image : paddedScan (aligned (Q 41) 1 1) 0 0
      (5+exitCarry (aligned (Q 41) 1 1).reverse 0) 2=Q 43++[4] := by
    simpa only [h42word] using h.map42
  have hTarget43 : Q 43++[4]=(6::7::(Q 43).drop 2)++[4] :=
    congrArg (fun W : List Nat => W++[4]) hWord43
  have hRaw41 := phase42_six_source_ten_or_fourteen
    (Q 41) (7::(Q 43).drop 2) h41 h41I h41r (hMap42Image.trans hTarget43)
  have hHeads41 : (Q 41).headD 0=10 ∨ (Q 41).headD 0=14 := by
    rcases hRaw41.rows with hTen|hFourteen
    · exact Or.inl hTen.1
    · exact Or.inr hFourteen.1
  exact ⟨h,hSaved,hCanonical,hRaw41,hWord43,hCanonical.third_heads,hHeads41,h41f,h41r⟩

#print axioms fourteen_phase45_prefix_forces_phase43_six_seven
end PhaseSixtyOneThirteenFourteenPhase43Prefix
end UniformCapLeftTailDynamics
