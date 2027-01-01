import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase49Preimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightSevenEightTwelvePreimage

/-! The SAME original C14 history supplies every phase46--48 premise.
The complete phase46--50 trace and earlier C14 record are retained.
Original Q47 has prefix16,11; original Q45 has prefix8,9.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortySixFiftyComplete PhaseFortyEightSevenEightTwelvePreimage
open PhaseSixtyOneThirteenFourteenPhase49Preimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenPhase47Prefix

private theorem padding_six_balance (c : Nat) : 6+c+1=7+c := by omega

structure ThirteenFourteenPhase47PrefixData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat) : Prop where
  earlier : ThirteenFourteenPhase49PreimageData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
  history46_50 : FortySixFiftyTrace Q
  map46 : paddedScan (Q 46) 1 1 (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10]
  image47 : Q 48=aligned (Q 47) 1 1
  map48 : paddedScan (Q 48) 1 0 (1+exitCarry (Q 48).reverse 0) 2=Q 49++[4]
  state47 : Terminal16State (Q 47++[10,13]) 7
  phase47_preimage : SevenEightTwelvePreimageData
    (Q 47) (15::8::5::V) ((Q 47).drop 2)
  word45 : Q 45=8::9::(Q 45).drop 2
  bounded45_remainder : bounded ((Q 45).drop 2)
  reverse45_remainder : exitCarry ((Q 45).drop 2).reverse 1=0
  nonempty45_remainder : (Q 45).drop 2≠[]

theorem fourteen_phase49_preimage_forces_phase47_prefix
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase49PreimageData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    ThirteenFourteenPhase47PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V := by
  have hHistory : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q h.phase49.earlier.returning).2.2.2.2
  have hSaved := hHistory
  obtain ⟨hEdges,L,h45word,hL,hLNe,hLr,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := hHistory
  have hMap46 : paddedScan (Q 46) 1 1
      (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10] := h46map
  have hMap48 : paddedScan (Q 48) 1 0
      (1+exitCarry (Q 48).reverse 0) 2=Q 49++[4] := h48map
  have hState47 : Terminal16State (Q 47++[10,13]) 7 := by
    have hs := padded_terminal16_state (Q 46) (Q 47++[10])
      1 1 (6+exitCarry (Q 46).reverse 1) 4 7
      h46 (by decide) (by decide) (by decide)
      (padding_six_balance (exitCarry (Q 46).reverse 1)) hMap46.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hImage47 : bounded (aligned (Q 47) 1 1) :=
    Eq.mp (congrArg bounded h48word) h48
  have hMap47 : paddedScan (aligned (Q 47) 1 1) 1 0
      (1+exitCarry (aligned (Q 47) 1 1).reverse 0) 2=
        (7::8::12::15::8::5::V)++[4] := by
    have hh : paddedScan (aligned (Q 47) 1 1) 1 0
        (1+exitCarry (aligned (Q 47) 1 1).reverse 0) 2=Q 49++[4] :=
      Eq.mp (congrArg (fun W : List Nat =>
        paddedScan W 1 0 (1+exitCarry W.reverse 0) 2=Q 49++[4]) h48word) hMap48
    exact hh.trans (congrArg (fun W : List Nat => W++[4]) h.word49)
  obtain ⟨S,hRaw⟩ := phase48_seven_eight_twelve_preimage
    (Q 47) (15::8::5::V) h47 hImage47 h47r h47f hState47 hMap47
  have hCanonicalRaw : SevenEightTwelvePreimageData
      (Q 47) (15::8::5::V) ((Q 47).drop 2) :=
    Eq.mp (congrArg (fun W : List Nat =>
      SevenEightTwelvePreimageData (Q 47) (15::8::5::V) W) hRaw.canonical_remainder) hRaw
  have h47Head : (Q 47).headD 0=16 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hRaw.source_word
    simpa only [List.headD_cons] using hh
  have hG : bounded (aligned L 0 1++[13+exitCarry L 0]) :=
    Eq.mp (congrArg bounded h46word) h46
  have hMapL : paddedScan (aligned L 0 1++[13+exitCarry L 0]) 1 1
      (6+exitCarry (aligned L 0 1++[13+exitCarry L 0]).reverse 1) 4=Q 47++[10] :=
    Eq.mp (congrArg (fun W : List Nat =>
      paddedScan W 1 1 (6+exitCarry W.reverse 1) 4=Q 47++[10]) h46word) hMap46
  obtain ⟨hLWord,hLTail,hLTailR,hLTailNe⟩ :=
    phase46_sixteen_source_nine L (Q 47) hL hG hLr h47Head hMapL
  have h45Word : Q 45=8::9::L.tail :=
    h45word.trans (congrArg (fun W : List Nat => 8::W) hLWord)
  have hDrop : (Q 45).drop 2=L.tail := by
    have hh := congrArg (fun W : List Nat => W.drop 2) h45Word
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have h45Canonical : Q 45=8::9::(Q 45).drop 2 :=
    h45Word.trans (congrArg (fun W : List Nat => 8::9::W) hDrop.symm)
  refine ⟨h,hSaved,hMap46,h48word,hMap48,hState47,hCanonicalRaw,h45Canonical,?_,?_,?_⟩
  · exact Eq.mp (congrArg bounded hDrop.symm) hLTail
  · exact Eq.mp (congrArg (fun W : List Nat => exitCarry W.reverse 1=0) hDrop.symm) hLTailR
  · exact Eq.mp (congrArg (fun W : List Nat => W≠[]) hDrop.symm) hLTailNe

#print axioms fourteen_phase49_preimage_forces_phase47_prefix
end PhaseSixtyOneThirteenFourteenPhase47Prefix
end UniformCapLeftTailDynamics
