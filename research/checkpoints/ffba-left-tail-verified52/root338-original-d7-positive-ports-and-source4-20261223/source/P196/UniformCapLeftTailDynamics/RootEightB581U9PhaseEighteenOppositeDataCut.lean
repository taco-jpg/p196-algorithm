import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenB581ResidualOppositeCarries
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseEighteenResidualCut

/-! Original B581 z0/e1 phase18 transport at the canonical drop9 cut.
The old full map and stored prefixes are consumed unchanged. The final4
border and the separate phase18 image bound remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenEighteenB581ForwardSources PhaseSixteenB581ResidualOppositeCarries
open B581U9PhaseEighteenResidualCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseEighteenOppositeDataCut

theorem b581_zero_one_phase18_complete_residual
    (B E S : List Nat)
    (hE : bounded E) (hImage : bounded (aligned E 1 1))
    (hData : B581PhaseSixteenOppositeData B E S)
    (hZero : exitCarry (aligned (B.drop 9) 1 1).reverse 1=0) :
    AlignedPaddedState (E.drop 9) (S.drop 9++[4]) 1 1 0 3 2 1 ∧
      paddedScan (aligned (E.drop 9) 1 1) 1 0
        (2+exitCarry (aligned (E.drop 9) 1 1).reverse 0) 2=S.drop 9++[4] := by
  have hOpposite := hData.opposite_residual_carries
  have hEPort : exitCarry (E.drop 9).reverse 1=1 := by
    rw [hZero] at hOpposite
    omega
  have hEPrefix : E.take 9=b581EPrefix 0 := by
    simpa only [hZero] using hData.earlier.phase17_prefix
  have hSPrefix : S.take 9=b581SPrefix 0 1 := by
    simpa only [hZero,hEPort] using hData.earlier.phase19_prefix
  have hEWord : E=b581EPrefix 0++E.drop 9 := by
    calc
      E=E.take 9++E.drop 9 := (List.take_append_drop 9 E).symm
      _=b581EPrefix 0++E.drop 9 :=
        congrArg (fun A : List Nat => A++E.drop 9) hEPrefix
  have hSWord : S=b581SPrefix 0 1++S.drop 9 := by
    calc
      S=S.take 9++S.drop 9 := (List.take_append_drop 9 S).symm
      _=b581SPrefix 0 1++S.drop 9 :=
        congrArg (fun A : List Nat => A++S.drop 9) hSPrefix
  let H := aligned (E.drop 9) 1 1
  have hForward : exitCarry (b581EPrefix 0) 1=1 := by rfl
  have hFixed : aligned (b581EPrefix 0) 1 1=b581EImage 0 1 := by rfl
  have hImageSplit : aligned E 1 1=b581EImage 0 1++H := by
    calc
      aligned E 1 1=aligned (b581EPrefix 0++E.drop 9) 1 1 :=
        congrArg (fun A : List Nat => aligned A 1 1) hEWord
      _=b581EImage 0 1++H := by
        rw [aligned_append,hEPort,hForward,hFixed]
  have hV : bounded (E.drop 9) := fun a ha => hE a
    (by rw [hEWord]; exact List.mem_append.mpr (Or.inr ha))
  have hH : bounded H := fun a ha => hImage a
    (by rw [hImageSplit]; exact List.mem_append.mpr (Or.inr ha))
  have hHBit : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
  have hLastPad : (12+exitCarry H.reverse 0)%10=
      2+exitCarry H.reverse 0 := by omega
  have hFixedDrop :
      (paddedScan (b581EImage 0 1++H) 0 0
        (3+exitCarry (b581EImage 0 1++H).reverse 0) 2).drop 9=
      paddedScan H 1 0 (2+exitCarry H.reverse 0) 2 := by
    simp only [b581EImage,Nat.reduceMul,Nat.reduceAdd,
      List.cons_append,List.nil_append,padded_scan_cons,
      Nat.reduceDiv,Nat.reduceMod,List.drop_succ_cons,List.drop_zero,hLastPad]
  have hMapImage : paddedScan (b581EImage 0 1++H) 0 0
      (3+exitCarry (b581EImage 0 1++H).reverse 0) 2=S++[4] := by
    simpa only [hImageSplit] using hData.earlier.phase18_map
  have hDrop := congrArg (fun A : List Nat => A.drop 9) hMapImage
  have hTargetDrop : (S++[4]).drop 9=S.drop 9++[4] := by
    have hh := congrArg (fun A : List Nat => (A++[4]).drop 9) hSWord
    simpa only [b581SPrefix,Nat.reduceMul,Nat.reduceAdd,List.append_assoc,
      List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hExact : paddedScan H 1 0 (2+exitCarry H.reverse 0) 2=S.drop 9++[4] :=
    hFixedDrop.symm.trans (hDrop.trans hTargetDrop)
  have hFrame : AlignedPaddedState (E.drop 9) (S.drop 9++[4]) 1 1 0 3 2 1 :=
    { source_bounded := hV
      image_bounded := hH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hEPort
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry H.reverse 0,by decide,
        by dsimp only [H]; omega,hExact⟩ }
  exact ⟨hFrame,hExact⟩

theorem b581_u9_phase18_opposite_complete_cut
    (B E S K : List Nat)
    (hE : bounded E) (hImage : bounded (aligned E 1 1))
    (hData : B581PhaseSixteenOppositeData B E S)
    (hZero : exitCarry (aligned (B.drop 9) 1 1).reverse 1=0)
    (hVWord : E.drop 9=18::13::K)
    (hKReverse : exitCarry K.reverse 1=0) :
    ∃ P, S.drop 9=12::16::P ∧ S.drop 11=P ∧
      Terminal16State (P++[4,10]) 7 ∧
      AlignedPaddedState K (P++[4]) 1 1 0 7 2 0 ∧
      paddedScan (aligned K 1 1) 0 0
        (7+exitCarry (aligned K 1 1).reverse 0) 2=P++[4] := by
  obtain ⟨hFrame,hExact⟩ :=
    b581_zero_one_phase18_complete_residual B E S hE hImage hData hZero
  obtain ⟨P,hPWord,hStateP,hPFrame,hPExact⟩ :=
    phase18_eighteen_thirteen_complete_cut K (S.drop 9) hKReverse
      (by simpa only [hVWord] using hFrame)
      (by simpa only [hVWord] using hExact)
  have hPrefix : S.take 9=[13,5,13,12,5,0,5,13,11] := by
    simpa only [hZero,Nat.reduceAdd] using hData.phase19_prefix
  have hPhysical : S=[13,5,13,12,5,0,5,13,11]++(12::16::P) := by
    calc
      S=S.take 9++S.drop 9 := (List.take_append_drop 9 S).symm
      _=[13,5,13,12,5,0,5,13,11]++S.drop 9 :=
        congrArg (fun A : List Nat => A++S.drop 9) hPrefix
      _=[13,5,13,12,5,0,5,13,11]++(12::16::P) :=
        congrArg (fun A : List Nat => [13,5,13,12,5,0,5,13,11]++A) hPWord
  have hDropEleven : S.drop 11=P := by
    have hh := congrArg (fun A : List Nat => A.drop 11) hPhysical
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  exact ⟨P,hPWord,hDropEleven,hStateP,hPFrame,hPExact⟩

#print axioms b581_zero_one_phase18_complete_residual
#print axioms b581_u9_phase18_opposite_complete_cut
end B581U9PhaseEighteenOppositeDataCut
end UniformCapLeftTailDynamics
