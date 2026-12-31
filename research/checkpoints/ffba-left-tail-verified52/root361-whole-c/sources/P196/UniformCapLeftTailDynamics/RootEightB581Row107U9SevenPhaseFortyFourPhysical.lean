import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyThreePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseFortyThreeAlignedImage

/-! Original D7 phase43 alignment attached to the SAME physical Q44.
The image suffix is the actual Q44.drop3 and retains its own reflected
carry separately from the preceding Q43.drop3 carry.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyOneFortyFiveComplete
open B581Row107U9SevenPhaseFortyThreePhysical
open B581U9SevenPhaseFortyThreeAlignedImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseFortyFourPhysical

structure U9SevenPhaseFortyFourOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseFortyThreeOriginalData Q B
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let Z := (Q 43).drop 3
      let mu := exitCarry Z.reverse 0
      let H := (Q 44).drop 3
      mu≤1 ∧ Q 44=[12,14+mu,18-9*mu]++H ∧
        H=aligned Z 0 0 ∧ (Q 44).take 3=[12,14+mu,18-9*mu] ∧
        bounded H ∧ exitCarry H.reverse 0≤1 ∧
        phase44Prefix ([12,14+mu,18-9*mu]++H)=Q 45++[16]

theorem closing_b581_row107_u9_seven_phase44_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseFortyFourOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase43_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTraceCopy := hOld.2.2.earlier.physical_trace.2.2.2
  obtain ⟨hEdges,U,h42,h43,h44,h45,h41Forward,h42Word,h42Map,
      h43Forward,h43Reverse,h44Word,h44Map,h45Map,h45Word,hU,
      hUNe,hUReverse,h45Reverse,h46Word⟩ := hTraceCopy
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      late := ?_ }⟩
  intro X hThree
  let Z := (Q 43).drop 3
  let mu := exitCarry Z.reverse 0
  let H := (Q 44).drop 3
  obtain ⟨hHead33,hSixTrace,hWord43,hTake43,hZ,hLength,hNu,h42Reverse,
      hScan42,hState43,hTailState43,hSecond43,hThird43⟩ := hOld.2.2.late X hThree
  obtain ⟨hMu,hRawImage⟩ := phase43_six_seven_nine_aligned_image Z hZ
  have hImage43 :
      Q 44=aligned ([6,7,9]++Z) 0 0 :=
    h44Word.trans (congrArg (fun A : List Nat => aligned A 0 0) hWord43)
  have hFullImage :
      Q 44=[12,14+mu,18-9*mu]++aligned Z 0 0 :=
    hImage43.trans hRawImage
  have hCanonicalImage : H=aligned Z 0 0 :=
    congrArg (fun A : List Nat => A.drop 3) hFullImage
  have hWord44 : Q 44=[12,14+mu,18-9*mu]++H :=
    hFullImage.trans
      (congrArg (fun A : List Nat => [12,14+mu,18-9*mu]++A) hCanonicalImage.symm)
  have hTake44 : (Q 44).take 3=[12,14+mu,18-9*mu] :=
    congrArg (fun A : List Nat => A.take 3) hWord44
  have hH : bounded H := fun x hx => h44 x
    (by rw [hWord44]; exact List.mem_append.mpr (Or.inr hx))
  have hImageCarry : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hNextMap :
      phase44Prefix ([12,14+mu,18-9*mu]++H)=Q 45++[16] :=
    Eq.mp (congrArg (fun A : List Nat => phase44Prefix A=Q 45++[16])
      hWord44) h44Map
  exact ⟨hMu,hWord44,hCanonicalImage,hTake44,hH,hImageCarry,hNextMap⟩

#print axioms closing_b581_row107_u9_seven_phase44_physical
end B581Row107U9SevenPhaseFortyFourPhysical
end UniformCapLeftTailDynamics
