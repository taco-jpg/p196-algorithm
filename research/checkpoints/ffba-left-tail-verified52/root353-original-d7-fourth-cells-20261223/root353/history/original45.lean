import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyFourPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseFortyFourFullCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixInnerWord

/-! Original D7 phase44 terminal16 cut attached to the SAME physical Q45.
Both complete residual maps and terminal states survive. Nonempty image
and target suffixes are conclusions. Existing accepted phase46 inner-word
transport fixes terminal14 and supplies the complete original Q47 map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyOneFortyFiveComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortySixFiftyComplete PhaseFortySixInnerWord
open B581Row107U9SevenPhaseFortyFourPhysical B581U9SevenPhaseFortyFourFullCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseFortyFivePhysical

structure U9SevenPhaseFortyFiveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseFortyFourOriginalData Q B
  physical_trace : FortySixFiftyTrace Q ∧ FortySixInnerTrace Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let Z := (Q 43).drop 3
      let mu := exitCarry Z.reverse 0
      let H := (Q 44).drop 3
      let nu := exitCarry H.reverse 0
      let v := (18-9*mu+nu)/10
      let p := (18-9*mu+nu)%10
      let T := (Q 45).drop 3
      Q 45=[8,8+mu,13-8*mu+v]++T ∧
        (Q 45).take 3=[8,8+mu,13-8*mu+v] ∧
        bounded ([12,14+mu,18-9*mu]++H) ∧
        bounded T ∧ T.length=H.length ∧
        nu≤1 ∧ v≤1 ∧ p≤9 ∧ exitCarry (Q 44).reverse 0=1 ∧
        p+10*v=18-9*mu+nu ∧
        paddedScan H 1 0 p 8=T++[16] ∧
        Terminal16State (Q 45++[16,16]) 5 ∧
        Terminal16State (T++[16,16]) (19-9*mu-10*v) ∧
        (mu=0 → v=1 ∧ p=8+nu ∧ 13-8*mu+v=14) ∧
        (mu=1 → v=nu ∧ p=9*(1-nu) ∧ 13-8*mu+v=5+nu) ∧
        H≠[] ∧ T≠[] ∧
        (Q 45).tail=[8+mu,13-8*mu+v]++T ∧
        exitCarry ([8+mu,13-8*mu+v]++T).reverse 1=0 ∧
        exitCarry ([8+mu,13-8*mu+v]++T) 0=1 ∧
        Q 46=aligned ([8+mu,13-8*mu+v]++T) 0 1++[14] ∧
        Q 47=phase46Prefix (aligned ([8+mu,13-8*mu+v]++T) 0 1)

theorem closing_b581_row107_u9_seven_phase45_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseFortyFiveOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase44_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTraceCopy := hOld.2.2.earlier.earlier.physical_trace.2.2.2
  obtain ⟨hEdges,U0,h42,h43,h44,h45,h41Forward,h42Word,h42Map,
      h43Forward,h43Reverse,h44Word,h44Map,h45Map,h45Word0,hU0,
      hU0Ne,hU0Reverse,h45Reverse,h46Word0⟩ := hTraceCopy
  have hPhysical := returning_phase46_inner_word Q h
  have hLateTrace := hPhysical.2.2.2.2.1
  have hInnerTrace := hPhysical.2.2.2.2.2
  have hInnerCopy := hInnerTrace
  obtain ⟨U,h45Word,hU,hUNe,hUReverse,hUForward,h46Word,h47Word⟩ := hInnerCopy
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := ⟨hLateTrace,hInnerTrace⟩
      late := ?_ }⟩
  intro X hThree
  let Z := (Q 43).drop 3
  let mu := exitCarry Z.reverse 0
  let H := (Q 44).drop 3
  let nu := exitCarry H.reverse 0
  let v := (18-9*mu+nu)/10
  let p := (18-9*mu+nu)%10
  let T := (Q 45).drop 3
  obtain ⟨hMu,hWord44,hHImage,hTake44,hH,hNuBound,hMap44⟩ :=
    hOld.2.2.late X hThree
  obtain ⟨T0,hWord45,hDrop45,hTake45,hSource,hT,hLength,hNu,hV,hP,
      hWholeReverse,hCell,hTail,hWholeState,hTailState,hMuZero,hMuOne,hHNe,hTNe⟩ :=
    phase44_u9_seven_three_cell_complete_cut H (Q 45) mu hMu hH h45 hMap44
  subst T0
  have hPhysicalReverse : exitCarry (Q 44).reverse 0=1 := by
    simpa only [hWord44] using hWholeReverse
  have hTail45 : (Q 45).tail=[8+mu,13-8*mu+v]++T :=
    congrArg List.tail hWord45
  have hUWord : U=[8+mu,13-8*mu+v]++T := by
    have hBoth : (8::U)=[8,8+mu,13-8*mu+v]++T :=
      h45Word.symm.trans hWord45
    exact congrArg List.tail hBoth
  have hActualReverse : exitCarry ([8+mu,13-8*mu+v]++T).reverse 1=0 := by
    simpa only [hUWord] using hUReverse
  have hActualForward : exitCarry ([8+mu,13-8*mu+v]++T) 0=1 := by
    simpa only [hUWord] using hUForward
  have hActual46 :
      Q 46=aligned ([8+mu,13-8*mu+v]++T) 0 1++[14] := by
    simpa only [hUWord] using h46Word
  have hActual47 :
      Q 47=phase46Prefix (aligned ([8+mu,13-8*mu+v]++T) 0 1) := by
    simpa only [hUWord] using h47Word
  exact ⟨hWord45,hTake45,hSource,hT,hLength,hNu,hV,hP,
    hPhysicalReverse,hCell,hTail,hWholeState,hTailState,hMuZero,hMuOne,
    hHNe,hTNe,hTail45,hActualReverse,hActualForward,hActual46,hActual47⟩

#print axioms closing_b581_row107_u9_seven_phase45_physical
end B581Row107U9SevenPhaseFortyFivePhysical
end UniformCapLeftTailDynamics
