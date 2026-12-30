import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11FourteenFifteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Original-parent exclusion using only its actual Q11/Q12/Q13 maps.
The B581 nine-cell guard and the later residual are not needed for this
particular prefix. No inverse coverage is asserted. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open PhaseTenTwelveSameWordTerminalState PhaseTwelveFourteenSameWordTerminalState
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open B581Row107Q11FourteenFifteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11FourteenFifteenSameWord

theorem closing_row107_excludes_q11_fourteen_fifteen
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧
      (Q 11).take 10≠q11FourteenFifteenPrefix := by
  refine ⟨hWhole,?_⟩
  intro hD10
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTen := hEleven.1
  rcases hTen with ⟨hParent,_,hD,_,_,_,hRow12,hTerminal,_,_,_⟩
  have hParentData := hParent
  rcases hParentData with ⟨_,hQ12,_,_,_,_,_,hMap12,_,_,_,_,_,_,_,_⟩
  let K := (Q 11).drop 10
  have hSplit : Q 11=q11FourteenFifteenPrefix++K := by
    rw [←hD10,List.take_append_drop]
  have hK : bounded K := by
    intro x hx
    apply hD x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hImage : Q 12=aligned (q11FourteenFifteenPrefix++K) 1 1 := by
    exact hRow12.trans (congrArg (fun X : List Nat => aligned X 1 1) hSplit)
  have hForward : exitCarry q11FourteenFifteenPrefix 1=1 := by rfl
  have hH : bounded (aligned K 1 1) := by
    intro x hx
    apply hQ12 x
    rw [hImage,aligned_append,hForward]
    exact List.mem_append.mpr (Or.inr hx)
  have hScan : paddedScan (Q 12) 0 0 (2+exitCarry (Q 12).reverse 0) 2=
      Q 13++[4] := by
    simpa only [PhaseTwelvePrefix.phase12Prefix,paddedScan] using hMap12
  have hFullMap : paddedScan (aligned (q11FourteenFifteenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourteenFifteenPrefix++K) 1 1).reverse 0) 2=
      Q 13++[4] := by
    simpa only [hImage] using hScan
  have hFixedTerminal : Terminal16State ((q11FourteenFifteenPrefix++K)++[10,13]) 6 := by
    rw [hSplit] at hTerminal
    exact hTerminal
  exact fourteen_fifteen_complete_map_impossible
    K (Q 13) hK hH hFullMap hC10 hFixedTerminal

#print axioms closing_row107_excludes_q11_fourteen_fifteen
end B581Row107Q11FourteenFifteenSameWord
end UniformCapLeftTailDynamics
