import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineLateTwentyTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFiveExclusion

/-! Exclude a joint physical Q1/Q3 prefix under the original five U9 guards.
The full late22 record remains, and the raw source5 contradiction is reused
only after identifying its H/D/Z/F/E with the SAME original words.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9PhaseTwoCoupledSelection B581Row107ZeroNineBothCoupledSameWord
open B581Row107ZeroNineLateTwentyTwoSameWord B581U9SevenFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFivePhysicalExclusion

theorem closing_b581_row107_u9_seven_five_physical_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineLateTwentyTwoData Q B ∧
      ∀ P T : List Nat,
        Q 1=[13,16,7,0,2,7,11,8,12,4,5,8,15,7,5]++P →
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T → False := by
  have hOld := closing_b581_row107_zero_nine_late_twenty_two_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,hOld.2.2,?_⟩
  intro P T hOne hThree
  have hBoth : ZeroNineBothCoupledData Q B :=
    hOld.2.2.earlier.earlier.earlier.earlier
  rcases hBoth.coupled with hFour|hDouble
  · obtain ⟨D,Z,F,E,J,hQ3,_⟩ := hFour
    have hh := congrArg (fun A : List Nat => (A.drop 11).headD 0)
      (hQ3.symm.trans hThree)
    simp only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] at hh
    omega
  · obtain ⟨D,Z,F,E,J,W,hQ3,hQ5,hDState,hDMap,hDExact,hQ1,
      hOpeningTerminal,hWForward,hWState,hWMap,hWExact,hInitialCases,
      hQ9,hQ11,hZState,hZMap,hZExact,hFState,hFMap,hFExact,
      hEState,hEMap,hEExact,hJReverse,hDNotSmall,hCases⟩ := hDouble
    have hDWord : D=7::T := by
      have hh := congrArg (fun A : List Nat => A.drop 13)
        (hQ3.symm.trans hThree)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    have hDHead : D.headD 0=7 := by rw [hDWord]; rfl
    have hWWord : W=8::15::7::5::P := by
      have hh := congrArg (fun A : List Nat => A.drop 11)
        (hQ1.symm.trans hOne)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    obtain ⟨x,y,H,l,s,i,hChoice,hRows,hForward,hState,hMap,hExact⟩ := hCases
    have hSame : x::y::H=8::15::7::5::P := hChoice.symm.trans hWWord
    have hx : x=8 := (List.cons.inj hSame).1
    have hRest : y::H=15::7::5::P := (List.cons.inj hSame).2
    have hy : y=15 := (List.cons.inj hRest).1
    have hHWord : H=7::5::P := (List.cons.inj hRest).2
    subst x
    subst y
    have hPorts : l=1 ∧ s=0 ∧ i=1 := by
      rcases hRows with h45|h810|h815
      · have hFalse : (8 : Nat)=4 := h45.1
        omega
      · have hFalse : (15 : Nat)=10 := h810.2.1
        omega
      · exact ⟨h815.2.2.1,h815.2.2.2.1,h815.2.2.2.2.1⟩
    rcases hPorts with ⟨rfl,rfl,rfl⟩
    exact phase2_u9_eight_fifteen_seven_five_impossible H D Z F E P
      hHWord (by simpa only [Nat.reduceSub] using hState) hMap
      (by simpa only [Nat.reduceSub,Nat.zero_add] using hExact)
      hDHead hDState hZState hDMap hDExact hZMap hZExact hFMap hEState

#print axioms closing_b581_row107_u9_seven_five_physical_exclusion
end B581Row107U9SevenFivePhysicalExclusion
end UniformCapLeftTailDynamics
