import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourDoubleTenThirteenSmallExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourC6SeventeenBoundary
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixC6TwelveElevenNineCut

/-! SAME C6 data excludes phase6 prefixes13,9 and13,10. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFourDoubleTenThirteenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581C6ThirteenSmallExclusion
open B581PhaseSixC6TwelveElevenNineCut B581PhaseFourC6SeventeenBoundary
open B581PhaseFourDoubleTenThirteenSmallExclusion

theorem c6_twelve_double_ten_thirteen_small_impossible
    (V Z R : List Nat) (q : Nat) (hQ : q=9 ∨ q=10)
    (hC6 : C6TwelveElevenNineData V (11::17::10::10::13::q::Z) R) :
    False := by
  obtain ⟨P,a,W,s,k,hKWord,hPState,hPMap,hPScan,hVWord,hCases,
      hWState,hWMap,hWScan⟩ := hC6.1
  have hPWord : P=17::10::10::13::q::Z :=
    (List.cons.inj hKWord).2.symm
  rcases hCases with hThirteen | hEighteen
  · have hWFour : Terminal16State W 4 := by
      simpa only [hThirteen.1,Nat.reduceSub] using hWState
    have hWTarget :
        AlignedPaddedState W (17::((10::10::13::q::Z)++[10])) 1 1 1 8 4 1 := by
      simpa only [hPWord,hThirteen.2.1,List.cons_append] using hWMap
    obtain ⟨A,hWWord,hLiteral,hAMap,hAImage,hAExact⟩ :=
      phase4_terminal_four_seventeen_boundary W (10::10::13::q::Z)
        hWFour hWTarget
    exact phase4_excess_four_ten_ten_thirteen_small_impossible A Z q hQ hLiteral
      (by simpa only [List.cons_append] using hAMap) hAImage
      (by simpa only [List.cons_append] using hAExact)
  · have hWNine : Terminal16State W 9 := by
      simpa only [hEighteen.1,Nat.reduceSub] using hWState
    have hWTarget :
        AlignedPaddedState W (17::((10::10::13::q::Z)++[10])) 1 1 1 8 4 0 := by
      simpa only [hPWord,hEighteen.2.1,List.cons_append] using hWMap
    have hWExact : paddedScan (aligned W 1 1) 1 1
        (7+exitCarry (aligned W 1 1).reverse 1) 4=
          17::((10::10::13::q::Z)++[10]) := by
      simpa only [hPWord,hEighteen.2.2,Nat.reduceSub,List.cons_append] using hWScan
    obtain ⟨A,hWWord,hLiteral,hAState,hAMap,hAExact⟩ :=
      phase4_terminal_nine_seventeen_boundary W (10::10::13::q::Z)
        hWNine hWTarget hWExact
    exact phase4_terminal_ten_ten_thirteen_small_impossible A Z q hQ hAState
      (by simpa only [List.cons_append] using hAMap)
      (by simpa only [List.cons_append] using hAExact)

#print axioms c6_twelve_double_ten_thirteen_small_impossible
end B581C6ThirteenSmallExclusion
end UniformCapLeftTailDynamics
