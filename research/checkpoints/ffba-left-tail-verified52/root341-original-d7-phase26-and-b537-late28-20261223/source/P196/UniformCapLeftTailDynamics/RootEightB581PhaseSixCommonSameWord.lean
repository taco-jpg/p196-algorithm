import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixThreeTail
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixSevenTail
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Common phase6 source cases on the SAME closing Q/B/n.
The fixed Q7 cut8 is independent of n. Source[10,13], target[4],
separate ports and exact scan inlets survive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseThreeFiveSameWordPredecessor PhaseFiveSevenSameWordPredecessor
open B581PhaseSixThreeTail B581PhaseSixSevenTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixCommonSameWord

def B581PhaseSixCommonData (S Z : List Nat) : Prop :=
  (∃ X, S=3::2::3::X ∧ Terminal16State (X++[10,13]) 3 ∧
    AlignedPaddedState X (7::Z) 0 1 0 6 2 0 ∧
    paddedScan (aligned X 0 1) 0 0
      (6+exitCarry (aligned X 0 1).reverse 0) 2=7::Z) ∨
  (∃ X, S=3::2::7::X ∧ Terminal16State (X++[10,13]) 7 ∧
    AlignedPaddedState X (7::Z) 0 1 0 6 2 1 ∧
    paddedScan (aligned X 0 1) 1 0
      (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z) ∨
  (∃ X, S=7::12::7::X ∧ Terminal16State (X++[10,13]) 1 ∧
    AlignedPaddedState X (7::Z) 0 1 0 6 2 0 ∧
    paddedScan (aligned X 0 1) 1 0
      (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z)

theorem closing_q7_eight_eleven_ten_phase6_cases
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧
      B581PhaseSixCommonData (Q 5)
        (8::8::1::c::((Q 7).drop 8++[4])) := by
  have hFive : PhaseFiveSevenPredecessorPrefix Q B n := hWhole.1.1.1.1
  have hThree : ThreeFiveSameWordData Q := hWhole.1.1.1.2.2
  have hSixBound : bounded (Q 6) := by
    rcases hFive.1.2 with
      ⟨U0,V0,a0,A0,hV0,hU0,hUne0,h70,hUr0,hUf0,h80,h8f0,
        hA0,hAne0,h60,ha0,hPrefix60,hResidual60,h6f0,h6r0,hQ60,_⟩
    exact hQ60
  rcases hFive.2 with
    ⟨U,V,a,A,b,C,hVword,hQ7,hQ6,hQ5,hQ8,hQ5Bound,hCBound,hCne,
      hAlignment5,hQ5Forward,hQ5Reverse,hFront,hCForward,hAlignedC,
      hFullMap,hTailMap,hVState,hLen56,hLen67,hTake5,hMember5⟩
  have hABound : bounded A := by
    intro x hx
    apply hSixBound x
    rw [hQ6]
    exact List.mem_cons_of_mem a hx
  have hCImage : bounded (aligned C 0 1) := by
    simpa only [hAlignedC] using hABound
  have hImageBit : exitCarry (aligned C 0 1).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun x hx => hCImage x (List.mem_reverse.mp hx))
  let H := (Q 7).drop 8
  let Z := 8::8::1::c::(H++[4])
  have hQ7Split : Q 7=[8,11,10,7,8,8,1,c]++H := by
    dsimp only [H]
    rw [←hQ7Eight,List.take_append_drop]
  have hUWord : U=11::10::7::8::8::1::c::H := by
    have h := hQ7.symm.trans hQ7Split
    have hCons : 8::U=8::11::10::7::8::8::1::c::H := by
      simpa only [List.cons_append,List.nil_append] using h
    exact (List.cons.inj hCons).2
  have hTarget : U++[4]=11::10::7::Z := by
    simp only [hUWord,List.cons_append,Z]
  have hTransport := hTailMap.trans hTarget
  have hZ : Z≠[] := by simp [Z]
  unfold B581PhaseSixCommonData
  rcases hFront with ⟨hA,hB,hReverse⟩ | ⟨hA,hB,hReverse⟩
  · have hState : Terminal16State (C++[10,13]) 2 :=
      terminal16_normal_step (C++[10,13]) 1 3
        (by simpa only [hQ5,hB,List.cons_append] using hThree.terminal_five)
        (by decide) (by decide)
    have hMod : (7+exitCarry (aligned C 0 1).reverse 0)%10=
        7+exitCarry (aligned C 0 1).reverse 0 := by omega
    have hScan : paddedScan (aligned C 0 1) 0 0
        (7+exitCarry (aligned C 0 1).reverse 0) 2=11::10::7::Z := by
      simpa only [hA,Nat.reduceDiv,hMod] using hTransport
    have hMap : AlignedPaddedState C (11::10::7::Z) 0 1 0 7 2 0 :=
      { source_bounded := hCBound
        image_bounded := hCImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨0,7+exitCarry (aligned C 0 1).reverse 0,
          by decide,by omega,hScan⟩ }
    rcases phase6_terminal_two_eleven_ten_seven C Z hZ hState hMap hScan with
      ⟨X,hWord,hXState,hXMap,hXScan⟩ | ⟨X,hWord,hXState,hXMap,hXScan⟩
    · have hSource : Q 5=3::2::3::X := by
        simpa only [hB,hWord] using hQ5
      exact ⟨hWhole,Or.inl ⟨X,hSource,hXState,hXMap,hXScan⟩⟩
    · have hSource : Q 5=3::2::7::X := by
        simpa only [hB,hWord] using hQ5
      exact ⟨hWhole,Or.inr (Or.inl ⟨X,hSource,hXState,hXMap,hXScan⟩)⟩
  · have hState : Terminal16State (C++[10,13]) 6 :=
      terminal16_normal_step (C++[10,13]) 1 7
        (by simpa only [hQ5,hB,List.cons_append] using hThree.terminal_five)
        (by decide) (by decide)
    have hMod : (16+exitCarry (aligned C 0 1).reverse 0)%10=
        6+exitCarry (aligned C 0 1).reverse 0 := by omega
    have hScan : paddedScan (aligned C 0 1) 1 0
        (6+exitCarry (aligned C 0 1).reverse 0) 2=11::10::7::Z := by
      simpa only [hA,Nat.reduceDiv,hMod] using hTransport
    have hMap : AlignedPaddedState C (11::10::7::Z) 0 1 0 7 2 1 :=
      { source_bounded := hCBound
        image_bounded := hCImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨1,6+exitCarry (aligned C 0 1).reverse 0,
          by decide,by omega,hScan⟩ }
    obtain ⟨X,hWord,hXState,hXMap,hXScan⟩ :=
      phase6_terminal_six_eleven_ten C Z hState hMap hScan
    have hSource : Q 5=7::12::7::X := by
      simpa only [hB,hWord] using hQ5
    exact ⟨hWhole,Or.inr (Or.inr ⟨X,hSource,hXState,hXMap,hXScan⟩)⟩

#print axioms closing_q7_eight_eleven_ten_phase6_cases
end B581PhaseSixCommonSameWord
end UniformCapLeftTailDynamics
