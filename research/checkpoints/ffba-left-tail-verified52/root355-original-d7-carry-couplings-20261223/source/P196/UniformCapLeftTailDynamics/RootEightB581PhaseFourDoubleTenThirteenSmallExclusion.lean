import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourDoubleTenThirteenTwelveExclusion

/-! The original U4 small-q phase4 obstruction reuses both complete
leading10,10 transports unchanged. The final10 border, literal excess14,
image-zero condition and original outer inlets remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B581PhaseFourDoubleTenThirteenSmallExclusion

theorem phase4_terminal_three_thirteen_small_impossible
    (C Z : List Nat) (q : Nat) (hQ : q=9 ∨ q=10) (hZ : Z≠[])
    (hState : Terminal16State C 3)
    (hMap : AlignedPaddedState C (13::q::Z) 0 1 1 9 4 1) : False := by
  obtain ⟨c,X,s,k,hWord,hc,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step C (q::Z) 0 1 1 9 4 1 4
      hMap (by simp) (by decide) (by decide)
  have hUpper : c≤13 := by
    have hh := (terminal16_head_bounds C 3 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : c=12 ∧ s=0 := by omega
  obtain ⟨hC,hS⟩ := hValues
  have hXState : Terminal16State X 9 :=
    terminal16_normal_step X 3 12
      (by simpa only [hWord,hC] using hState) (by decide) (by decide)
  have hQBounds : 9≤q ∧ q≤10 := by
    rcases hQ with hNine | hTen <;> omega
  have hDelta : 4+(q-4)=q := by omega
  have hXMap : AlignedPaddedState X ((4+(q-4))::Z) 1 1 1 4 4 0 := by
    simpa only [hS,hDelta] using hTail
  obtain ⟨x,T,r,j,hXWord,hx,hr,hj,hXCell,hTMap⟩ :=
    aligned_padded_normal_step X Z 1 1 1 4 4 0 (q-4)
      hXMap hZ (by omega) (by omega)
  have hLower : 9≤x+1 := by
    have hh := (terminal16_head_bounds X 9 hXState).1
    simpa only [hXWord,List.cons_append,List.headD_cons] using hh
  omega

theorem phase4_terminal_ten_ten_thirteen_small_impossible
    (A R : List Nat) (q : Nat) (hQ : q=9 ∨ q=10)
    (hState : Terminal16State A 10)
    (hMap : AlignedPaddedState A (10::10::13::q::(R++[10])) 0 1 1 9 4 1)
    (hExact : paddedScan (aligned A 0 1) 1 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=10::10::13::q::(R++[10])) :
    False := by
  obtain ⟨C,hWord,hCState,hCMap,hCExact⟩ :=
    phase4_terminal_ten_double_ten_complete_cut A (13::q::(R++[10]))
      (by simp) hState hMap hExact
  exact phase4_terminal_three_thirteen_small_impossible C (R++[10]) q
    hQ (by simp) hCState hCMap

theorem phase4_excess_four_ten_ten_thirteen_small_impossible
    (A R : List Nat) (q : Nat) (hQ : q=9 ∨ q=10)
    (hState : Terminal16State (14::A) 4)
    (hMap : AlignedPaddedState A (10::10::13::q::(R++[10])) 1 1 1 9 4 0)
    (hImageZero : exitCarry (aligned A 1 1).reverse 1=0)
    (hExact : paddedScan (aligned A 1 1) 0 1 9 4=10::10::13::q::(R++[10])) :
    False := by
  have hCases := phase4_excess_four_double_ten_complete_cut A
    (13::q::(R++[10])) (by simp) hState hMap hImageZero hExact
  rcases hCases with ⟨C,hWord,hCState,hCMap,hCImage,hCExact⟩ |
      ⟨C,hWord,hCState,hCMap,hCExact⟩
  · exact phase4_terminal_three_thirteen_small_impossible C (R++[10]) q
      hQ (by simp) hCState hCMap
  · obtain ⟨c,T,s,k,hCWord,hc,hs,hk,hCell,hTail⟩ :=
      aligned_padded_normal_step C (q::(R++[10])) 0 1 1 9 4 0 4
        hCMap (by simp) (by decide) (by decide)
    have hLower : 8≤c+1 := by
      have hh := (terminal16_head_bounds C 8 hCState).1
      simpa only [hCWord,List.cons_append,List.headD_cons] using hh
    omega

#print axioms phase4_terminal_three_thirteen_small_impossible
#print axioms phase4_terminal_ten_ten_thirteen_small_impossible
#print axioms phase4_excess_four_ten_ten_thirteen_small_impossible
end B581PhaseFourDoubleTenThirteenSmallExclusion
end UniformCapLeftTailDynamics
