import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan

/-! Complete residual obstruction for the B581 Q9 six/eleven tail.
Source and image reverse carries remain distinct. The original terminal
suffixes and complete padded map are retained, including empty-tail guards.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9SixElevenTailExclusion

private theorem first_three_scalar_impossible
    (x s k : Nat) (hx : 5<=x) (hs : s<=1) (hk : k<=1)
    (hCell : 2*x+1+s=1+9*k) : False := by
  omega

private theorem first_seven_scalar_values
    (x s k : Nat) (hx : 5<=x) (hs : s<=1) (hk : k<=1)
    (hCell : 2*x+1+s=5+9*k) :
    x=6 ∧ s=1 ∧ k=1 := by
  omega

theorem b581_q9_six_eleven_tail_impossible
    (X Y : List Nat)
    (hX : bounded X) (hY : bounded Y)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hTerminal : Terminal16State (X++[16,16]) 6)
    (hReverse : exitCarry X.reverse 1=0)
    (hMap :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
        Y++[10])
    (hAlternatives :
      (∃ R, Y=3::R) ∨
        (∃ R, Y=7::R ∧ exitCarry R.reverse 1=1)) : False := by
  have hInitial : AlignedPaddedState X (Y++[10]) 1 1 1 2 4 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,
        2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  have hPaddedNonempty (R : List Nat) : R++[10]≠[] := by
    intro hNil
    have hLength := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  rcases hAlternatives with ⟨R,hYform⟩ | ⟨R,hYform,hRreverse⟩
  · have hInitialThree :
        AlignedPaddedState X (3::(R++[10])) 1 1 1 2 4 0 := by
      simpa only [hYform,List.cons_append] using hInitial
    obtain ⟨x,T,s,k,hXform,hxBound,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step X (R++[10]) 1 1 1 2 4 0 1
        hInitialThree (hPaddedNonempty R) (by decide) (by decide)
    have hHead := (terminal16_head_bounds (X++[16,16]) 6 hTerminal).1
    have hLowerHead : 6<=x+1 := by
      simpa only [hXform,List.cons_append,List.headD_cons] using hHead
    have hLower : 5<=x := by omega
    have hEquation : 2*x+1+s=1+9*k := by
      simpa only [Nat.reduceMul,Nat.add_zero] using hCell
    exact first_three_scalar_impossible x s k hLower hs hk hEquation
  · have hInitialSeven :
        AlignedPaddedState X (7::(R++[10])) 1 1 1 2 4 0 := by
      simpa only [hYform,List.cons_append] using hInitial
    obtain ⟨x,T,s,k,hXform,hxBound,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step X (R++[10]) 1 1 1 2 4 0 5
        hInitialSeven (hPaddedNonempty R) (by decide) (by decide)
    have hHead := (terminal16_head_bounds (X++[16,16]) 6 hTerminal).1
    have hLowerHead : 6<=x+1 := by
      simpa only [hXform,List.cons_append,List.headD_cons] using hHead
    have hLower : 5<=x := by omega
    have hEquation : 2*x+1+s=5+9*k := by
      simpa only [Nat.reduceMul,Nat.add_zero] using hCell
    obtain ⟨hxSix,hsOne,hkOne⟩ :=
      first_seven_scalar_values x s k hLower hs hk hEquation
    have hXsix : X=6::T := by
      simpa only [hxSix] using hXform
    have hT : bounded T := hNext.source_bounded
    have hTreverse : exitCarry T.reverse 1=1 :=
      hNext.source_reverse.trans hsOne
    let H := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
    have hH : bounded H := hNext.image_bounded
    have hU : exitCarry H.reverse 1<=1 :=
      exit_bound H.reverse 1 (by decide)
        (fun a ha => hH a (List.mem_reverse.mp ha))
    have hImageForm :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=14::H := by
      simp only [hXsix,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hTreverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,H]
    have hOriginalCons :
        ((14+0)%10+(2+exitCarry (14::H).reverse 1))::
          paddedScan H ((14+0)/10) 1
            ((14+exitCarry H.reverse 1)%10) 4=
          7::(R++[10]) := by
      simpa only [hImageForm,padded_scan_cons,hYform,List.cons_append] using hMap
    have hPad : (14+exitCarry H.reverse 1)%10=
        4+exitCarry H.reverse 1 := by omega
    have hTailMap :
        paddedScan H 1 1 (4+exitCarry H.reverse 1) 4=R++[10] := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hPad] using
        (List.cons.inj hOriginalCons).2
    have hTerminalSix :
        Terminal16State (6::(T++[16,16])) 6 := by
      simpa only [hXsix,List.cons_append] using hTerminal
    have hTailTerminal : Terminal16State (T++[16,16]) 0 :=
      terminal16_normal_step (T++[16,16]) 6 6 hTerminalSix
        (by decide) (by decide)
    have hTnonempty : T≠[] := by
      intro hTnil
      have hUpper := (terminal16_head_bounds (T++[16,16]) 0 hTailTerminal).2
      have hImpossible : 16<=10 := by
        simpa only [hTnil,List.nil_append,List.cons_append,
          List.headD_cons,Nat.reduceAdd] using hUpper
      omega
    have hR : bounded R := by
      intro a ha
      apply hY a
      rw [hYform]
      exact List.mem_cons.mpr (Or.inr ha)
    have hRnonempty : R≠[] := by
      intro hRnil
      have hLength := congrArg List.length hTailMap
      simp only [padded_scan_length,H,
        PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
        hRnil,List.nil_append,List.length_cons,List.length_nil] at hLength
      cases T with
      | nil => exact hTnonempty rfl
      | cons a A =>
        simp only [List.length_cons] at hLength
        omega
    exact ZeroStatePositiveReverseScan.terminal_zero_positive_reverse_padded_impossible
      T R [16,16] [10] 1 1 4 4
      hT hR hH hTnonempty hRnonempty
      (by decide) (by decide) (by decide)
      hTailTerminal hTreverse hRreverse hTailMap

#print axioms first_three_scalar_impossible
#print axioms first_seven_scalar_values
#print axioms b581_q9_six_eleven_tail_impossible
end B581Q9SixElevenTailExclusion
end UniformCapLeftTailDynamics
