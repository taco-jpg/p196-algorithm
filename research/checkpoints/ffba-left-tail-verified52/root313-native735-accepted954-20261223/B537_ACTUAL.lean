import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourTwentyEightHighThreePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenFifteenSameTailTerminalState

/-! Attach the new B537 forward argument to the original phase24 caller.
The original ReturningLeftCap and high-three Q29 entrance are explicit.
The complete phase24 parent and SAME phase15 B trace remain first.
The closing wrapper retains its entire original Q/B/n parent; n is not
identified with either of the new nine-cell cuts. The phase24 supplier
is an explicit pending dependency, not an accepted or empirical premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenFifteenSameTailTerminalState
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB537OriginalHighThreeEntrance

theorem original_phase24_pair_prefix_cover
    (T X : List Nat)
    (hPairs :
      (T.take 8,X.take 8)∈highThreePhase24LowPairs ∨
      (T.take 8,X.take 8)∈highThreePhase24HighPairs) :
    B537OriginalPhase25PrefixCover X := by
  have cut (k : Nat) (ys : List Nat) (hEq : X.take 8=ys)
      (hMin : min k 8=k) : X.take k=ys.take k := by
    have hCut := congrArg (fun L : List Nat => L.take k) hEq
    simpa only [List.take_take,hMin] using hCut
  rcases hPairs with hLow | hHigh
  · simp only [highThreePhase24LowPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hLow
    rcases hLow with ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩
    all_goals
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 1 _ hX (by decide))
  · simp only [highThreePhase24HighPairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hHigh
    rcases hHigh with
      ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ |
      ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩ | ⟨_,hX⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hX))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX))))
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 7 _ hX (by decide))
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 6 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))
    · apply Or.inr
      apply Or.inl
      simpa only [List.take_succ_cons,List.take_zero] using
        (cut 5 _ hX (by decide))

abbrev B537OriginalPhase24Result
    (Q : Nat → List Nat) (B R : List Nat) : Prop :=
  Phase29HighThreePhase24Rows Q R ∧
    PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
    exitCarry (B.drop 9).reverse 1=0 ∧
    (Q 17).take 9=b537EPrefix ∧
    exitCarry ((Q 17).drop 9).reverse 1=0 ∧
    (Q 19).take 9=b537SPrefix 0

theorem returning_b537_original_phase24_entrance
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B R : List Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (h29 : Q 29=highThreeTargetPrefix++R)
    (hB9 : B.take 9=b537Prefix) :
    B537OriginalPhase24Result Q B R := by
  have hLate : Phase29HighThreePhase24Rows Q R :=
    returning_phase29_high_three_phase24_rows Q h R h29
  have hPairs :
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24LowPairs ∨
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24HighPairs := by
    rcases hLate.2 with ⟨_,hRows⟩ | ⟨_,hRows⟩
    · exact Or.inl hRows
    · exact Or.inr hRows
  have hCover := original_phase24_pair_prefix_cover (Q 27) (Q 25) hPairs
  have h16Trace : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  have h19Trace : PhaseNineteenHeadTrace Q
      (N152CarrySeparation.NeutralRunInverse.aligned
        (phase16Prefix (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) :=
    hTrace.2.2.1
  have h18Trace := h19Trace.1
  have h20Trace := h19Trace.2.1
  rcases h16Trace with ⟨hB,_,_,_,_,hD,_,h17,hE,_,_,_,_,_,_⟩
  rcases h18Trace with ⟨hGE,_,hS,_,h18,_,_,_,_⟩
  rcases h20Trace with ⟨hGS,_,hA,h20,h22Word,_,_,hGA,h22,_,_⟩
  have hEactual : bounded (Q 17) := by
    simpa only [h17] using hE
  have hGEactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [←h17] using hGE
  have hGAactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22Word] using hGA
  have h24Trace := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  rcases h24Trace with ⟨hP,_,_,_,_,h24Word,hGP,h24,_⟩
  have hGPactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24Word] using hGP
  have h16raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have h18raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0) 2=
      Q 19++[4] := by
    simpa only [phase18Prefix,paddedScan,←h17] using h18
  have h20raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
      Q 21++[16] := by
    simpa only [phase20Prefix,paddedScan,Nat.zero_add] using h20
  have h22raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
      10::Q 23 := by
    simpa only [phase22Prefix,paddedScan,h22Word] using h22
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [phase24Prefix,paddedScan,h24Word] using h24
  have hBState := (phase15_trace_same_tail_terminal16 Q h B hTrace).2
  have hResult := b537_full_forward_separation
    B (Q 17) (Q 19) (Q 21) (Q 23) (Q 25)
    hB hEactual hS hA hP hD hGEactual hGS hGAactual hGPactual hBState hB9
    h16raw h18raw h20raw h22raw h24raw hCover
  exact ⟨hLate,hTrace,hResult⟩

theorem closing_b537_original_phase24_entrance
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧ B537OriginalPhase24Result Q B R := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  exact ⟨hWhole,returning_b537_original_phase24_entrance Q h B R hState.1 h29 hB9⟩

#print axioms original_phase24_pair_prefix_cover
#print axioms returning_b537_original_phase24_entrance
#print axioms closing_b537_original_phase24_entrance
end PhaseFifteenB537OriginalHighThreeEntrance
end UniformCapLeftTailDynamics
