import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveFourteenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Exact inverse endpoints and the terminal-state filter for the SAME actual Q13.
The complete accepted predecessor parent, including both original source-head
seeds, is retained first. Its n+1 indexing is unchanged.
The terminal suffix [4,10] sends reverse inlet1 to the source reverse inlet0.
The source and aligned-image annotations both use inlet0, including the empty drop.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwelveFourteenSameWordPredecessor
open CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenFifteenCarryAnnotatedPredecessor

theorem terminal_four_ten_reverse_one (W : List Nat) :
    exitCarry (W++[4,10]).reverse 1=exitCarry W.reverse 0 := by
  calc
    exitCarry (W++[4,10]).reverse 1=
        exitCarry W.reverse (exitCarry ([4,10] : List Nat).reverse 1) := by
      rw [List.reverse_append,N152CarrySeparation.NeutralRunInverse.exit_append]
    _=exitCarry W.reverse 0 := rfl

abbrev PhaseThirteenFifteenCarryAnnotatedPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseTwelveFourteenPredecessorPrefix Q B n ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) ∧
    n+1≤(Q 13).length ∧ n≤B.length ∧
    Q 13=(Q 13).take (n+1)++(Q 13).drop (n+1) ∧
    N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0=
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).take (n+1)++
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop (n+1) ∧
    (11::B).take (n+1)=11::B.take n ∧
    (11::B).drop (n+1)=B.drop n ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).reverse 0) 8=
      (11::B)++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).reverse 0) 8=
      (11::B).take (n+1)++((11::B).drop (n+1)++[16]) ∧
    bounded ((Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])) ∧
    Terminal16State ((Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])) 2 ∧
    exitCarry ((Q 13).drop (n+1)++[4,10]).reverse 1=
      exitCarry ((Q 13).drop (n+1)).reverse 0 ∧
    ((Q 13).take (n+1),exitCarry ((Q 13).drop (n+1)).reverse 0,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop (n+1)).reverse 0)∈
      invWithPorts (11::B.take n) [] 0 0 7 ∧
    terminal16ExactPrefixPossible ((Q 13).take (n+1)) 2
      (exitCarry ((Q 13).drop (n+1)).reverse 0)=true

theorem phase13_phase15_carry_annotated_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseTwelveFourteenPredecessorPrefix Q B n) :
    PhaseThirteenFifteenCarryAnnotatedPrefix Q B n := by
  have hData := hParent
  rcases hData with ⟨hState,hTakeLength,hOldMember,hOldKeep⟩
  have hStateData := hState
  rcases hStateData with
    ⟨_,_,hQ13,hImage,hRow14,_,hReverse,_,hTerminal,_,hMap14,_,_,_,_,hLengthB⟩
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) := by
    simpa only [hRow14] using hImage
  have hTakeBound :
      ((Q 13).take (n+1)).length=Nat.min (n+1) (Q 13).length :=
    List.length_take
  have hSize13 : n+1≤(Q 13).length := by
    calc
      n+1 = ((Q 13).take (n+1)).length := hTakeLength.symm
      _ ≤ (Q 13).length := List.length_take_le' (n+1) (Q 13)
  have hSizeB : n≤B.length := by
    have hAdd : n+1≤B.length+1 := by
      rw [hLengthB]
      exact hSize13
    exact Nat.le_of_add_le_add_right hAdd
  have hSizeTarget : n+1≤(11::B).length := by
    rw [List.length_cons]
    exact Nat.add_le_add_right hSizeB 1
  have hTargetLength : ((11::B).take (n+1)).length=n+1 :=
    List.length_take_of_le hSizeTarget
  have hTargetTake : (11::B).take (n+1)=11::B.take n := rfl
  have hTargetDrop : (11::B).drop (n+1)=B.drop n := rfl
  have hPhase14 : phase14Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0)=
      (11::B)++[16] := by
    simpa only [hRow14] using hMap14
  have hScan14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).reverse 0) 8=
      (11::B)++[16] := by
    simpa only [PhaseFourteenPrefix.phase14Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hPhase14
  have hCut14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).reverse 0) 8=
      (11::B).take (n+1)++((11::B).drop (n+1)++[16]) := by
    rw [hScan14,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, Q 13=[]++T :=
    ⟨Q 13,by simp only [List.nil_append]⟩
  have hAnnotated0 := full_padded_prefix_mem_with_ports
    (Q 13) [] ((11::B).take (n+1)) ((11::B).drop (n+1)++[16])
    0 0 0 0 7 8 hQ13 hG (by decide) (by decide) (by decide)
    hReverse (by simpa only [hTargetLength] using hSize13) hSeed hCut14
  have hAnnotated :
      ((Q 13).take (n+1),exitCarry ((Q 13).drop (n+1)).reverse 0,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop (n+1)).reverse 0)∈
        invWithPorts (11::B.take n) [] 0 0 7 := by
    have hActual := hAnnotated0.2.2
    simp only [hTargetLength] at hActual
    simpa only [hTargetTake] using hActual
  have hPadBound : bounded (Q 13++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ13 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])=Q 13++[4,10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBoundCut :
      bounded ((Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])) := by
    simpa only [hJoin] using hPadBound
  have hStateCut : Terminal16State
      ((Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])) 2 := by
    simpa only [hJoin] using hTerminal
  have hCarry :
      exitCarry ((Q 13).drop (n+1)++[4,10]).reverse 1=
        exitCarry ((Q 13).drop (n+1)).reverse 0 :=
    terminal_four_ten_reverse_one ((Q 13).drop (n+1))
  have hKeep : terminal16ExactPrefixPossible ((Q 13).take (n+1)) 2
      (exitCarry ((Q 13).drop (n+1)).reverse 0)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 13).take (n+1)) ((Q 13).drop (n+1)++[4,10]) 2
      (exitCarry ((Q 13).drop (n+1)).reverse 0)
      hBoundCut hStateCut hCarry.symm
  exact ⟨hParent,hG,hSize13,hSizeB,
    (List.take_append_drop (n+1) (Q 13)).symm,
    (List.take_append_drop (n+1)
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0)).symm,
    hTargetTake,hTargetDrop,hScan14,hCut14,hBoundCut,hStateCut,hCarry,hAnnotated,hKeep⟩

theorem returning_phase13_phase15_carry_annotated_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤B.length) :
    PhaseThirteenFifteenCarryAnnotatedPrefix Q B n := by
  have hParent := returning_phase12_phase14_predecessor_prefix Q h B n hTrace hn
  exact phase13_phase15_carry_annotated_prefix Q B n hParent

#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenCarryAnnotatedPredecessor.terminal_four_ten_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenCarryAnnotatedPredecessor.phase13_phase15_carry_annotated_prefix
#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenCarryAnnotatedPredecessor.returning_phase13_phase15_carry_annotated_prefix
end PhaseThirteenFifteenCarryAnnotatedPredecessor
end UniformCapLeftTailDynamics
