import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Exact inverse endpoints and the terminal-state filter for the SAME actual Q11.
The complete accepted predecessor parent is retained first.
The source residual uses inlet1; the aligned-image residual uses inlet0.
Every prefix uses the actual take/drop split, including the full-length border.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwelvePrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenCarryAnnotatedPredecessor

abbrev PhaseElevenThirteenCarryAnnotatedPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseElevenThirteenPredecessorPrefix Q B n ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) ∧
    n≤(Q 11).length ∧ n≤(Q 13).length ∧
    Q 11=(Q 11).take n++(Q 11).drop n ∧
    N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1=
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).take n++
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop n ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
      Q 13++[4] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
      (Q 13).take n++((Q 13).drop n++[4]) ∧
    bounded ((Q 11).take n++((Q 11).drop n++[10,13])) ∧
    Terminal16State ((Q 11).take n++((Q 11).drop n++[10,13])) 6 ∧
    exitCarry ((Q 11).drop n++[10,13]).reverse 1=
      exitCarry ((Q 11).drop n).reverse 1 ∧
    ((Q 11).take n,exitCarry ((Q 11).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop n).reverse 0)∈
      invWithPorts ((Q 13).take n) [] 1 1 2 ∧
    terminal16ExactPrefixPossible ((Q 11).take n) 6
      (exitCarry ((Q 11).drop n).reverse 1)=true

theorem phase11_phase13_carry_annotated_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseElevenThirteenPredecessorPrefix Q B n) :
    PhaseElevenThirteenCarryAnnotatedPrefix Q B n := by
  have hData := hParent
  rcases hData with ⟨hState,hTake13,hTake11,hOldMember,hOldKeep⟩
  have hStateData := hState
  rcases hStateData with
    ⟨hEarlier,_,hQ11,_,_,hReverse,hRow12,hTerminal,_,_,_⟩
  have hEarlierData := hEarlier
  rcases hEarlierData with
    ⟨_,hImage,_,_,_,_,_,hMap12,_,_,_,_,_,_,_,_⟩
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) := by
    simpa only [hRow12] using hImage
  have hTakeBound11 : ((Q 11).take n).length=Nat.min n (Q 11).length :=
    List.length_take
  have hTakeBound13 : ((Q 13).take n).length=Nat.min n (Q 13).length :=
    List.length_take
  have hSize11 : n≤(Q 11).length := by
    calc
      n = ((Q 11).take n).length := hTake11.symm
      _ ≤ (Q 11).length := List.length_take_le' n (Q 11)
  have hSize13 : n≤(Q 13).length := by
    calc
      n = ((Q 13).take n).length := hTake13.symm
      _ ≤ (Q 13).length := List.length_take_le' n (Q 13)
  have hPhase12 : phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1)=
      Q 13++[4] := by
    simpa only [hRow12] using hMap12
  have hScan12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
      Q 13++[4] := by
    simpa only [PhaseTwelvePrefix.phase12Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hPhase12
  have hCut12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
      (Q 13).take n++((Q 13).drop n++[4]) := by
    rw [hScan12,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, Q 11=[]++T :=
    ⟨Q 11,by simp only [List.nil_append]⟩
  have hAnnotated0 := full_padded_prefix_mem_with_ports
    (Q 11) [] ((Q 13).take n) ((Q 13).drop n++[4])
    1 1 0 1 2 2 hQ11 hG (by decide) (by decide) (by decide)
    hReverse (by simpa only [hTake13] using hSize11) hSeed hCut12
  have hAnnotated :
      ((Q 11).take n,exitCarry ((Q 11).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop n).reverse 0)∈
        invWithPorts ((Q 13).take n) [] 1 1 2 := by
    simpa only [hTake13] using hAnnotated0.2.2
  have hPadBound : bounded (Q 11++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ11 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 11).take n++((Q 11).drop n++[10,13])=Q 11++[10,13] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBoundCut : bounded ((Q 11).take n++((Q 11).drop n++[10,13])) := by
    simpa only [hJoin] using hPadBound
  have hStateCut : Terminal16State
      ((Q 11).take n++((Q 11).drop n++[10,13])) 6 := by
    simpa only [hJoin] using hTerminal
  have hCarry :
      exitCarry ((Q 11).drop n++[10,13]).reverse 1=
        exitCarry ((Q 11).drop n).reverse 1 :=
    terminal_ten_thirteen_reverse_one ((Q 11).drop n)
  have hKeep : terminal16ExactPrefixPossible ((Q 11).take n) 6
      (exitCarry ((Q 11).drop n).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 11).take n) ((Q 11).drop n++[10,13]) 6
      (exitCarry ((Q 11).drop n).reverse 1)
      hBoundCut hStateCut hCarry.symm
  exact ⟨hParent,hG,hSize11,hSize13,(List.take_append_drop n (Q 11)).symm,
    (List.take_append_drop n
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1)).symm,
    hScan12,hCut12,hBoundCut,hStateCut,hCarry,hAnnotated,hKeep⟩

theorem returning_phase11_phase13_carry_annotated_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseElevenThirteenCarryAnnotatedPrefix Q B n := by
  have hParent := returning_phase11_phase13_predecessor_prefix Q h B n hTrace hn
  exact phase11_phase13_carry_annotated_prefix Q B n hParent

#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenCarryAnnotatedPredecessor.phase11_phase13_carry_annotated_prefix
#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenCarryAnnotatedPredecessor.returning_phase11_phase13_carry_annotated_prefix
end PhaseElevenThirteenCarryAnnotatedPredecessor
end UniformCapLeftTailDynamics
