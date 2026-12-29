import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Exact inverse endpoints and the terminal-state filter for the SAME actual Q9.
The complete accepted predecessor parent is retained first.
Every prefix uses the actual take/drop split, including the full-length border.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseNineElevenSameWordPredecessor
open CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseNineElevenCarryAnnotatedPredecessor

abbrev PhaseNineElevenCarryAnnotatedPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseNineElevenPredecessorPrefix Q B n ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) ∧
    n≤(Q 9).length ∧ n≤(Q 11).length ∧
    Q 9=(Q 9).take n++(Q 9).drop n ∧
    N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1=
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).take n++
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop n ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      (Q 11).take n++((Q 11).drop n++[10]) ∧
    bounded ((Q 9).take n++((Q 9).drop n++[16,16])) ∧
    Terminal16State ((Q 9).take n++((Q 9).drop n++[16,16])) 8 ∧
    exitCarry ((Q 9).drop n++[16,16]).reverse 1=
      exitCarry ((Q 9).drop n).reverse 1 ∧
    ((Q 9).take n,exitCarry ((Q 9).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop n).reverse 1)∈
      invWithPorts ((Q 11).take n) [] 1 1 6 ∧
    terminal16ExactPrefixPossible ((Q 9).take n) 8
      (exitCarry ((Q 9).drop n).reverse 1)=true

theorem phase9_phase11_carry_annotated_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseNineElevenPredecessorPrefix Q B n) :
    PhaseNineElevenCarryAnnotatedPrefix Q B n := by
  have hData := hParent
  rcases hData with
    ⟨hEarlier,hQ8,hQ9,hPrefix8,hRow10,hForward,hReverse,hMap8,hMap10,
      hTerminal,hWhole,hLength9,hLength10,hLength11,hTakeLength,hOldMember,hOldKeep⟩
  have hImage : bounded (Q 10) := hEarlier.1.2.1
  have hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hImage
  have hTakeBound : ((Q 9).take n).length=Nat.min n (Q 9).length :=
    List.length_take
  have hSize : n≤(Q 9).length := by
    calc
      n = ((Q 9).take n).length := hTakeLength.symm
      _ ≤ (Q 9).length := List.length_take_le' n (Q 9)
  have hSize11 : n≤(Q 11).length := by
    rw [hLength11]
    exact hSize
  have hTargetLength : ((Q 11).take n).length=n :=
    List.length_take_of_le hSize11
  have hCut10 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      (Q 11).take n++((Q 11).drop n++[10]) := by
    rw [hMap10,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, Q 9=[]++T :=
    ⟨Q 9,by simp only [List.nil_append]⟩
  have hAnnotated0 := full_padded_prefix_mem_with_ports
    (Q 9) [] ((Q 11).take n) ((Q 11).drop n++[10])
    1 1 1 1 6 4 hQ9 hG (by decide) (by decide) (by decide)
    hReverse (by simpa only [hTargetLength] using hSize) hSeed hCut10
  have hAnnotated :
      ((Q 9).take n,exitCarry ((Q 9).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop n).reverse 1)∈
        invWithPorts ((Q 11).take n) [] 1 1 6 := by
    simpa only [hTargetLength] using hAnnotated0.2.2
  have hPadBound : bounded (Q 9++[16,16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ9 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 9).take n++((Q 9).drop n++[16,16])=Q 9++[16,16] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBoundCut : bounded ((Q 9).take n++((Q 9).drop n++[16,16])) := by
    simpa only [hJoin] using hPadBound
  have hStateCut : Terminal16State
      ((Q 9).take n++((Q 9).drop n++[16,16])) 8 := by
    simpa only [hJoin] using hTerminal
  have hCarry :
      exitCarry ((Q 9).drop n++[16,16]).reverse 1=
        exitCarry ((Q 9).drop n).reverse 1 :=
    terminal_sixteen_sixteen_reverse_one ((Q 9).drop n)
  have hKeep : terminal16ExactPrefixPossible ((Q 9).take n) 8
      (exitCarry ((Q 9).drop n).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 9).take n) ((Q 9).drop n++[16,16]) 8
      (exitCarry ((Q 9).drop n).reverse 1)
      hBoundCut hStateCut hCarry.symm
  exact ⟨hParent,hG,hSize,hSize11,(List.take_append_drop n (Q 9)).symm,
    (List.take_append_drop n
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1)).symm,
    hCut10,hBoundCut,hStateCut,hCarry,hAnnotated,hKeep⟩

theorem returning_phase9_phase13_carry_annotated_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseNineElevenCarryAnnotatedPrefix Q B n := by
  have hParent := returning_phase9_phase13_predecessor_prefix Q h B n hTrace hn
  exact phase9_phase11_carry_annotated_prefix Q B n hParent

#print axioms UniformCapLeftTailDynamics.PhaseNineElevenCarryAnnotatedPredecessor.phase9_phase11_carry_annotated_prefix
#print axioms UniformCapLeftTailDynamics.PhaseNineElevenCarryAnnotatedPredecessor.returning_phase9_phase13_carry_annotated_prefix
end PhaseNineElevenCarryAnnotatedPredecessor
end UniformCapLeftTailDynamics
