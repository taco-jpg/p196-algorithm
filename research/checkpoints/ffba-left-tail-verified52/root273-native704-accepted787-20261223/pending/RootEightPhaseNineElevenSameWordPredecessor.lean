import P196.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Necessary predecessors of the SAME actual Q11 prefix.
The accepted complete phase8/9 endpoint supplies Q10=aligned Q9 1 1
and both Q9 inlet1 exits. The complete phase10 map uses reflected
inlet1, base6, terminal4, and the actual variable image reverse carry.
The phase8 embedding gives exactly Q9++[16,16] at terminal state8.
The whole Q11/Q13 predecessor parent is returned first.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyNinePrefixFilters PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwelveFourteenSameWordTerminalState
open PhaseTenTwelveSameWordTerminalState
open PhaseElevenThirteenSameWordPredecessor
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseNineElevenSameWordPredecessor

theorem phase8_full_prefix_terminal16 (X Y : List Nat)
    (hX : bounded X)
    (hMap : paddedScan X 1 0 (7+exitCarry X.reverse 0) 8=Y++[16]) :
    Terminal16State (Y++[16,16]) 8 ∧
      Y++[16,16,16]=phase38Scan (X++[8,8]) 1
        (7+exitCarry X.reverse 0) ∧
      Y.length=X.length := by
  have hScan : Y++[16]=paddedScan X 1 0 (7+exitCarry X.reverse 0) 8 :=
    hMap.symm
  have hBalance : (7+exitCarry X.reverse 0)+1=8+exitCarry X.reverse 0 := by
    omega
  have hState := padded_terminal16_state X (Y++[16]) 1 0
    (7+exitCarry X.reverse 0) 8 8 hX (by decide) (by decide)
    (by decide) hBalance hScan
  have hEmbed := phase38_padded_two_tail_embedding X 1 0
    (7+exitCarry X.reverse 0) 8 hX (by decide) (by decide) (by decide)
  have hWhole : Y++[16,16,16]=phase38Scan (X++[8,8]) 1
      (7+exitCarry X.reverse 0) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,←hScan,
      List.append_assoc,List.cons_append,List.nil_append] using hEmbed.symm
  have hLength := congrArg List.length hScan
  rw [padded_scan_length] at hLength
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hLength
  refine ⟨?_,hWhole,Nat.add_right_cancel hLength⟩
  simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
    List.nil_append] using hState

abbrev PhaseNineElevenPredecessorPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseElevenThirteenPredecessorPrefix Q B n ∧
    bounded (Q 8) ∧ bounded (Q 9) ∧
    phase8Prefix (Q 8) 8=Q 9++[16] ∧
    Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
    exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
    paddedScan (Q 8) 1 0 (7+exitCarry (Q 8).reverse 0) 8=Q 9++[16] ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      Q 11++[10] ∧
    Terminal16State (Q 9++[16,16]) 8 ∧
    Q 9++[16,16,16]=phase38Scan (Q 8++[8,8]) 1
      (7+exitCarry (Q 8).reverse 0) ∧
    (Q 9).length=(Q 8).length ∧
    (Q 10).length=(Q 9).length ∧
    (Q 11).length=(Q 9).length ∧
    ((Q 9).take n).length=n ∧
    (Q 9).take n∈inv ((Q 11).take n) [] 1 1 6 ∧
    terminal16StrongPrefixPossible ((Q 9).take n) 8=true

theorem phase9_phase11_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseElevenThirteenPredecessorPrefix Q B n)
    (hn : n≤(Q 11).length) :
    PhaseNineElevenPredecessorPrefix Q B n := by
  have hData := hParent.1
  rcases hData with
    ⟨_,hImage,_,hMap10,_,_,_,_,_,hLength11,_⟩
  obtain ⟨hQ8,hQ9,hPrefix8,hRow10,hForward,hReverse⟩ :=
    returning_phase8_nine_complete_prefix Q h
  have hMap8 : paddedScan (Q 8) 1 0
      (7+exitCarry (Q 8).reverse 0) 8=Q 9++[16] := by
    simpa only [PhaseEightSixteenPrefix.phase8Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hPrefix8
  obtain ⟨hTerminal,hWhole,hLength9⟩ :=
    phase8_full_prefix_terminal16 (Q 8) (Q 9) hQ8 hMap8
  have hLength10 : (Q 10).length=(Q 9).length := by
    rw [hRow10,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  have hLength : (Q 11).length=(Q 9).length :=
    hLength11.trans hLength10
  have hSize : n≤(Q 9).length := by
    rw [←hLength]
    exact hn
  have hDLength : ((Q 11).take n).length=n :=
    List.length_take_of_le hn
  have hLLength : ((Q 9).take n).length=n :=
    List.length_take_of_le hSize
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hImage
  have hScan10 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      Q 11++[10] := by
    simpa only [hRow10] using hMap10
  have hCut10 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      (Q 11).take n++((Q 11).drop n++[10]) := by
    rw [hScan10,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, Q 9=[]++T :=
    ⟨Q 9,by simp only [List.nil_append]⟩
  have hMember0 := full_padded_prefix_mem
    (Q 9) [] ((Q 11).take n) ((Q 11).drop n++[10])
    1 1 1 1 6 4 hQ9 hG (by decide) (by decide) (by decide)
    hReverse (by rw [hDLength]; exact hSize) hSeed hCut10
  have hMember : (Q 9).take n∈inv ((Q 11).take n) [] 1 1 6 := by
    simpa only [hDLength] using hMember0
  have hPadBound : bounded (Q 9++[16,16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ9 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 9).take n++((Q 9).drop n++[16,16])=Q 9++[16,16] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeep : terminal16StrongPrefixPossible ((Q 9).take n) 8=true :=
    terminal16_strong_prefix_possible_of_state
      ((Q 9).take n) ((Q 9).drop n++[16,16]) 8
      (by simpa only [hJoin] using hPadBound)
      (by simpa only [hJoin] using hTerminal)
  exact ⟨hParent,hQ8,hQ9,hPrefix8,hRow10,hForward,hReverse,hMap8,hScan10,
    hTerminal,hWhole,hLength9,hLength10,hLength,hLLength,hMember,hKeep⟩

theorem returning_phase9_phase13_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseNineElevenPredecessorPrefix Q B n := by
  have hParent := returning_phase11_phase13_predecessor_prefix Q h B n hTrace hn
  have hData := hParent.1
  rcases hData with
    ⟨hEarlier,_,_,_,_,_,_,_,_,_,hLength12⟩
  have hEarlierData := hEarlier
  rcases hEarlierData with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hLength13,_,_⟩
  have hLength : (Q 13).length=(Q 11).length :=
    hLength13.trans hLength12
  have hSize : n≤(Q 11).length := by
    rw [←hLength]
    exact hn
  exact phase9_phase11_predecessor_prefix Q h B n hParent hSize

#print axioms UniformCapLeftTailDynamics.PhaseNineElevenSameWordPredecessor.phase8_full_prefix_terminal16
#print axioms UniformCapLeftTailDynamics.PhaseNineElevenSameWordPredecessor.phase9_phase11_predecessor_prefix
#print axioms UniformCapLeftTailDynamics.PhaseNineElevenSameWordPredecessor.returning_phase9_phase13_predecessor_prefix
end PhaseNineElevenSameWordPredecessor
end UniformCapLeftTailDynamics
