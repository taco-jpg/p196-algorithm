import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveSameWordTerminalState
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! Necessary finite predecessors of the SAME actual Q13 prefix.
The source is the complete Q11 word, with actual source ports1/1.
The phase12 scan uses reflected inlet0, base2, terminal2, and its
computed image reverse carry remains variable in the existing inverse.
The empty seed imposes no additional source-head restriction.
The whole Q10--Q14 parent is returned first, with the exact Q11
terminal-state suffix [10,13]. No finite enumeration is performed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwelvePrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwelveFourteenSameWordTerminalState
open PhaseTenTwelveSameWordTerminalState
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenSameWordPredecessor

abbrev PhaseElevenThirteenPredecessorPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseTenTwelveSameWordState Q B ∧
    ((Q 13).take n).length=n ∧
    ((Q 11).take n).length=n ∧
    (Q 11).take n∈inv ((Q 13).take n) [] 1 1 2 ∧
    terminal16StrongPrefixPossible ((Q 11).take n) 6=true

theorem phase11_phase13_predecessor_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hState : PhaseTenTwelveSameWordState Q B)
    (hn : n≤(Q 13).length) :
    PhaseElevenThirteenPredecessorPrefix Q B n := by
  have hData := hState
  rcases hData with
    ⟨hParent,_,hD,_,_,hReverse,hRow12,hDstate,_,_,hLength12⟩
  have hParentData := hParent
  rcases hParentData with
    ⟨_,hImage,_,_,_,_,_,hMap12,_,_,_,_,_,hLength13,_,_⟩
  have hLength : (Q 13).length=(Q 11).length :=
    hLength13.trans hLength12
  have hSize : n≤(Q 11).length := by
    rw [←hLength]
    exact hn
  have hCLength : ((Q 13).take n).length=n :=
    List.length_take_of_le hn
  have hDLength : ((Q 11).take n).length=n :=
    List.length_take_of_le hSize
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) := by
    simpa only [hRow12] using hImage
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
  have hMember0 := full_padded_prefix_mem
    (Q 11) [] ((Q 13).take n) ((Q 13).drop n++[4])
    1 1 0 1 2 2 hD hG (by decide) (by decide) (by decide)
    hReverse (by rw [hCLength]; exact hSize) hSeed hCut12
  have hMember : (Q 11).take n∈inv ((Q 13).take n) [] 1 1 2 := by
    simpa only [hCLength] using hMember0
  have hPadBound : bounded (Q 11++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 11).take n++((Q 11).drop n++[10,13])=Q 11++[10,13] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeep : terminal16StrongPrefixPossible ((Q 11).take n) 6=true :=
    terminal16_strong_prefix_possible_of_state
      ((Q 11).take n) ((Q 11).drop n++[10,13]) 6
      (by simpa only [hJoin] using hPadBound)
      (by simpa only [hJoin] using hDstate)
  exact ⟨hState,hCLength,hDLength,hMember,hKeep⟩

theorem phase11_predecessor_for_phase13_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (cs : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B)
    (hn : n≤(Q 13).length) (hPrefix : (Q 13).take n=cs) :
    PhaseElevenThirteenPredecessorPrefix Q B n ∧ cs.length=n ∧
      (Q 11).take n∈inv cs [] 1 1 2 := by
  have hAll := phase11_phase13_predecessor_prefix Q B n hState hn
  refine ⟨hAll,?_,?_⟩
  · simpa only [hPrefix] using hAll.2.1
  · simpa only [hPrefix] using hAll.2.2.2.1

theorem returning_phase11_phase13_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseElevenThirteenPredecessorPrefix Q B n := by
  have hParent := phase15_trace_phase12_terminal16 Q h B hTrace
  have hState := phase12_state_phase10_phase11_same_word Q h B hParent
  exact phase11_phase13_predecessor_prefix Q B n hState hn

#print axioms phase11_phase13_predecessor_prefix
#print axioms phase11_predecessor_for_phase13_prefix
#print axioms returning_phase11_phase13_predecessor_prefix
end PhaseElevenThirteenSameWordPredecessor
end UniformCapLeftTailDynamics
