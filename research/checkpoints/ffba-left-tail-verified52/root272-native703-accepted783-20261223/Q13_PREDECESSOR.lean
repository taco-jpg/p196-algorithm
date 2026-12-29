import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveFourteenSameWordTerminalState
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! The SAME Q13 predecessor of the actual word 11::B.
The whole phase12/14 state is retained first. Both source-head seeds come
from its original trace. The reflected carry of aligned Q13 is left
variable in the full phase14 map and in the existing inverse cover.
No finite search or additional physical premise is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwelveFourteenSameWordTerminalState
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwelveFourteenSameWordPredecessor

private theorem head_seed
    (C : List Nat) (a : Nat) (hC : C≠[]) (hHead : C.headD 0=a) :
    ∃ T, C=[a]++T := by
  cases C with
  | nil => exact False.elim (hC rfl)
  | cons c T =>
    have hc : c=a := by
      simpa only [List.headD_cons] using hHead
    subst c
    exact ⟨T,rfl⟩

abbrev PhaseTwelveFourteenPredecessorPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseTwelveFourteenSameWordState Q B ∧
    ((Q 13).take (n+1)).length=n+1 ∧
    (Q 13).take (n+1)∈
      inv (11::B.take n) [2] 0 0 7 ++
        inv (11::B.take n) [6] 0 0 7 ∧
    terminal16StrongPrefixPossible ((Q 13).take (n+1)) 2=true

theorem phase12_phase14_predecessor_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hState : PhaseTwelveFourteenSameWordState Q B)
    (hn : n≤B.length) :
    PhaseTwelveFourteenPredecessorPrefix Q B n := by
  have hData := hState
  rcases hData with
    ⟨hTrace,_,hC,hU,hRow14,_,hReverse,_,hCstate,_,hMap14,_,_,_,_,hLengthB⟩
  have hEnds : PhaseFourteenEnds Q (Q 13) := hTrace.1
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) := by
    simpa only [hRow14] using hU
  have hYsLength : (11::B.take n).length=n+1 := by
    rw [List.length_cons,List.length_take_of_le hn]
  have hSize : n+1≤(Q 13).length := by
    rw [←hLengthB]
    exact Nat.add_le_add_right hn 1
  have hTakeLength : ((Q 13).take (n+1)).length=n+1 :=
    List.length_take_of_le hSize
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
      (11::B.take n)++(B.drop n++[16]) := by
    simpa only [List.cons_append,←List.append_assoc,List.take_append_drop]
      using hScan14
  have hCover (seed : List Nat) (hSeed : ∃ T, Q 13=seed++T) :
      (Q 13).take (n+1)∈inv (11::B.take n) seed 0 0 7 := by
    have hMember := full_padded_prefix_mem
      (Q 13) seed (11::B.take n) (B.drop n++[16])
      0 0 0 0 7 8 hC hG (by decide) (by decide) (by decide)
      hReverse (by rw [hYsLength]; exact hSize) hSeed hCut14
    simpa only [hYsLength] using hMember
  have hMembership :
      (Q 13).take (n+1)∈
        inv (11::B.take n) [2] 0 0 7 ++
          inv (11::B.take n) [6] 0 0 7 := by
    rcases hEnds.2.1 with ⟨h2,_⟩ | ⟨h6,_⟩
    · exact List.mem_append_left _
        (hCover [2] (head_seed (Q 13) 2 hEnds.1 h2))
    · exact List.mem_append_right _
        (hCover [6] (head_seed (Q 13) 6 hEnds.1 h6))
  have hPadBound : bounded (Q 13++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hC x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin :
      (Q 13).take (n+1)++((Q 13).drop (n+1)++[4,10])=
      Q 13++[4,10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeep : terminal16StrongPrefixPossible ((Q 13).take (n+1)) 2=true :=
    terminal16_strong_prefix_possible_of_state
      ((Q 13).take (n+1)) ((Q 13).drop (n+1)++[4,10]) 2
      (by simpa only [hJoin] using hPadBound)
      (by simpa only [hJoin] using hCstate)
  exact ⟨hState,hTakeLength,hMembership,hKeep⟩

theorem returning_phase12_phase14_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤B.length) :
    PhaseTwelveFourteenPredecessorPrefix Q B n := by
  exact phase12_phase14_predecessor_prefix Q B n
    (phase15_trace_phase12_terminal16 Q h B hTrace) hn

#print axioms head_seed
#print axioms phase12_phase14_predecessor_prefix
#print axioms returning_phase12_phase14_predecessor_prefix
end PhaseTwelveFourteenSameWordPredecessor
end UniformCapLeftTailDynamics
