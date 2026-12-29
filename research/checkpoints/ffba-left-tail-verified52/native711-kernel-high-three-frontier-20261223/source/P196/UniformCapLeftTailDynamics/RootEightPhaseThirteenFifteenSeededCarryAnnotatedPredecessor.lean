import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenCarryAnnotatedPredecessor
import Lean.PrivateName

/-! The SAME actual Q13 endpoint row in the original two seeded inverse branches.
The complete accepted annotated parent remains first, including its ordinary
seeded membership, full padded map, actual take/drop cuts and exact terminal filter.
The seed is obtained from that same parent's phase14 endpoint alternatives.
No inverse evaluation or additional physical premise is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwelveFourteenSameWordPredecessor
open CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
open PhaseThirteenFifteenCarryAnnotatedPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenFifteenSeededCarryAnnotatedPredecessor

macro "seededQ13ExistingHeadSeed" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveFourteenSameWordPredecessor
    `UniformCapLeftTailDynamics.PhaseTwelveFourteenSameWordPredecessor.head_seed))

def phase13EndpointRow (Q : Nat → List Nat) (n : Nat) : EndpointRow :=
  ((Q 13).take (n+1),exitCarry ((Q 13).drop (n+1)).reverse 0,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop (n+1)).reverse 0)

abbrev PhaseThirteenFifteenSeededCarryAnnotatedPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseThirteenFifteenCarryAnnotatedPrefix Q B n ∧
    (((∃ T, Q 13=[2]++T) ∧
        phase13EndpointRow Q n∈invWithPorts (11::B.take n) [2] 0 0 7) ∨
     ((∃ T, Q 13=[6]++T) ∧
        phase13EndpointRow Q n∈invWithPorts (11::B.take n) [6] 0 0 7)) ∧
    phase13EndpointRow Q n∈
      invWithPorts (11::B.take n) [2] 0 0 7 ++
        invWithPorts (11::B.take n) [6] 0 0 7 ∧
    phase13EndpointRow Q n∈
      (invWithPorts (11::B.take n) [2] 0 0 7 ++
        invWithPorts (11::B.take n) [6] 0 0 7).filter
          (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1)

theorem phase13_phase15_seeded_carry_annotated_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseThirteenFifteenCarryAnnotatedPrefix Q B n) :
    PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B n := by
  have hData := hParent
  rcases hData with
    ⟨hOrdinary,hG,hSize13,hSizeB,_,_,hTargetTake,hTargetDrop,_,hCut14,
      _,_,_,_,hKeep⟩
  have hStateData := hOrdinary.1
  rcases hStateData with
    ⟨hTrace,_,hQ13,_,_,_,hReverse,_,_,_,_,_,_,_,_,_⟩
  have hEnds : PhaseFourteenEnds Q (Q 13) := hTrace.1
  have hTargetLength : (11::B.take n).length=n+1 := by
    rw [List.length_cons,List.length_take_of_le hSizeB]
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).reverse 0) 8=
      (11::B.take n)++(B.drop n++[16]) := by
    simpa only [hTargetTake,hTargetDrop] using hCut14
  have hCover (seed : List Nat) (hSeed : ∃ T, Q 13=seed++T) :
      phase13EndpointRow Q n∈invWithPorts (11::B.take n) seed 0 0 7 := by
    have hAll := full_padded_prefix_mem_with_ports
      (Q 13) seed (11::B.take n) (B.drop n++[16])
      0 0 0 0 7 8 hQ13 hG (by decide) (by decide) (by decide)
      hReverse (by rw [hTargetLength]; exact hSize13) hSeed hCut
    simpa only [hTargetLength,phase13EndpointRow] using hAll.2.2
  have hSeeded :
      (((∃ T, Q 13=[2]++T) ∧
          phase13EndpointRow Q n∈invWithPorts (11::B.take n) [2] 0 0 7) ∨
       ((∃ T, Q 13=[6]++T) ∧
          phase13EndpointRow Q n∈invWithPorts (11::B.take n) [6] 0 0 7)) := by
    rcases hEnds.2.1 with ⟨h2,_⟩ | ⟨h6,_⟩
    · have hSeed := seededQ13ExistingHeadSeed (Q 13) 2 hEnds.1 h2
      exact Or.inl ⟨hSeed,hCover [2] hSeed⟩
    · have hSeed := seededQ13ExistingHeadSeed (Q 13) 6 hEnds.1 h6
      exact Or.inr ⟨hSeed,hCover [6] hSeed⟩
  have hMember :
      phase13EndpointRow Q n∈
        invWithPorts (11::B.take n) [2] 0 0 7 ++
          invWithPorts (11::B.take n) [6] 0 0 7 := by
    rcases hSeeded with ⟨_,h2⟩ | ⟨_,h6⟩
    · exact List.mem_append_left _ h2
    · exact List.mem_append_right _ h6
  refine ⟨hParent,hSeeded,hMember,?_⟩
  apply List.mem_filter.mpr
  exact ⟨hMember,by simpa only [phase13EndpointRow] using hKeep⟩

theorem returning_phase13_phase15_seeded_carry_annotated_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤B.length) :
    PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B n := by
  exact phase13_phase15_seeded_carry_annotated_prefix Q B n
    (returning_phase13_phase15_carry_annotated_prefix Q h B n hTrace hn)

#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenSeededCarryAnnotatedPredecessor.phase13_phase15_seeded_carry_annotated_prefix
#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenSeededCarryAnnotatedPredecessor.returning_phase13_phase15_seeded_carry_annotated_prefix
end PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
end UniformCapLeftTailDynamics
