import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenSeededCarryAnnotatedPredecessor

/-! Endpoint transport from the SAME actual Q13 to the seeded target 11::B.
The original whole-parent parameter n remains independent of common cut k.
The source uses its existing original Q13 row, with source/image reverse0.
The target records only its actual reverse1 exit; no target image port is added.
The complete phase14 map retains outer0, reflected0, base7, terminal8 and [16].
Successor cuts retain the exact one-cell offset into B, including the full cut.
All scalar boundary and seeded-membership suppliers are reused unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwelveFourteenSameWordTerminalState PhaseTwelveFourteenSameWordPredecessor
open PhaseElevenThirteenSameWordPredecessor
open PhaseThirteenFifteenCarryAnnotatedPredecessor
open PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTenSameZeroOrigin
open PaddedSuffixReverseCompatibility PhaseOneThreeEndpointCompatibility
open PhaseElevenThirteenEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenFifteenEndpointCompatibility

def phaseThirteenRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1

def phaseThirteenRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseThirteenRowImage row) 0

def phaseThirteenRowInitialPad (row : EndpointRow) : Nat :=
  7+exitCarry (phaseThirteenRowImage row).reverse row.2.2

def phaseThirteenRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseThirteenRowImage row) row.2.2 (phaseThirteenRowInitialPad row)

def phaseFifteenSeededReverseEndpoint (B : List Nat) (k : Nat) : Nat :=
  exitCarry ((11::B).drop k).reverse 1

abbrev PhaseThirteenFifteenEndpointCompatible (source : EndpointRow) (targetReverse : Nat) : Prop :=
  (phaseThirteenRowPad source+phaseThirteenRowInlet source<source.2.2 → targetReverse=0) ∧
  (source.2.2+10≤phaseThirteenRowPad source+phaseThirteenRowInlet source → targetReverse=1)

def phaseThirteenFifteenEndpointPossible (source : EndpointRow) (targetReverse : Nat) : Bool :=
  decide (PhaseThirteenFifteenEndpointCompatible source targetReverse)

structure PhaseThirteenFifteenEndpointData
    (Q : Nat → List Nat) (B : List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 13).length
  image_length : k≤(Q 14).length
  target_length : k≤(11::B).length
  seed_length : B.length+1=(Q 13).length
  target_word : Q 15=11::B
  image_alignment : Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0
  complete_map :
    paddedScan (Q 14) 0 0 (7+exitCarry (Q 14).reverse 0) 8=(11::B)++[16]
  image_prefix :
    phaseThirteenRowImage (PhaseThirteenTargetEndpoint Q k)=(Q 14).take k
  image_endpoint :
    (PhaseThirteenTargetEndpoint Q k).2.2=exitCarry ((Q 14).drop k).reverse 0
  initial_pad :
    phaseThirteenRowInitialPad (PhaseThirteenTargetEndpoint Q k)=
      7+exitCarry (Q 14).reverse 0
  complete_residual :
    paddedScan ((Q 14).drop k)
      (phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)) 0
      (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)) 8=(11::B).drop k++[16]
  source_terminal : Terminal16State (Q 13++[4,10]) 2
  tail_terminal : Terminal16State B 4
  whole_target_terminal : Terminal16State (11::B) 7
  residual_state :
    (PhaseThirteenTargetEndpoint Q k).2.2≤
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k) →
      Terminal16State ((11::B).drop k)
        (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)-
            (PhaseThirteenTargetEndpoint Q k).2.2)
  compatible :
    PhaseThirteenFifteenEndpointCompatible
      (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)
  possible :
    phaseThirteenFifteenEndpointPossible
      (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)=true
  seed_offset :
    ∀ m : Nat, k=m+1 →
      m≤B.length ∧
      (11::B).take k=11::B.take m ∧
      (11::B).drop k=B.drop m ∧
      phaseFifteenSeededReverseEndpoint B k=exitCarry (B.drop m).reverse 1
  zero_cut :
    k=0 →
      (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧
      phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)=0 ∧
      phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)=
        7+(PhaseThirteenTargetEndpoint Q k).2.2 ∧
      phaseFifteenSeededReverseEndpoint B k=1
  full_cut :
    k=(Q 13).length →
      (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧
      (PhaseThirteenTargetEndpoint Q k).2.2=0 ∧
      phaseFifteenSeededReverseEndpoint B k=1 ∧
      phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
        phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)=8

theorem phase13_seeded_phase15_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (k : Nat)
    (hParent : PhaseTwelveFourteenSameWordState Q B)
    (hk : k≤(Q 13).length) :
    PhaseTwelveFourteenSameWordState Q B ∧ PhaseThirteenFifteenEndpointData Q B k := by
  have hStateData := hParent
  rcases hStateData with
    ⟨hTrace,hQ12,hQ13,hQ14,hRow14,hForward13,hReverse13,hMap12,
      hTerminal13,hWhole12,hMap14,hRow15,hBTerminal,
      hLength13,hLength14,hLengthB⟩
  have hB : bounded B := hTrace.2.1.1
  have hBReverse : exitCarry B.reverse 1=1 := hTrace.2.1.2.2.2.2.1
  have hSeeded : bounded (11::B) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      decide
    · exact hB x hx
  have hTargetLength : (11::B).length=(Q 13).length := by
    simpa only [List.length_cons] using hLengthB
  have hkTarget : k≤(11::B).length := by
    rw [hTargetLength]
    exact hk
  have hkImage : k≤(Q 14).length := by
    rw [hLength14]
    exact hk
  have hPhase14 :
      paddedScan (Q 14) 0 0 (7+exitCarry (Q 14).reverse 0) 8=(11::B)++[16] := by
    simpa only [PhaseFourteenPrefix.phase14Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hMap14
  have hPrefix :
      phaseThirteenRowImage (PhaseThirteenTargetEndpoint Q k)=(Q 14).take k := by
    rw [hRow14]
    simpa only [phaseThirteenRowImage,PhaseThirteenTargetEndpoint] using
      (aligned_take_same_suffix_port (Q 13) 0 0 k hk)
  have hImagePort :
      (PhaseThirteenTargetEndpoint Q k).2.2=exitCarry ((Q 14).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop k).reverse 0=
      exitCarry ((Q 14).drop k).reverse 0
    rw [hRow14]
  have hGlobalReverse :
      exitCarry (Q 14).reverse 0=
        exitCarry ((Q 14).take k).reverse (exitCarry ((Q 14).drop k).reverse 0) := by
    calc
      exitCarry (Q 14).reverse 0=
          exitCarry (((Q 14).take k++(Q 14).drop k).reverse) 0 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 14).take k).reverse (exitCarry ((Q 14).drop k).reverse 0) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseThirteenRowInitialPad (PhaseThirteenTargetEndpoint Q k)=
        7+exitCarry (Q 14).reverse 0 := by
    rw [phaseThirteenRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 7+a) hGlobalReverse.symm
  have hInlet :
      phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)=exitCarry ((Q 14).take k) 0 := by
    rw [phaseThirteenRowInlet,hPrefix]
  have hPad :
      phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)=
        prefixSeamPad ((Q 14).take k) (exitCarry ((Q 14).drop k).reverse 0)
          (7+exitCarry (Q 14).reverse 0) := by
    rw [phaseThirteenRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop : ((11::B)++[16]).drop k=(11::B).drop k++[16] :=
    List.drop_append_of_le_length hkTarget
  have hCut0 := padded_scan_append_drop
    ((Q 14).take k) ((Q 14).drop k) 0 0 (7+exitCarry (Q 14).reverse 0) 8
  have hCut :
      (11::B).drop k++[16]=
        paddedScan ((Q 14).drop k) (exitCarry ((Q 14).take k) 0) 0
          (prefixSeamPad ((Q 14).take k) (exitCarry ((Q 14).drop k).reverse 0)
            (7+exitCarry (Q 14).reverse 0)) 8 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hPhase14,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 14).drop k)
        (phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)) 0
        (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)) 8=(11::B).drop k++[16] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseThirteenRowImage (PhaseThirteenTargetEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hQ14 x
    have hm : x∈(Q 14).take k++(Q 14).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 14).drop k) := by
    intro x hx
    apply hQ14 x
    have hm : x∈(Q 14).take k++(Q 14).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hTarget : bounded ((11::B).drop k) := by
    intro x hx
    apply hSeeded x
    have hm : x∈(11::B).take k++(11::B).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)≤1 :=
    exit_bound (phaseThirteenRowImage (PhaseThirteenTargetEndpoint Q k)) 0 (by decide) hG
  have hConstraints := padded_terminal_eight_endpoint_constraints
    ((Q 14).drop k) ((11::B).drop k)
    (phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k))
    (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)) hH hTarget hi hMap
  have hWholeConstraints := padded_terminal_eight_endpoint_constraints
    (Q 14) (11::B) 0 (7+exitCarry (Q 14).reverse 0)
    hQ14 hSeeded (by decide) hPhase14
  have hWholeNonnegative :
      exitCarry (Q 14).reverse 0≤(7+exitCarry (Q 14).reverse 0)+0 := by
    simpa only [Nat.add_zero] using (Nat.le_add_left (exitCarry (Q 14).reverse 0) 7)
  have hWholeBalance :
      (7+exitCarry (Q 14).reverse 0)+0-exitCarry (Q 14).reverse 0=7 := by
    simpa only [Nat.add_zero] using (Nat.add_sub_cancel 7 (exitCarry (Q 14).reverse 0))
  have hWholeTerminal : Terminal16State (11::B) 7 := by
    simpa only [hWholeBalance] using hWholeConstraints.2.2 hWholeNonnegative
  have hCompatible :
      PhaseThirteenFifteenEndpointCompatible
        (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k) := by
    constructor
    · intro hSmall
      change exitCarry ((11::B).drop k).reverse 1=0
      apply hConstraints.1
      simpa only [hImagePort] using hSmall
    · intro hLarge
      change exitCarry ((11::B).drop k).reverse 1=1
      apply hConstraints.2.1
      simpa only [hImagePort] using hLarge
  have hResidualState :
      (PhaseThirteenTargetEndpoint Q k).2.2≤
          phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
            phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k) →
        Terminal16State ((11::B).drop k)
          (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
            phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)-
              (PhaseThirteenTargetEndpoint Q k).2.2) := by
    intro hNonnegative
    have hState0 := hConstraints.2.2 (by simpa only [hImagePort] using hNonnegative)
    simpa only [hImagePort] using hState0
  have hPossible :
      phaseThirteenFifteenEndpointPossible
        (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)=true :=
    decide_eq_true hCompatible
  have hOffset :
      ∀ m : Nat, k=m+1 →
        m≤B.length ∧
        (11::B).take k=11::B.take m ∧
        (11::B).drop k=B.drop m ∧
        phaseFifteenSeededReverseEndpoint B k=exitCarry (B.drop m).reverse 1 := by
    intro m hK
    have hM : m≤B.length := Nat.le_of_succ_le_succ
      (by simpa only [hK,List.length_cons] using hkTarget)
    have hTake : (11::B).take k=11::B.take m := by
      simpa only [hK] using (show (11::B).take (m+1)=11::B.take m from rfl)
    have hDrop : (11::B).drop k=B.drop m := by
      simpa only [hK] using (show (11::B).drop (m+1)=B.drop m from rfl)
    have hPort : phaseFifteenSeededReverseEndpoint B k=exitCarry (B.drop m).reverse 1 := by
      change exitCarry ((11::B).drop k).reverse 1=exitCarry (B.drop m).reverse 1
      rw [hDrop]
    exact ⟨hM,hTake,hDrop,hPort⟩
  have hSeededReverse : exitCarry (11::B).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,hBReverse] using
      (show exitCarry ([11] : List Nat) 1=1 from rfl)
  have hZero :
      k=0 →
        (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧
        phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)=0 ∧
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)=
          7+(PhaseThirteenTargetEndpoint Q k).2.2 ∧
        phaseFifteenSeededReverseEndpoint B k=1 := by
    intro hK
    refine ⟨?_,?_,?_,?_⟩
    · change exitCarry ((Q 13).drop k).reverse 0=0
      rw [hK,List.drop_zero]
      exact hReverse13
    · rw [hInlet]
      simp only [hK,List.take_zero,exitCarry]
    · calc
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)=
            7+exitCarry (Q 14).reverse 0 := by
          rw [hPad]
          simp only [hK,List.take_zero,prefixSeamPad]
        _=7+(PhaseThirteenTargetEndpoint Q k).2.2 := by
          rw [hImagePort,hK,List.drop_zero]
    · change exitCarry ((11::B).drop k).reverse 1=1
      rw [hK,List.drop_zero]
      exact hSeededReverse
  have hFull :
      k=(Q 13).length →
        (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧
        (PhaseThirteenTargetEndpoint Q k).2.2=0 ∧
        phaseFifteenSeededReverseEndpoint B k=1 ∧
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)=8 := by
    intro hK
    have hKImage : k=(Q 14).length := hK.trans hLength14.symm
    have hKTarget : k=(11::B).length := hK.trans hTargetLength.symm
    have hSourcePorts :
        (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧
        (PhaseThirteenTargetEndpoint Q k).2.2=0 := by
      simpa only [PhaseThirteenTargetEndpoint,hK] using
        complete_cut_endpoint_inlets (Q 13) 0 0 0
    have hEmptyImage : (Q 14).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 14))
    have hEmptyTarget : (11::B).drop k=[] := by
      simpa only [hKTarget] using (List.drop_length (l:=11::B))
    have hTargetPort : phaseFifteenSeededReverseEndpoint B k=1 := by
      simp only [phaseFifteenSeededReverseEndpoint,hEmptyTarget,List.reverse_nil,exitCarry]
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [8+phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)+
      phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)]=[16] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    have hSum :
        8+(phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k))=8+8 := by
      calc
        8+(phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k))=
            8+(phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)+
              phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k)) :=
          congrArg (fun a : Nat => 8+a) (Nat.add_comm
            (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k))
            (phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)))
        _=8+phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k)+
            phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k) :=
          (Nat.add_assoc 8 (phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q k))
            (phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q k))).symm
        _=16 := hCell
        _=8+8 := rfl
    exact ⟨hSourcePorts.1,hSourcePorts.2,hTargetPort,Nat.add_left_cancel hSum⟩
  exact ⟨hParent,
    { source_length := hk
      image_length := hkImage
      target_length := hkTarget
      seed_length := hLengthB
      target_word := hRow15
      image_alignment := hRow14
      complete_map := hPhase14
      image_prefix := hPrefix
      image_endpoint := hImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      source_terminal := hTerminal13
      tail_terminal := hBTerminal
      whole_target_terminal := hWholeTerminal
      residual_state := hResidualState
      compatible := hCompatible
      possible := hPossible
      seed_offset := hOffset
      zero_cut := hZero
      full_cut := hFull }⟩

theorem closing_phase13_seeded_phase15_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 13).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseThirteenFifteenEndpointData Q B k := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  exact ⟨hWhole,(phase13_seeded_phase15_endpoint_compatibility Q B k hState hk).2⟩

theorem closing_phase13_seeded_phase15_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n m : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hm : m≤B.length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B m ∧
      PhaseThirteenFifteenEndpointData Q B (m+1) ∧
      PhaseThirteenTargetEndpoint Q (m+1)∈
        (invWithPorts (11::B.take m) [2] 0 0 7 ++
          invWithPorts (11::B.take m) [6] 0 0 7).filter
            (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1) := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hOrdinary := phase12_phase14_predecessor_prefix Q B m hState hm
  have hAnnotated := phase13_phase15_carry_annotated_prefix Q B m hOrdinary
  have hSeeded := phase13_phase15_seeded_carry_annotated_prefix Q B m hAnnotated
  have hSize : m+1≤(Q 13).length := hAnnotated.2.2.1
  have hData :=
    (phase13_seeded_phase15_endpoint_compatibility Q B (m+1) hState hSize).2
  have hCanonical :
      PhaseThirteenTargetEndpoint Q (m+1)∈
        (invWithPorts (11::B.take m) [2] 0 0 7 ++
          invWithPorts (11::B.take m) [6] 0 0 7).filter
            (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1) := by
    simpa only [PhaseThirteenTargetEndpoint,phase13EndpointRow] using hSeeded.2.2.2
  exact ⟨hWhole,hSeeded,hData,hCanonical⟩

#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenEndpointCompatibility.phase13_seeded_phase15_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenEndpointCompatibility.closing_phase13_seeded_phase15_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseThirteenFifteenEndpointCompatibility.closing_phase13_seeded_phase15_annotated_endpoint_compatibility
end PhaseThirteenFifteenEndpointCompatibility
end UniformCapLeftTailDynamics
