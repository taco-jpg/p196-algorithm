import P196.UniformCapLeftTailDynamics.RootEightClosingTenSameZeroOrigin
import P196.UniformCapLeftTailDynamics.RootEightPaddedSuffixReverseCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenCarryAnnotatedPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenCarryAnnotatedPredecessor

/-! Adjacent Q11/Q13 constraints from the SAME complete phase12 map.
The original predecessor parameter n is independent of common cut k.
The source alignment uses1/1, while its image endpoint uses reverse0.
The target Q13 source/image endpoints use0/0, as in the accepted
phase13/15 annotation; that annotation's n+1 indexing is not changed.
The complete phase12 residual retains reflected0, base2, terminal2
and output suffix[4]. The accepted scalar boundary is reused.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseElevenThirteenSameWordPredecessor PhaseElevenThirteenCarryAnnotatedPredecessor
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open ClosingTenSameZeroOrigin PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenEndpointCompatibility

def PhaseElevenSourceEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 11).take k,exitCarry ((Q 11).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop k).reverse 0)

def PhaseThirteenTargetEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 13).take k,exitCarry ((Q 13).drop k).reverse 0,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0).drop k).reverse 0)

def phaseElevenRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 1 row.2.1

def phaseElevenRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseElevenRowImage row) 0

def phaseElevenRowInitialPad (row : EndpointRow) : Nat :=
  2+exitCarry (phaseElevenRowImage row).reverse row.2.2

def phaseElevenRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseElevenRowImage row) row.2.2 (phaseElevenRowInitialPad row)

abbrev PhaseElevenThirteenEndpointCompatible (eleven thirteen : EndpointRow) : Prop :=
  (phaseElevenRowPad eleven+phaseElevenRowInlet eleven<eleven.2.2 → thirteen.2.1=0) ∧
  (eleven.2.2+10≤phaseElevenRowPad eleven+phaseElevenRowInlet eleven → thirteen.2.1=1)

def phaseElevenThirteenEndpointPossible (eleven thirteen : EndpointRow) : Bool :=
  decide (PhaseElevenThirteenEndpointCompatible eleven thirteen)

theorem terminal_four_reverse_one (W : List Nat) :
    exitCarry (W++[4]).reverse 1=exitCarry W.reverse 0 := by
  calc
    exitCarry (W++[4]).reverse 1=
        exitCarry W.reverse (exitCarry ([4] : List Nat).reverse 1) := by
      rw [List.reverse_append,exit_append]
    _=exitCarry W.reverse 0 := rfl

structure PhaseElevenThirteenEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 11).length
  target_length : k≤(Q 13).length
  image_prefix :
    phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)=(Q 12).take k
  image_endpoint :
    (PhaseElevenSourceEndpoint Q k).2.2=exitCarry ((Q 12).drop k).reverse 0
  initial_pad :
    phaseElevenRowInitialPad (PhaseElevenSourceEndpoint Q k)=
      2+exitCarry (Q 12).reverse 0
  complete_residual :
    paddedScan ((Q 12).drop k)
      (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)) 0
      (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)) 2=(Q 13).drop k++[4]
  padded_target_endpoint :
    exitCarry ((Q 13).drop k++[4]).reverse 1=
      (PhaseThirteenTargetEndpoint Q k).2.1
  source_terminal : Terminal16State (Q 11++[10,13]) 6
  target_terminal : Terminal16State (Q 13++[4,10]) 2
  residual_state :
    (PhaseElevenSourceEndpoint Q k).2.2≤
        phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k) →
      Terminal16State ((Q 13).drop k++[4,10])
        (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)-
          (PhaseElevenSourceEndpoint Q k).2.2)
  compatible :
    PhaseElevenThirteenEndpointCompatible (PhaseElevenSourceEndpoint Q k) (PhaseThirteenTargetEndpoint Q k)
  possible :
    phaseElevenThirteenEndpointPossible (PhaseElevenSourceEndpoint Q k) (PhaseThirteenTargetEndpoint Q k)=true
  zero_cut :
    k=0 →
      phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)=[] ∧
      phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=0 ∧
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)=
        2+(PhaseElevenSourceEndpoint Q k).2.2
  full_cut :
    k=(Q 11).length →
      (PhaseElevenSourceEndpoint Q k).2.1=1 ∧ (PhaseElevenSourceEndpoint Q k).2.2=0 ∧
      (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧ (PhaseThirteenTargetEndpoint Q k).2.2=0 ∧
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=2

theorem phase11_phase13_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseElevenThirteenPredecessorPrefix Q B n)
    (hk : k≤(Q 11).length) :
    PhaseElevenThirteenPredecessorPrefix Q B n ∧ PhaseElevenThirteenEndpointData Q k := by
  have hStateData := hParent.1
  rcases hStateData with
    ⟨hEarlier,hQ10,hQ11,hMap10,hForward11,hReverse11,hRow12,
      hTerminal11,hWhole11,hLength11,hLength12⟩
  have hEarlierData := hEarlier
  rcases hEarlierData with
    ⟨hTrace,hQ12,hQ13,hQ14,hRow14,hForward13,hReverse13,hMap12,
      hTerminal13,hWhole13,hMap14,hQ15,hBTerminal,
      hLength13Image,hLength14,hLengthB⟩
  have hLength13 : (Q 13).length=(Q 11).length :=
    hLength13Image.trans hLength12
  have hAnnotated := phase11_phase13_carry_annotated_prefix Q B n hParent
  have hAnnotatedData := hAnnotated
  rcases hAnnotatedData with
    ⟨hOldParent,hImage,hSize11,hSize13,hSourceSplit,hImageSplit,
      hWhole12,hCut12,hSourceBound,hSourceState,hSourceCarry,hMember,hKeep⟩
  have hPhase12 : paddedScan (Q 12) 0 0
      (2+exitCarry (Q 12).reverse 0) 2=Q 13++[4] := by
    simpa only [←hRow12] using hWhole12
  have hkThirteen : k≤(Q 13).length := by
    rw [hLength13]
    exact hk
  have hkImage : k≤(Q 12).length := by
    rw [hLength12]
    exact hk
  have hPrefix :
      phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)=(Q 12).take k := by
    rw [hRow12]
    simpa only [phaseElevenRowImage,PhaseElevenSourceEndpoint] using
      (aligned_take_same_suffix_port (Q 11) 1 1 k hk)
  have hImagePort :
      (PhaseElevenSourceEndpoint Q k).2.2=exitCarry ((Q 12).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop k).reverse 0=
      exitCarry ((Q 12).drop k).reverse 0
    rw [hRow12]
  have hGlobalReverse :
      exitCarry (Q 12).reverse 0=
        exitCarry ((Q 12).take k).reverse (exitCarry ((Q 12).drop k).reverse 0) := by
    calc
      exitCarry (Q 12).reverse 0=
          exitCarry (((Q 12).take k++(Q 12).drop k).reverse) 0 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 12).take k).reverse (exitCarry ((Q 12).drop k).reverse 0) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseElevenRowInitialPad (PhaseElevenSourceEndpoint Q k)=
        2+exitCarry (Q 12).reverse 0 := by
    rw [phaseElevenRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 2+a) hGlobalReverse.symm
  have hInlet :
      phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=exitCarry ((Q 12).take k) 0 := by
    rw [phaseElevenRowInlet,hPrefix]
  have hPad :
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)=
        prefixSeamPad ((Q 12).take k) (exitCarry ((Q 12).drop k).reverse 0)
          (2+exitCarry (Q 12).reverse 0) := by
    rw [phaseElevenRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop :
      (Q 13++[4]).drop k=(Q 13).drop k++[4] :=
    List.drop_append_of_le_length hkThirteen
  have hCut0 := padded_scan_append_drop
    ((Q 12).take k) ((Q 12).drop k) 0 0 (2+exitCarry (Q 12).reverse 0) 2
  have hCut :
      (Q 13).drop k++[4]=
        paddedScan ((Q 12).drop k) (exitCarry ((Q 12).take k) 0) 0
          (prefixSeamPad ((Q 12).take k) (exitCarry ((Q 12).drop k).reverse 0)
            (2+exitCarry (Q 12).reverse 0)) 2 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hPhase12,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 12).drop k)
        (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)) 0
        (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)) 2=(Q 13).drop k++[4] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hQ12 x
    have hm : x∈(Q 12).take k++(Q 12).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 12).drop k) := by
    intro x hx
    apply hQ12 x
    have hm : x∈(Q 12).take k++(Q 12).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hU : bounded ((Q 13).drop k) := by
    intro x hx
    apply hQ13 x
    have hm : x∈(Q 13).take k++(Q 13).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hOutput : bounded ((Q 13).drop k++[4]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hU x hx
    · have hx4 : x=4 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      subst x
      decide
  have hi : phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)≤1 :=
    exit_bound (phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)) 0 (by decide) hG
  have hTargetPort :
      exitCarry ((Q 13).drop k++[4]).reverse 1=
        (PhaseThirteenTargetEndpoint Q k).2.1 := by
    simpa only [PhaseThirteenTargetEndpoint] using
      terminal_four_reverse_one ((Q 13).drop k)
  have hConstraints := padded_seam_endpoint_constraints
    ((Q 12).drop k) ((Q 13).drop k++[4])
    (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k))
    (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)) hH hOutput hi hMap
  have hCompatible :
      PhaseElevenThirteenEndpointCompatible (PhaseElevenSourceEndpoint Q k) (PhaseThirteenTargetEndpoint Q k) := by
    constructor
    · intro hSmall
      have hLow := hConstraints.1 (by simpa only [hImagePort] using hSmall)
      exact hTargetPort.symm.trans hLow
    · intro hLarge
      have hHigh := hConstraints.2 (by simpa only [hImagePort] using hLarge)
      exact hTargetPort.symm.trans hHigh
  have hState :
      (PhaseElevenSourceEndpoint Q k).2.2≤
          phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k) →
        Terminal16State ((Q 13).drop k++[4,10])
          (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)-
            (PhaseElevenSourceEndpoint Q k).2.2) := by
    intro hNonnegative
    have hBalance :
        phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=
          (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)-
            (PhaseElevenSourceEndpoint Q k).2.2)+exitCarry ((Q 12).drop k).reverse 0 := by
      rw [←hImagePort]
      exact (Nat.sub_add_cancel hNonnegative).symm
    have hState0 := padded_terminal16_state
      ((Q 12).drop k) ((Q 13).drop k++[4])
      (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)) 0
      (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)) 2
      (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)-
        (PhaseElevenSourceEndpoint Q k).2.2)
      hH hi (by decide) (by decide) hBalance hMap.symm
    simpa only [Nat.add_zero,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hState0
  have hPossible :
      phaseElevenThirteenEndpointPossible (PhaseElevenSourceEndpoint Q k) (PhaseThirteenTargetEndpoint Q k)=true := by
    change decide (PhaseElevenThirteenEndpointCompatible
      (PhaseElevenSourceEndpoint Q k) (PhaseThirteenTargetEndpoint Q k))=true
    exact decide_eq_true hCompatible
  have hZero :
      k=0 →
        phaseElevenRowImage (PhaseElevenSourceEndpoint Q k)=[] ∧
        phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=0 ∧
        phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)=2+(PhaseElevenSourceEndpoint Q k).2.2 := by
    intro hK
    subst k
    exact ⟨rfl,rfl,rfl⟩
  have hFull :
      k=(Q 11).length →
        (PhaseElevenSourceEndpoint Q k).2.1=1 ∧ (PhaseElevenSourceEndpoint Q k).2.2=0 ∧
        (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧ (PhaseThirteenTargetEndpoint Q k).2.2=0 ∧
        phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)=2 := by
    intro hK
    have hKThirteen : k=(Q 13).length := hK.trans hLength13.symm
    have hKImage : k=(Q 12).length := hK.trans hLength12.symm
    have hElevenPorts :
        (PhaseElevenSourceEndpoint Q k).2.1=1 ∧ (PhaseElevenSourceEndpoint Q k).2.2=0 := by
      simpa only [PhaseElevenSourceEndpoint,hK] using complete_cut_endpoint_inlets (Q 11) 1 1 0
    have hThirteenPorts :
        (PhaseThirteenTargetEndpoint Q k).2.1=0 ∧ (PhaseThirteenTargetEndpoint Q k).2.2=0 := by
      simpa only [PhaseThirteenTargetEndpoint,hKThirteen] using complete_cut_endpoint_inlets (Q 13) 0 0 0
    have hEmptyImage : (Q 12).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 12))
    have hEmptyTarget : (Q 13).drop k=[] := by
      simpa only [hKThirteen] using (List.drop_length (l:=Q 13))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [2+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)+
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)]=[4] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    have hSum :
        2+(phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+
          phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k))=2+2 := by
      calc
        2+(phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)+
          phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k))=
            2+(phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)+
              phaseElevenRowPad (PhaseElevenSourceEndpoint Q k)) :=
          congrArg (fun a : Nat => 2+a) (Nat.add_comm
            (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k))
            (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)))
        _=2+phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k)+
            phaseElevenRowPad (PhaseElevenSourceEndpoint Q k) :=
          (Nat.add_assoc 2 (phaseElevenRowInlet (PhaseElevenSourceEndpoint Q k))
            (phaseElevenRowPad (PhaseElevenSourceEndpoint Q k))).symm
        _=4 := hCell
        _=2+2 := rfl
    exact ⟨hElevenPorts.1,hElevenPorts.2,hThirteenPorts.1,hThirteenPorts.2,
      Nat.add_left_cancel hSum⟩
  exact ⟨hParent,
    { source_length := hk
      target_length := hkThirteen
      image_prefix := hPrefix
      image_endpoint := hImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      padded_target_endpoint := hTargetPort
      source_terminal := hTerminal11
      target_terminal := hTerminal13
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      zero_cut := hZero
      full_cut := hFull }⟩

theorem closing_phase11_phase13_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 11).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseElevenThirteenEndpointData Q k := by
  exact ⟨hWhole,
    (phase11_phase13_endpoint_compatibility Q B n k hWhole.1.1.1.1.1.1.1 hk).2⟩

theorem closing_phase11_phase13_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      PhaseElevenThirteenCarryAnnotatedPrefix Q B n ∧
      PhaseElevenThirteenEndpointData Q n ∧
      PhaseElevenSourceEndpoint Q n∈invWithPorts ((Q 13).take n) [] 1 1 2 := by
  have hParent : PhaseElevenThirteenPredecessorPrefix Q B n := hWhole.1.1.1.1.1.1.1
  have hEleven := phase11_phase13_carry_annotated_prefix Q B n hParent
  have hElevenData := hEleven
  rcases hElevenData with
    ⟨hElevenParent,hImage,hSize11,hSize13,hSourceSplit,hImageSplit,
      hWhole12,hCut12,hSourceBound,hSourceState,hSourceCarry,hMember,hKeep⟩
  have hData := (phase11_phase13_endpoint_compatibility Q B n n hParent hSize11).2
  have hCanonical :
      PhaseElevenSourceEndpoint Q n∈invWithPorts ((Q 13).take n) [] 1 1 2 := by
    simpa only [PhaseElevenSourceEndpoint] using hMember
  exact ⟨hWhole,hEleven,hData,hCanonical⟩

#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenEndpointCompatibility.terminal_four_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenEndpointCompatibility.phase11_phase13_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenEndpointCompatibility.closing_phase11_phase13_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseElevenThirteenEndpointCompatibility.closing_phase11_phase13_annotated_endpoint_compatibility
end PhaseElevenThirteenEndpointCompatibility
end UniformCapLeftTailDynamics
