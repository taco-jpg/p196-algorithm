import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenCarryAnnotatedPredecessor

/-! Adjacent V/Q9 endpoint constraints for the SAME complete phase8 map.
The canonical source is V=(Q7).tail++[4], with Q8=aligned V 0 0.
The outer forward inlet is1; both source and image reverse inlets are0.
The target Q9 source and image reverse inlets are1. No endpoints at
different levels are equated. The original parent index n is independent
of the common cut k, including zero and the complete-source border.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor PhaseNineElevenSameWordPredecessor
open PhaseFiveSevenEndpointCompatibility PhaseOneThreeEndpointCompatibility
open PhaseSevenAnnotatedTerminalPrefix PhaseNineElevenCarryAnnotatedPredecessor
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open ClosingTenSameZeroOrigin PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenNineEndpointCompatibility

def PhaseNineTargetEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 9).take k,exitCarry ((Q 9).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop k).reverse 1)

def phaseSevenRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1

def phaseSevenRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseSevenRowImage row) 1

def phaseSevenRowInitialPad (row : EndpointRow) : Nat :=
  7+exitCarry (phaseSevenRowImage row).reverse row.2.2

def phaseSevenRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseSevenRowImage row) row.2.2 (phaseSevenRowInitialPad row)

abbrev PhaseSevenNineEndpointCompatible (seven nine : EndpointRow) : Prop :=
  (phaseSevenRowPad seven+phaseSevenRowInlet seven<seven.2.2 → nine.2.1=0) ∧
  (seven.2.2+10≤phaseSevenRowPad seven+phaseSevenRowInlet seven → nine.2.1=1)

def phaseSevenNineEndpointPossible (seven nine : EndpointRow) : Bool :=
  decide (PhaseSevenNineEndpointCompatible seven nine)

structure PhaseSevenNineEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(phaseSevenExtension Q).length
  image_length : k≤(Q 8).length
  target_length : k≤(Q 9).length
  extension_word : Q 7++[4]=8::phaseSevenExtension Q
  image_alignment :
    Q 8=N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0
  target_image_alignment :
    Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1
  image_prefix :
    phaseSevenRowImage (PhaseSevenExtendedEndpoint Q k)=(Q 8).take k
  image_endpoint :
    (PhaseSevenExtendedEndpoint Q k).2.2=exitCarry ((Q 8).drop k).reverse 0
  target_image_endpoint :
    (PhaseNineTargetEndpoint Q k).2.2=exitCarry ((Q 10).drop k).reverse 1
  initial_pad :
    phaseSevenRowInitialPad (PhaseSevenExtendedEndpoint Q k)=
      7+exitCarry (Q 8).reverse 0
  complete_residual :
    paddedScan ((Q 8).drop k)
      (phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)) 0
      (phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)) 8=(Q 9).drop k++[16]
  whole_target_state : Terminal16State (Q 9) 8
  residual_state :
    (PhaseSevenExtendedEndpoint Q k).2.2≤
        phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
          phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k) →
      Terminal16State ((Q 9).drop k)
        (phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
          phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)-
          (PhaseSevenExtendedEndpoint Q k).2.2)
  compatible :
    PhaseSevenNineEndpointCompatible
      (PhaseSevenExtendedEndpoint Q k) (PhaseNineTargetEndpoint Q k)
  possible :
    phaseSevenNineEndpointPossible
      (PhaseSevenExtendedEndpoint Q k) (PhaseNineTargetEndpoint Q k)=true
  zero_cut :
    k=0 →
      (PhaseSevenExtendedEndpoint Q k).2.1=1 ∧
      phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)=1 ∧
      phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)=
        7+(PhaseSevenExtendedEndpoint Q k).2.2 ∧
      (PhaseNineTargetEndpoint Q k).2.1=1
  full_cut :
    k=(phaseSevenExtension Q).length →
      (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧
      (PhaseSevenExtendedEndpoint Q k).2.2=0 ∧
      (PhaseNineTargetEndpoint Q k).2.1=1 ∧
      (PhaseNineTargetEndpoint Q k).2.2=1 ∧
      phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
        phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)=8

theorem phase7_phase9_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n)
    (hk : k≤(phaseSevenExtension Q).length) :
    PhaseSevenNinePredecessorPrefix Q B n ∧ PhaseSevenNineEndpointData Q k := by
  have hNineData := hParent.1
  rcases hNineData with
    ⟨hEarlier,hQ8,hQ9,hPrefix8,hRow10,h9f,h9r,hMap8,hMap10,
      hTerminal9,hWhole9,hLength98,hLength109,hLength119,hTake9,
      hMember9,hKeep9⟩
  rcases hParent.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hExtension : phaseSevenExtension Q=V := by
    simpa only [phaseSevenExtension,h7,List.tail_cons] using hVword.symm
  have hExtensionWord : Q 7++[4]=8::phaseSevenExtension Q := by
    simp only [phaseSevenExtension,h7,List.tail_cons,List.cons_append]
  have hAlignment :
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0 := by
    simpa only [hExtension] using hRow8
  have hkImage : k≤(Q 8).length := by
    rw [hLength8,←hExtension]
    exact hk
  have hkNine : k≤(Q 9).length := by
    rw [hLength9V,←hExtension]
    exact hk
  have hPrefix :
      phaseSevenRowImage (PhaseSevenExtendedEndpoint Q k)=(Q 8).take k := by
    rw [hAlignment]
    simpa only [phaseSevenRowImage,PhaseSevenExtendedEndpoint] using
      (aligned_take_same_suffix_port (phaseSevenExtension Q) 0 0 k hk)
  have hImagePort :
      (PhaseSevenExtendedEndpoint Q k).2.2=exitCarry ((Q 8).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0).drop k).reverse 0=
      exitCarry ((Q 8).drop k).reverse 0
    rw [hAlignment]
  have hTargetImagePort :
      (PhaseNineTargetEndpoint Q k).2.2=exitCarry ((Q 10).drop k).reverse 1 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop k).reverse 1=
      exitCarry ((Q 10).drop k).reverse 1
    rw [hRow10]
  have hGlobalReverse :
      exitCarry (Q 8).reverse 0=
        exitCarry ((Q 8).take k).reverse (exitCarry ((Q 8).drop k).reverse 0) := by
    calc
      exitCarry (Q 8).reverse 0=
          exitCarry (((Q 8).take k++(Q 8).drop k).reverse) 0 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 8).take k).reverse (exitCarry ((Q 8).drop k).reverse 0) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseSevenRowInitialPad (PhaseSevenExtendedEndpoint Q k)=
        7+exitCarry (Q 8).reverse 0 := by
    rw [phaseSevenRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 7+a) hGlobalReverse.symm
  have hInlet :
      phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)=exitCarry ((Q 8).take k) 1 := by
    rw [phaseSevenRowInlet,hPrefix]
  have hPad :
      phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)=
        prefixSeamPad ((Q 8).take k) (exitCarry ((Q 8).drop k).reverse 0)
          (7+exitCarry (Q 8).reverse 0) := by
    rw [phaseSevenRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop : (Q 9++[16]).drop k=(Q 9).drop k++[16] :=
    List.drop_append_of_le_length hkNine
  have hCut0 := padded_scan_append_drop
    ((Q 8).take k) ((Q 8).drop k) 1 0 (7+exitCarry (Q 8).reverse 0) 8
  have hCut :
      (Q 9).drop k++[16]=
        paddedScan ((Q 8).drop k) (exitCarry ((Q 8).take k) 1) 0
          (prefixSeamPad ((Q 8).take k) (exitCarry ((Q 8).drop k).reverse 0)
            (7+exitCarry (Q 8).reverse 0)) 8 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hMap8,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 8).drop k)
        (phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)) 0
        (phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)) 8=(Q 9).drop k++[16] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseSevenRowImage (PhaseSevenExtendedEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hQ8 x
    have hm : x∈(Q 8).take k++(Q 8).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 8).drop k) := by
    intro x hx
    apply hQ8 x
    have hm : x∈(Q 8).take k++(Q 8).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hTarget : bounded ((Q 9).drop k) := by
    intro x hx
    apply hQ9 x
    have hm : x∈(Q 9).take k++(Q 9).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)≤1 :=
    exit_bound (phaseSevenRowImage (PhaseSevenExtendedEndpoint Q k)) 1 (by decide) hG
  have hConstraints := padded_terminal_eight_endpoint_constraints
    ((Q 8).drop k) ((Q 9).drop k)
    (phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k))
    (phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)) hH hTarget hi hMap
  have hWholeConstraints := padded_terminal_eight_endpoint_constraints
    (Q 8) (Q 9) 1 (7+exitCarry (Q 8).reverse 0)
    hQ8 hQ9 (by decide) hMap8
  have hWholeNonnegative :
      exitCarry (Q 8).reverse 0≤(7+exitCarry (Q 8).reverse 0)+1 := by omega
  have hWholeBalance :
      (7+exitCarry (Q 8).reverse 0)+1-exitCarry (Q 8).reverse 0=8 := by omega
  have hWholeState : Terminal16State (Q 9) 8 := by
    simpa only [hWholeBalance] using hWholeConstraints.2.2 hWholeNonnegative
  have hCompatible :
      PhaseSevenNineEndpointCompatible
        (PhaseSevenExtendedEndpoint Q k) (PhaseNineTargetEndpoint Q k) := by
    constructor
    · intro hSmall
      change exitCarry ((Q 9).drop k).reverse 1=0
      apply hConstraints.1
      simpa only [hImagePort] using hSmall
    · intro hLarge
      change exitCarry ((Q 9).drop k).reverse 1=1
      apply hConstraints.2.1
      simpa only [hImagePort] using hLarge
  have hState :
      (PhaseSevenExtendedEndpoint Q k).2.2≤
          phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
            phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k) →
        Terminal16State ((Q 9).drop k)
          (phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
            phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)-
            (PhaseSevenExtendedEndpoint Q k).2.2) := by
    intro hNonnegative
    have hState0 := hConstraints.2.2 (by simpa only [hImagePort] using hNonnegative)
    simpa only [hImagePort] using hState0
  have hPossible :
      phaseSevenNineEndpointPossible
        (PhaseSevenExtendedEndpoint Q k) (PhaseNineTargetEndpoint Q k)=true :=
    decide_eq_true hCompatible
  have hZero :
      k=0 →
        (PhaseSevenExtendedEndpoint Q k).2.1=1 ∧
        phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)=1 ∧
        phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)=
          7+(PhaseSevenExtendedEndpoint Q k).2.2 ∧
        (PhaseNineTargetEndpoint Q k).2.1=1 := by
    intro hK
    refine ⟨?_,?_,?_,?_⟩
    · change exitCarry ((phaseSevenExtension Q).drop k).reverse 0=1
      rw [hK,List.drop_zero,hExtension]
      exact hVr
    · rw [hInlet]
      simp only [hK,List.take_zero,exitCarry]
    · calc
        phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)=7+exitCarry (Q 8).reverse 0 := by
          rw [hPad]
          simp only [hK,List.take_zero,prefixSeamPad]
        _=7+(PhaseSevenExtendedEndpoint Q k).2.2 := by
          rw [hImagePort,hK,List.drop_zero]
    · change exitCarry ((Q 9).drop k).reverse 1=1
      rw [hK,List.drop_zero]
      exact h9r
  have hFull :
      k=(phaseSevenExtension Q).length →
        (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧
        (PhaseSevenExtendedEndpoint Q k).2.2=0 ∧
        (PhaseNineTargetEndpoint Q k).2.1=1 ∧
        (PhaseNineTargetEndpoint Q k).2.2=1 ∧
        phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)+
          phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)=8 := by
    intro hK
    have hKImage : k=(Q 8).length := by
      rw [hLength8,←hExtension]
      exact hK
    have hKNine : k=(Q 9).length := by
      rw [hLength9V,←hExtension]
      exact hK
    have hSevenPorts :
        (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧
        (PhaseSevenExtendedEndpoint Q k).2.2=0 := by
      simpa only [PhaseSevenExtendedEndpoint,hK] using
        complete_cut_endpoint_inlets (phaseSevenExtension Q) 0 0 0
    have hNinePorts :
        (PhaseNineTargetEndpoint Q k).2.1=1 ∧
        (PhaseNineTargetEndpoint Q k).2.2=1 := by
      simpa only [PhaseNineTargetEndpoint,hKNine] using
        complete_cut_endpoint_inlets (Q 9) 1 1 1
    have hEmptyImage : (Q 8).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 8))
    have hEmptyTarget : (Q 9).drop k=[] := by
      simpa only [hKNine] using (List.drop_length (l:=Q 9))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [8+phaseSevenRowInlet (PhaseSevenExtendedEndpoint Q k)+
      phaseSevenRowPad (PhaseSevenExtendedEndpoint Q k)]=[16] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    exact ⟨hSevenPorts.1,hSevenPorts.2,hNinePorts.1,hNinePorts.2,by omega⟩
  exact ⟨hParent,
    { source_length := hk
      image_length := hkImage
      target_length := hkNine
      extension_word := hExtensionWord
      image_alignment := hAlignment
      target_image_alignment := hRow10
      image_prefix := hPrefix
      image_endpoint := hImagePort
      target_image_endpoint := hTargetImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      whole_target_state := hWholeState
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      zero_cut := hZero
      full_cut := hFull }⟩

theorem closing_phase7_phase9_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(phaseSevenExtension Q).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseSevenNineEndpointData Q k := by
  exact ⟨hWhole,
    (phase7_phase9_endpoint_compatibility Q B n k hWhole.1.1.1.1.1 hk).2⟩

theorem closing_phase7_phase9_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      PhaseSevenAnnotatedTerminalPrefixState Q B n ∧
      PhaseNineElevenCarryAnnotatedPrefix Q B n ∧
      PhaseSevenNineEndpointData Q n ∧
      PhaseSevenExtendedEndpoint Q n∈phase7AnnotatedFilteredRows ((Q 9).take n) ∧
      PhaseNineTargetEndpoint Q n∈invWithPorts ((Q 11).take n) [] 1 1 6 := by
  have hParent : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  have hSeven := phase7_parent_annotated_terminal_prefix Q B n hParent
  have hNine := phase9_phase11_carry_annotated_prefix Q B n hParent.1
  rcases hSeven.2.2 with
    ⟨U,V,a,A,hVword,h7,h6,hV,hVf,hVr,hRow8,hMapV,hStateV,
      hnV,hTakeV,hMember,hKeep,hFiltered,hBoundary⟩
  have hExtension : phaseSevenExtension Q=V := by
    simpa only [phaseSevenExtension,h7,List.tail_cons] using hVword.symm
  have hSize : n≤(phaseSevenExtension Q).length := by
    simpa only [hExtension] using hnV
  have hData := (phase7_phase9_endpoint_compatibility Q B n n hParent hSize).2
  have hCanonicalSeven :
      PhaseSevenExtendedEndpoint Q n∈phase7AnnotatedFilteredRows ((Q 9).take n) := by
    simpa only [PhaseSevenExtendedEndpoint,hExtension] using hFiltered
  have hNineData := hNine
  rcases hNineData with
    ⟨hNineParent,hImage,hSize9,hSize11,hSourceSplit,hImageSplit,hMap10,
      hBound,hState,hCarry,hMemberNine,hKeepNine⟩
  have hCanonicalNine :
      PhaseNineTargetEndpoint Q n∈invWithPorts ((Q 11).take n) [] 1 1 6 := by
    simpa only [PhaseNineTargetEndpoint] using hMemberNine
  exact ⟨hWhole,hSeven,hNine,hData,hCanonicalSeven,hCanonicalNine⟩

#print axioms UniformCapLeftTailDynamics.PhaseSevenNineEndpointCompatibility.phase7_phase9_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineEndpointCompatibility.closing_phase7_phase9_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineEndpointCompatibility.closing_phase7_phase9_annotated_endpoint_compatibility
end PhaseSevenNineEndpointCompatibility
end UniformCapLeftTailDynamics
