import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenCarryAnnotatedPredecessor

/-! Adjacent Q9/Q11 constraints from the SAME complete phase10 map.
The original parent n is independent of common cut k. The phase10
scan uses base6, reflected inlet1 and terminal4; the existing scalar
boundary theorem is reused literally. Source and image endpoints
remain distinct, including zero and complete-source cuts.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThreeFiveEndpointCompatibility
open PhaseNineElevenSameWordPredecessor PhaseNineElevenCarryAnnotatedPredecessor
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open ClosingTenSameZeroOrigin PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseNineElevenEndpointCompatibility

def PhaseNineSourceEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 9).take k,exitCarry ((Q 9).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop k).reverse 1)

def PhaseElevenTargetEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 11).take k,exitCarry ((Q 11).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop k).reverse 0)

def phaseNineRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 1 row.2.1

def phaseNineRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseNineRowImage row) 0

def phaseNineRowInitialPad (row : EndpointRow) : Nat :=
  6+exitCarry (phaseNineRowImage row).reverse row.2.2

def phaseNineRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseNineRowImage row) row.2.2 (phaseNineRowInitialPad row)

abbrev PhaseNineElevenEndpointCompatible (three five : EndpointRow) : Prop :=
  (phaseNineRowPad three+phaseNineRowInlet three<three.2.2 → five.2.1=0) ∧
  (three.2.2+10≤phaseNineRowPad three+phaseNineRowInlet three → five.2.1=1)

def phaseNineElevenEndpointPossible (three five : EndpointRow) : Bool :=
  decide (PhaseNineElevenEndpointCompatible three five)

structure PhaseNineElevenEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 9).length
  target_length : k≤(Q 11).length
  image_prefix :
    phaseNineRowImage (PhaseNineSourceEndpoint Q k)=(Q 10).take k
  image_endpoint :
    (PhaseNineSourceEndpoint Q k).2.2=exitCarry ((Q 10).drop k).reverse 1
  initial_pad :
    phaseNineRowInitialPad (PhaseNineSourceEndpoint Q k)=
      6+exitCarry (Q 10).reverse 1
  complete_residual :
    paddedScan ((Q 10).drop k)
      (phaseNineRowInlet (PhaseNineSourceEndpoint Q k)) 1
      (phaseNineRowPad (PhaseNineSourceEndpoint Q k)) 4=(Q 11).drop k++[10]
  residual_state :
    (PhaseNineSourceEndpoint Q k).2.2≤
        phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k) →
      Terminal16State ((Q 11).drop k++[10,13])
        (phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k)-
          (PhaseNineSourceEndpoint Q k).2.2)
  compatible :
    PhaseNineElevenEndpointCompatible (PhaseNineSourceEndpoint Q k) (PhaseElevenTargetEndpoint Q k)
  possible :
    phaseNineElevenEndpointPossible (PhaseNineSourceEndpoint Q k) (PhaseElevenTargetEndpoint Q k)=true
  full_cut :
    k=(Q 9).length →
      (PhaseNineSourceEndpoint Q k).2.1=1 ∧ (PhaseNineSourceEndpoint Q k).2.2=1 ∧
      (PhaseElevenTargetEndpoint Q k).2.1=1 ∧ (PhaseElevenTargetEndpoint Q k).2.2=0 ∧
      phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k)=6

theorem phase9_phase11_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseNineElevenPredecessorPrefix Q B n)
    (hk : k≤(Q 9).length) :
    PhaseNineElevenPredecessorPrefix Q B n ∧ PhaseNineElevenEndpointData Q k := by
  have hData := hParent
  rcases hData with
    ⟨hEarlier,hQ8,hQ9,hPrefix8,hRow10,hForward,hReverse,hMap8,hMap10,
      hTerminal,hWholeMap,hLength9,hLength10,hLength11,hTakeLength,
      hOldMember,hOldKeep⟩
  have hQ10 : bounded (Q 10) := hEarlier.1.2.1
  have hQ11 : bounded (Q 11) := hEarlier.1.2.2.1
  have hPhase10 : paddedScan (Q 10) 0 1
      (6+exitCarry (Q 10).reverse 1) 4=Q 11++[10] := by
    simpa only [←hRow10] using hMap10
  have hkEleven : k≤(Q 11).length := by
    rw [hLength11]
    exact hk
  have hkImage : k≤(Q 10).length := by
    rw [hLength10]
    exact hk
  have hPrefix :
      phaseNineRowImage (PhaseNineSourceEndpoint Q k)=(Q 10).take k := by
    rw [hRow10]
    simpa only [phaseNineRowImage,PhaseNineSourceEndpoint] using
      (aligned_take_same_suffix_port (Q 9) 1 1 k hk)
  have hImagePort :
      (PhaseNineSourceEndpoint Q k).2.2=exitCarry ((Q 10).drop k).reverse 1 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop k).reverse 1=
      exitCarry ((Q 10).drop k).reverse 1
    rw [hRow10]
  have hGlobalReverse :
      exitCarry (Q 10).reverse 1=
        exitCarry ((Q 10).take k).reverse (exitCarry ((Q 10).drop k).reverse 1) := by
    calc
      exitCarry (Q 10).reverse 1=
          exitCarry (((Q 10).take k++(Q 10).drop k).reverse) 1 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 10).take k).reverse (exitCarry ((Q 10).drop k).reverse 1) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseNineRowInitialPad (PhaseNineSourceEndpoint Q k)=
        6+exitCarry (Q 10).reverse 1 := by
    rw [phaseNineRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 6+a) hGlobalReverse.symm
  have hInlet :
      phaseNineRowInlet (PhaseNineSourceEndpoint Q k)=exitCarry ((Q 10).take k) 0 := by
    rw [phaseNineRowInlet,hPrefix]
  have hPad :
      phaseNineRowPad (PhaseNineSourceEndpoint Q k)=
        prefixSeamPad ((Q 10).take k) (exitCarry ((Q 10).drop k).reverse 1)
          (6+exitCarry (Q 10).reverse 1) := by
    rw [phaseNineRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop :
      (Q 11++[10]).drop k=(Q 11).drop k++[10] :=
    List.drop_append_of_le_length hkEleven
  have hCut0 := padded_scan_append_drop
    ((Q 10).take k) ((Q 10).drop k) 0 1 (6+exitCarry (Q 10).reverse 1) 4
  have hCut :
      (Q 11).drop k++[10]=
        paddedScan ((Q 10).drop k) (exitCarry ((Q 10).take k) 0) 1
          (prefixSeamPad ((Q 10).take k) (exitCarry ((Q 10).drop k).reverse 1)
            (6+exitCarry (Q 10).reverse 1)) 4 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hPhase10,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 10).drop k)
        (phaseNineRowInlet (PhaseNineSourceEndpoint Q k)) 1
        (phaseNineRowPad (PhaseNineSourceEndpoint Q k)) 4=(Q 11).drop k++[10] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseNineRowImage (PhaseNineSourceEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hQ10 x
    have hm : x∈(Q 10).take k++(Q 10).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 10).drop k) := by
    intro x hx
    apply hQ10 x
    have hm : x∈(Q 10).take k++(Q 10).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hU : bounded ((Q 11).drop k) := by
    intro x hx
    apply hQ11 x
    have hm : x∈(Q 11).take k++(Q 11).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : phaseNineRowInlet (PhaseNineSourceEndpoint Q k)≤1 :=
    exit_bound (phaseNineRowImage (PhaseNineSourceEndpoint Q k)) 0 (by decide) hG
  have hConstraints := padded_reflected_one_endpoint_constraints
    ((Q 10).drop k) ((Q 11).drop k)
    (phaseNineRowInlet (PhaseNineSourceEndpoint Q k))
    (phaseNineRowPad (PhaseNineSourceEndpoint Q k)) hH hU hi hMap
  have hCompatible :
      PhaseNineElevenEndpointCompatible (PhaseNineSourceEndpoint Q k) (PhaseElevenTargetEndpoint Q k) := by
    constructor
    · intro hSmall
      change exitCarry ((Q 11).drop k).reverse 1=0
      apply hConstraints.1
      simpa only [hImagePort] using hSmall
    · intro hLarge
      change exitCarry ((Q 11).drop k).reverse 1=1
      apply hConstraints.2.1
      simpa only [hImagePort] using hLarge
  have hState :
      (PhaseNineSourceEndpoint Q k).2.2≤
          phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k) →
        Terminal16State ((Q 11).drop k++[10,13])
          (phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k)-
            (PhaseNineSourceEndpoint Q k).2.2) := by
    intro hNonnegative
    have ht := hConstraints.2.2 (by simpa only [hImagePort] using hNonnegative)
    simpa only [hImagePort] using ht
  have hPossible :
      phaseNineElevenEndpointPossible (PhaseNineSourceEndpoint Q k) (PhaseElevenTargetEndpoint Q k)=true := by
    change decide (PhaseNineElevenEndpointCompatible
      (PhaseNineSourceEndpoint Q k) (PhaseElevenTargetEndpoint Q k))=true
    exact decide_eq_true hCompatible
  have hFull :
      k=(Q 9).length →
        (PhaseNineSourceEndpoint Q k).2.1=1 ∧ (PhaseNineSourceEndpoint Q k).2.2=1 ∧
        (PhaseElevenTargetEndpoint Q k).2.1=1 ∧ (PhaseElevenTargetEndpoint Q k).2.2=0 ∧
        phaseNineRowPad (PhaseNineSourceEndpoint Q k)+phaseNineRowInlet (PhaseNineSourceEndpoint Q k)=6 := by
    intro hK
    have hKEleven : k=(Q 11).length := hK.trans hLength11.symm
    have hKImage : k=(Q 10).length := hK.trans hLength10.symm
    have hNinePorts :
        (PhaseNineSourceEndpoint Q k).2.1=1 ∧ (PhaseNineSourceEndpoint Q k).2.2=1 := by
      simpa only [PhaseNineSourceEndpoint,hK] using complete_cut_endpoint_inlets (Q 9) 1 1 1
    have hElevenPorts :
        (PhaseElevenTargetEndpoint Q k).2.1=1 ∧ (PhaseElevenTargetEndpoint Q k).2.2=0 := by
      simpa only [PhaseElevenTargetEndpoint,hKEleven] using complete_cut_endpoint_inlets (Q 11) 1 1 0
    have hEmptyImage : (Q 10).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 10))
    have hEmptyTarget : (Q 11).drop k=[] := by
      simpa only [hKEleven] using (List.drop_length (l:=Q 11))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [4+phaseNineRowInlet (PhaseNineSourceEndpoint Q k)+
      phaseNineRowPad (PhaseNineSourceEndpoint Q k)]=[10] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    exact ⟨hNinePorts.1,hNinePorts.2,hElevenPorts.1,hElevenPorts.2,by omega⟩
  exact ⟨hParent,
    { source_length := hk
      target_length := hkEleven
      image_prefix := hPrefix
      image_endpoint := hImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      full_cut := hFull }⟩

theorem closing_phase9_phase11_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 9).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseNineElevenEndpointData Q k := by
  exact ⟨hWhole,(phase9_phase11_endpoint_compatibility Q B n k hWhole.1.1.1.1.1.1 hk).2⟩

theorem closing_phase9_phase11_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      PhaseNineElevenCarryAnnotatedPrefix Q B n ∧
      PhaseNineElevenEndpointData Q n ∧
      PhaseNineSourceEndpoint Q n∈invWithPorts ((Q 11).take n) [] 1 1 6 := by
  have hParent : PhaseNineElevenPredecessorPrefix Q B n := hWhole.1.1.1.1.1.1
  have hNine := phase9_phase11_carry_annotated_prefix Q B n hParent
  have hNineData := hNine
  rcases hNineData with
    ⟨hNineParent,hImage,hSize9,hSize11,hSourceSplit,hImageSplit,hMap10,
      hBound,hState,hCarry,hMemberNine,hKeepNine⟩
  have hData := (phase9_phase11_endpoint_compatibility Q B n n hParent hSize9).2
  have hCanonical :
      PhaseNineSourceEndpoint Q n∈invWithPorts ((Q 11).take n) [] 1 1 6 := by
    simpa only [PhaseNineSourceEndpoint] using hMemberNine
  exact ⟨hWhole,hNine,hData,hCanonical⟩

#print axioms phase9_phase11_endpoint_compatibility
#print axioms closing_phase9_phase11_endpoint_compatibility
#print axioms closing_phase9_phase11_annotated_endpoint_compatibility
end PhaseNineElevenEndpointCompatibility
end UniformCapLeftTailDynamics
