import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenAnnotatedTerminalPrefix

/-! Adjacent Q5/Q7 endpoint constraints for the SAME complete phase6 map.
The saved phase7 row describes V=U++[4], while Q7=8::U. A positive
common cut therefore uses the last retained V cell before its source
endpoint. The complete residual and the original source/image ports
are retained. At cut zero the pair condition is conservative.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseFiveSevenSameWordPredecessor PhaseSevenNineSameWordPredecessor
open PhaseThreeFiveSameWordPredecessor PhaseThreeFiveEndpointCompatibility
open EarlyOddCarryAnnotatedPredecessors CarryAnnotatedPrefixInverse
open PhaseSevenAnnotatedTerminalPrefix
open ClosingOpeningSameWordPredecessor ClosingTenSameZeroOrigin
open PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiveSevenEndpointCompatibility

theorem take_last_drop_reverse_step
    (X : List Nat) (m h : Nat) (hm : m<X.length) :
    exitCarry (X.drop m).reverse h=
      ((X.take (m+1)).getLastD 0+exitCarry (X.drop (m+1)).reverse h)/10 := by
  calc
    exitCarry (X.drop m).reverse h=
        exitCarry (X[m]::X.drop (m+1)).reverse h :=
      congrArg (fun T : List Nat => exitCarry T.reverse h)
        (List.drop_eq_getElem_cons hm)
    _=((X.take (m+1)).getLastD 0+exitCarry (X.drop (m+1)).reverse h)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,
        List.take_succ_eq_append_getElem hm,List.getLastD_concat]

theorem leading_eight_trailing_four_residual
    (U : List Nat) (k : Nat) (hPositive : 0<k) (hk : k≤(U++[4]).length) :
    (U++[4]).drop (k-1)=(8::U).drop k++[4] ∧
      exitCarry ((8::U).drop k).reverse 0=
        (((U++[4]).take k).getLastD 0+
          exitCarry ((U++[4]).drop k).reverse 0)/10 := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : m≤U.length := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hk
      omega
    have hmStrict : m<(U++[4]).length := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have hDrop : (U++[4]).drop m=U.drop m++[4] :=
      List.drop_append_of_le_length hm
    have hReverse : exitCarry ((U++[4]).drop m).reverse 0=
        exitCarry (U.drop m).reverse 0 := by
      simp only [hDrop,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    constructor
    · change (U++[4]).drop m=U.drop m++[4]
      exact hDrop
    · change exitCarry (U.drop m).reverse 0=
        (((U++[4]).take (m+1)).getLastD 0+
          exitCarry ((U++[4]).drop (m+1)).reverse 0)/10
      exact hReverse.symm.trans (take_last_drop_reverse_step (U++[4]) m 0 hmStrict)

def phaseSevenExtension (Q : Nat → List Nat) : List Nat :=
  (Q 7).tail++[4]

def PhaseSevenExtendedEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((phaseSevenExtension Q).take k,
    exitCarry ((phaseSevenExtension Q).drop k).reverse 0,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned
        (phaseSevenExtension Q) 0 0).drop k).reverse 0)

def phaseSevenShiftedSourceEndpoint (row : EndpointRow) : Nat :=
  (row.1.getLastD 0+row.2.1)/10

abbrev PhaseFiveSevenEndpointCompatible (five seven : EndpointRow) : Prop :=
  seven.1≠[] →
    (phaseThreeRowPad five+phaseThreeRowInlet five<five.2.2 →
      phaseSevenShiftedSourceEndpoint seven=0) ∧
    (five.2.2+10≤phaseThreeRowPad five+phaseThreeRowInlet five →
      phaseSevenShiftedSourceEndpoint seven=1)

def phaseFiveSevenEndpointPossible (five seven : EndpointRow) : Bool :=
  decide (PhaseFiveSevenEndpointCompatible five seven)

structure PhaseFiveSevenEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 5).length
  physical_target_length : k≤(Q 7).length
  extended_target_length : k≤(phaseSevenExtension Q).length
  extension_word : Q 7++[4]=8::phaseSevenExtension Q
  image_alignment : Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1
  extended_image_alignment :
    Q 8=N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0
  image_prefix :
    phaseThreeRowImage (PhaseFiveTargetEndpoint Q k)=(Q 6).take k
  image_endpoint :
    (PhaseFiveTargetEndpoint Q k).2.2=exitCarry ((Q 6).drop k).reverse 0
  target_image_endpoint :
    (PhaseSevenExtendedEndpoint Q k).2.2=exitCarry ((Q 8).drop k).reverse 0
  initial_pad :
    phaseThreeRowInitialPad (PhaseFiveTargetEndpoint Q k)=
      1+exitCarry (Q 6).reverse 0
  complete_residual :
    paddedScan ((Q 6).drop k)
      (phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)) 0
      (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)) 2=(Q 7).drop k++[4]
  extension_drop :
    0<k → (phaseSevenExtension Q).drop (k-1)=(Q 7).drop k++[4]
  shifted_target_carry :
    0<k → exitCarry ((Q 7).drop k).reverse 0=
      phaseSevenShiftedSourceEndpoint (PhaseSevenExtendedEndpoint Q k)
  residual_state :
    (PhaseFiveTargetEndpoint Q k).2.2≤
        phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k) →
      Terminal16State ((Q 7).drop k++[4,10])
        (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)-
          (PhaseFiveTargetEndpoint Q k).2.2)
  compatible :
    PhaseFiveSevenEndpointCompatible (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
  possible :
    phaseFiveSevenEndpointPossible (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)=true
  full_cut :
    k=(Q 5).length →
      (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 ∧
      (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧ (PhaseSevenExtendedEndpoint Q k).2.2=0 ∧
      (PhaseSevenExtendedEndpoint Q k).1.getLastD 0=4 ∧
      phaseSevenShiftedSourceEndpoint (PhaseSevenExtendedEndpoint Q k)=0 ∧
      phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)=2

theorem phase5_phase7_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseFiveSevenPredecessorPrefix Q B n)
    (hk : k≤(Q 5).length) :
    PhaseFiveSevenPredecessorPrefix Q B n ∧ PhaseFiveSevenEndpointData Q k := by
  rcases hParent.2 with
    ⟨U5,V5,a5,A5,b,C,hV5,h7Five,h6Five,h5,h8Five,hQ5,hC,hCne,
      hAlign,h5f,h5r,hRows,hCf,hAlignC,hMap5,hResidual5,hTerminalV5,
      hLength56,hLength67,hTake5,hMember5⟩
  rcases hParent.1.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hExtension : phaseSevenExtension Q=V := by
    simpa only [phaseSevenExtension,h7,List.tail_cons] using hVword.symm
  have hExtensionWord : Q 7++[4]=8::phaseSevenExtension Q := by
    simp only [phaseSevenExtension,h7,List.tail_cons,List.cons_append]
  have hExtendedAlignment :
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0 := by
    simpa only [hExtension] using hRow8
  have hLength5Seven : (Q 5).length=(Q 7).length := hLength56.trans hLength67
  have hLength5V : (Q 5).length=V.length := hLength5Seven.trans hLength7V
  have hkSeven : k≤(Q 7).length := by
    rw [←hLength5Seven]
    exact hk
  have hkImage : k≤(Q 6).length := by
    rw [←hLength56]
    exact hk
  have hkExtended : k≤(phaseSevenExtension Q).length := by
    rw [hExtension,←hLength5V]
    exact hk
  have hPrefix :
      phaseThreeRowImage (PhaseFiveTargetEndpoint Q k)=(Q 6).take k := by
    rw [hAlign]
    simpa only [phaseThreeRowImage,PhaseFiveTargetEndpoint] using
      (aligned_take_same_suffix_port (Q 5) 1 1 k hk)
  have hImagePort :
      (PhaseFiveTargetEndpoint Q k).2.2=exitCarry ((Q 6).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0=
      exitCarry ((Q 6).drop k).reverse 0
    rw [hAlign]
  have hTargetImagePort :
      (PhaseSevenExtendedEndpoint Q k).2.2=exitCarry ((Q 8).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0).drop k).reverse 0=
      exitCarry ((Q 8).drop k).reverse 0
    rw [hExtendedAlignment]
  have hGlobalReverse :
      exitCarry (Q 6).reverse 0=
        exitCarry ((Q 6).take k).reverse (exitCarry ((Q 6).drop k).reverse 0) := by
    calc
      exitCarry (Q 6).reverse 0=
          exitCarry (((Q 6).take k++(Q 6).drop k).reverse) 0 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 6).take k).reverse (exitCarry ((Q 6).drop k).reverse 0) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseThreeRowInitialPad (PhaseFiveTargetEndpoint Q k)=
        1+exitCarry (Q 6).reverse 0 := by
    rw [phaseThreeRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 1+a) hGlobalReverse.symm
  have hInlet :
      phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)=exitCarry ((Q 6).take k) 0 := by
    rw [phaseThreeRowInlet,hPrefix]
  have hPad :
      phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)=
        prefixSeamPad ((Q 6).take k) (exitCarry ((Q 6).drop k).reverse 0)
          (1+exitCarry (Q 6).reverse 0) := by
    rw [phaseThreeRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop : (Q 7++[4]).drop k=(Q 7).drop k++[4] :=
    List.drop_append_of_le_length hkSeven
  have hCut0 := padded_scan_append_drop
    ((Q 6).take k) ((Q 6).drop k) 0 0 (1+exitCarry (Q 6).reverse 0) 2
  have hCut :
      (Q 7).drop k++[4]=
        paddedScan ((Q 6).drop k) (exitCarry ((Q 6).take k) 0) 0
          (prefixSeamPad ((Q 6).take k) (exitCarry ((Q 6).drop k).reverse 0)
            (1+exitCarry (Q 6).reverse 0)) 2 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hMap6,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 6).drop k)
        (phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)) 0
        (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)) 2=(Q 7).drop k++[4] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseThreeRowImage (PhaseFiveTargetEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hQ6 x
    have hm : x∈(Q 6).take k++(Q 6).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 6).drop k) := by
    intro x hx
    apply hQ6 x
    have hm : x∈(Q 6).take k++(Q 6).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hTarget : bounded ((Q 7).drop k++[4]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · apply hQ7 x
      have hm : x∈(Q 7).take k++(Q 7).drop k := List.mem_append.mpr (Or.inr hx)
      simpa only [List.take_append_drop] using hm
    · have hxFour : x=4 := List.mem_singleton.mp hx
      simpa only [hxFour] using (show (4 : Nat)≤18 by decide)
  have hi : phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)≤1 :=
    exit_bound (phaseThreeRowImage (PhaseFiveTargetEndpoint Q k)) 0 (by decide) hG
  have hAppendReverse :
      exitCarry ((Q 7).drop k++[4]).reverse 1=exitCarry ((Q 7).drop k).reverse 0 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hShift :
      0<k →
        (phaseSevenExtension Q).drop (k-1)=(Q 7).drop k++[4] ∧
        exitCarry ((Q 7).drop k).reverse 0=
          phaseSevenShiftedSourceEndpoint (PhaseSevenExtendedEndpoint Q k) := by
    intro hPositive
    have hKV : k≤(U++[4]).length := by
      simpa only [hExtension,hVword] using hkExtended
    simpa only [phaseSevenShiftedSourceEndpoint,PhaseSevenExtendedEndpoint,
      hExtension,hVword,h7] using
      (leading_eight_trailing_four_residual U k hPositive hKV)
  have hConstraints := padded_seam_endpoint_constraints
    ((Q 6).drop k) ((Q 7).drop k++[4])
    (phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k))
    (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)) hH hTarget hi hMap
  have hCompatible :
      PhaseFiveSevenEndpointCompatible (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k) := by
    intro hNonempty
    have hPositive : 0<k := by
      cases k with
      | zero =>
        exact False.elim (hNonempty rfl)
      | succ m => omega
    have hCarry := (hShift hPositive).2
    constructor
    · intro hSmall
      have hZero := hConstraints.1 (by simpa only [hImagePort] using hSmall)
      exact hCarry.symm.trans (hAppendReverse.symm.trans hZero)
    · intro hLarge
      have hOne := hConstraints.2 (by simpa only [hImagePort] using hLarge)
      exact hCarry.symm.trans (hAppendReverse.symm.trans hOne)
  have hState :
      (PhaseFiveTargetEndpoint Q k).2.2≤
          phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k) →
        Terminal16State ((Q 7).drop k++[4,10])
          (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)-
            (PhaseFiveTargetEndpoint Q k).2.2) := by
    intro hNonnegative
    let state := phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+
      phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)-(PhaseFiveTargetEndpoint Q k).2.2
    have hBase :
        phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)=
          state+exitCarry ((Q 6).drop k).reverse 0 := by
      dsimp [state]
      rw [←hImagePort]
      omega
    have ht := padded_terminal16_state ((Q 6).drop k) ((Q 7).drop k++[4])
      (phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)) 0
      (phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)) 2 state hH hi
      (by decide) (by decide) hBase hMap.symm
    simpa only [Nat.add_zero,Nat.reduceAdd,List.append_assoc,
      List.cons_append,List.nil_append,state] using ht
  have hPossible :
      phaseFiveSevenEndpointPossible (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)=true := by
    change decide (PhaseFiveSevenEndpointCompatible
      (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k))=true
    exact decide_eq_true hCompatible
  have hFull :
      k=(Q 5).length →
        (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 ∧
        (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧ (PhaseSevenExtendedEndpoint Q k).2.2=0 ∧
        (PhaseSevenExtendedEndpoint Q k).1.getLastD 0=4 ∧
        phaseSevenShiftedSourceEndpoint (PhaseSevenExtendedEndpoint Q k)=0 ∧
        phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)=2 := by
    intro hK
    have hKImage : k=(Q 6).length := hK.trans hLength56
    have hKSeven : k=(Q 7).length := hK.trans hLength5Seven
    have hKExtended : k=(phaseSevenExtension Q).length := by
      simpa only [hExtension] using hK.trans hLength5V
    have hFivePorts :
        (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 := by
      simpa only [PhaseFiveTargetEndpoint,hK] using complete_cut_endpoint_inlets (Q 5) 1 1 0
    have hSevenPorts :
        (PhaseSevenExtendedEndpoint Q k).2.1=0 ∧ (PhaseSevenExtendedEndpoint Q k).2.2=0 := by
      simpa only [PhaseSevenExtendedEndpoint,hKExtended] using
        complete_cut_endpoint_inlets (phaseSevenExtension Q) 0 0 0
    have hLast : (PhaseSevenExtendedEndpoint Q k).1.getLastD 0=4 := by
      change ((phaseSevenExtension Q).take k).getLastD 0=4
      rw [hKExtended,List.take_length,hExtension,hVword,List.getLastD_concat]
    have hShiftZero : phaseSevenShiftedSourceEndpoint (PhaseSevenExtendedEndpoint Q k)=0 := by
      simp only [phaseSevenShiftedSourceEndpoint,hLast,hSevenPorts.1,
        Nat.add_zero,Nat.reduceDiv]
    have hEmptyImage : (Q 6).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 6))
    have hEmptyTarget : (Q 7).drop k=[] := by
      simpa only [hKSeven] using (List.drop_length (l:=Q 7))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [2+phaseThreeRowInlet (PhaseFiveTargetEndpoint Q k)+
      phaseThreeRowPad (PhaseFiveTargetEndpoint Q k)]=[4] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    exact ⟨hFivePorts.1,hFivePorts.2,hSevenPorts.1,hSevenPorts.2,
      hLast,hShiftZero,by omega⟩
  exact ⟨hParent,
    { source_length := hk
      physical_target_length := hkSeven
      extended_target_length := hkExtended
      extension_word := hExtensionWord
      image_alignment := hAlign
      extended_image_alignment := hExtendedAlignment
      image_prefix := hPrefix
      image_endpoint := hImagePort
      target_image_endpoint := hTargetImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      extension_drop := fun hPositive => (hShift hPositive).1
      shifted_target_carry := fun hPositive => (hShift hPositive).2
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      full_cut := hFull }⟩

theorem closing_phase5_phase7_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 5).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseFiveSevenEndpointData Q k := by
  exact ⟨hWhole,(phase5_phase7_endpoint_compatibility Q B n k hWhole.1.1.1.1 hk).2⟩

theorem closing_phase5_phase7_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hn : n≤(Q 5).length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFiveAnnotatedTerminalPrefix Q B n ∧
      PhaseSevenAnnotatedTerminalPrefixState Q B n ∧
      PhaseFiveSevenEndpointData Q n ∧
      PhaseSevenExtendedEndpoint Q n∈phase7AnnotatedFilteredRows ((Q 9).take n) := by
  have hParent := hWhole.1.1.1
  have hData := (phase5_phase7_endpoint_compatibility Q B n n hParent.1 hn).2
  have hFive := phase5_annotated_terminal_prefix Q B n hParent hn
  have hSeven := phase7_parent_annotated_terminal_prefix Q B n hParent.1.1
  rcases hSeven.2.2 with
    ⟨U,V,a,A,hVword,h7,h6,hV,hVf,hVr,hRow8,hMapV,hStateV,
      hnV,hTakeV,hMember,hKeep,hFiltered,hBoundary⟩
  have hExtension : phaseSevenExtension Q=V := by
    simpa only [phaseSevenExtension,h7,List.tail_cons] using hVword.symm
  have hCanonical :
      PhaseSevenExtendedEndpoint Q n∈phase7AnnotatedFilteredRows ((Q 9).take n) := by
    simpa only [PhaseSevenExtendedEndpoint,hExtension] using hFiltered
  exact ⟨hWhole,hFive,hSeven,hData,hCanonical⟩

#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenEndpointCompatibility.take_last_drop_reverse_step
#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenEndpointCompatibility.leading_eight_trailing_four_residual
#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenEndpointCompatibility.phase5_phase7_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenEndpointCompatibility.closing_phase5_phase7_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenEndpointCompatibility.closing_phase5_phase7_annotated_endpoint_compatibility
end PhaseFiveSevenEndpointCompatibility
end UniformCapLeftTailDynamics
