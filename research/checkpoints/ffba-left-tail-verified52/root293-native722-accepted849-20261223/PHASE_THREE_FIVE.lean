import P196.UniformCapLeftTailDynamics.RootEightClosingOriginalOneEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightEarlyOddCarryAnnotatedPredecessors

/-! Adjacent Q3/Q5 endpoint constraints for the SAME complete phase4 map.
The reflected inlet is1 and the terminal pad is4. Appending14 to the
residual image gives the accepted reflected0/terminal2 boundary map.
Source and image endpoints remain distinct. Common cuts may be full.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThreeFiveSameWordPredecessor CarryAnnotatedPrefixInverse
open EarlyOddCarryAnnotatedPredecessors
open ClosingOpeningSameWordPredecessor ClosingTenSameZeroOrigin
open PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveEndpointCompatibility

theorem padded_reflected_one_append_fourteen
    (H : List Nat) (i p : Nat) :
    bounded H → i≤1 →
    paddedScan (H++[14]) i 0 p 2=
      paddedScan H i 1 p 4++[7] := by
  induction H generalizing i p with
  | nil =>
    intro hH hi
    have hCases : i=0 ∨ i=1 := by omega
    rcases hCases with rfl | rfl <;> rfl
  | cons a H ih =>
    intro hAll hi
    have ha : a≤18 := hAll a List.mem_cons_self
    have hH : bounded H := fun x hx => hAll x (List.mem_cons_of_mem a hx)
    have hiNext : (a+i)/10≤1 := by omega
    have hReverse :
        exitCarry (H++[14]).reverse 0=exitCarry H.reverse 1 := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    have hTail := ih ((a+i)/10) ((a+exitCarry H.reverse 1)%10) hH hiNext
    simpa only [List.cons_append,padded_scan_cons,hReverse] using
      congrArg (fun X : List Nat => ((a+i)%10+p)::X) hTail

theorem padded_reflected_one_endpoint_constraints
    (H U : List Nat) (i p : Nat)
    (hH : bounded H) (hU : bounded U) (hi : i≤1)
    (hMap : paddedScan H i 1 p 4=U++[10]) :
    (p+i<exitCarry H.reverse 1 → exitCarry U.reverse 1=0) ∧
    (exitCarry H.reverse 1+10≤p+i → exitCarry U.reverse 1=1) ∧
    (exitCarry H.reverse 1≤p+i →
      Terminal16State (U++[10,13]) (p+i-exitCarry H.reverse 1)) := by
  have hSource : exitCarry (H++[14]).reverse 0=exitCarry H.reverse 1 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hTarget : exitCarry (U++[10,7]).reverse 1=exitCarry U.reverse 1 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv]
  have hBoundSource : bounded (H++[14]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hH x hx
    · have hFourteen : x=14 := List.mem_singleton.mp hx
      simpa only [hFourteen] using (show (14 : Nat)≤18 by decide)
  have hBoundTarget : bounded (U++[10,7]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hU x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hConverted : paddedScan (H++[14]) i 0 p 2=U++[10,7] := by
    simpa only [hMap,List.append_assoc,List.cons_append,List.nil_append] using
      (padded_reflected_one_append_fourteen H i p hH hi)
  have hConstraints := padded_seam_endpoint_constraints
    (H++[14]) (U++[10,7]) i p hBoundSource hBoundTarget hi hConverted
  refine ⟨?_,?_,?_⟩
  · intro hSmall
    have hc := hConstraints.1 (by simpa only [hSource] using hSmall)
    exact hTarget.symm.trans hc
  · intro hLarge
    have hc := hConstraints.2 (by simpa only [hSource] using hLarge)
    exact hTarget.symm.trans hc
  · intro hNonnegative
    let b := p+i-exitCarry H.reverse 1
    have hBase : p+i=b+exitCarry H.reverse 1 := by
      dsimp [b]
      omega
    have hState := padded_terminal16_state H (U++[10]) i 1 p 4 b
      hH hi (by decide) (by decide) hBase hMap.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append,b]
      using hState

def PhaseThreeSourceEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)

def PhaseFiveTargetEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 5).take k,exitCarry ((Q 5).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0)

def phaseThreeRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 1 row.2.1

def phaseThreeRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseThreeRowImage row) 0

def phaseThreeRowInitialPad (row : EndpointRow) : Nat :=
  1+exitCarry (phaseThreeRowImage row).reverse row.2.2

def phaseThreeRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseThreeRowImage row) row.2.2 (phaseThreeRowInitialPad row)

abbrev PhaseThreeFiveEndpointCompatible (three five : EndpointRow) : Prop :=
  (phaseThreeRowPad three+phaseThreeRowInlet three<three.2.2 → five.2.1=0) ∧
  (three.2.2+10≤phaseThreeRowPad three+phaseThreeRowInlet three → five.2.1=1)

def phaseThreeFiveEndpointPossible (three five : EndpointRow) : Bool :=
  decide (PhaseThreeFiveEndpointCompatible three five)

structure PhaseThreeFiveEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 3).length
  target_length : k≤(Q 5).length
  image_prefix :
    phaseThreeRowImage (PhaseThreeSourceEndpoint Q k)=(Q 4).take k
  image_endpoint :
    (PhaseThreeSourceEndpoint Q k).2.2=exitCarry ((Q 4).drop k).reverse 1
  initial_pad :
    phaseThreeRowInitialPad (PhaseThreeSourceEndpoint Q k)=
      1+exitCarry (Q 4).reverse 1
  complete_residual :
    paddedScan ((Q 4).drop k)
      (phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)) 1
      (phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)) 4=(Q 5).drop k++[10]
  residual_state :
    (PhaseThreeSourceEndpoint Q k).2.2≤
        phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k) →
      Terminal16State ((Q 5).drop k++[10,13])
        (phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)-
          (PhaseThreeSourceEndpoint Q k).2.2)
  compatible :
    PhaseThreeFiveEndpointCompatible (PhaseThreeSourceEndpoint Q k) (PhaseFiveTargetEndpoint Q k)
  possible :
    phaseThreeFiveEndpointPossible (PhaseThreeSourceEndpoint Q k) (PhaseFiveTargetEndpoint Q k)=true
  full_cut :
    k=(Q 3).length →
      (PhaseThreeSourceEndpoint Q k).2.1=1 ∧ (PhaseThreeSourceEndpoint Q k).2.2=1 ∧
      (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 ∧
      phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)=6

theorem phase3_phase5_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hk : k≤(Q 3).length) :
    PhaseThreeFiveWholeState Q B n ∧ PhaseThreeFiveEndpointData Q k := by
  have hs := hParent.2.2
  have hkFive : k≤(Q 5).length := by
    rw [←hs.length_three_five]
    exact hk
  have hkImage : k≤(Q 4).length := by
    rw [←hs.length_three_four]
    exact hk
  have hPrefix :
      phaseThreeRowImage (PhaseThreeSourceEndpoint Q k)=(Q 4).take k := by
    rw [hs.alignment]
    simpa only [phaseThreeRowImage,PhaseThreeSourceEndpoint] using
      (aligned_take_same_suffix_port (Q 3) 1 1 k hk)
  have hImagePort :
      (PhaseThreeSourceEndpoint Q k).2.2=exitCarry ((Q 4).drop k).reverse 1 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1=
      exitCarry ((Q 4).drop k).reverse 1
    rw [hs.alignment]
  have hGlobalReverse :
      exitCarry (Q 4).reverse 1=
        exitCarry ((Q 4).take k).reverse (exitCarry ((Q 4).drop k).reverse 1) := by
    calc
      exitCarry (Q 4).reverse 1=
          exitCarry (((Q 4).take k++(Q 4).drop k).reverse) 1 := by
        rw [List.take_append_drop]
      _=exitCarry ((Q 4).take k).reverse (exitCarry ((Q 4).drop k).reverse 1) := by
        rw [List.reverse_append,exit_append]
  have hInitialPad :
      phaseThreeRowInitialPad (PhaseThreeSourceEndpoint Q k)=
        1+exitCarry (Q 4).reverse 1 := by
    rw [phaseThreeRowInitialPad,hPrefix,hImagePort]
    exact congrArg (fun a : Nat => 1+a) hGlobalReverse.symm
  have hInlet :
      phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)=exitCarry ((Q 4).take k) 0 := by
    rw [phaseThreeRowInlet,hPrefix]
  have hPad :
      phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)=
        prefixSeamPad ((Q 4).take k) (exitCarry ((Q 4).drop k).reverse 1)
          (1+exitCarry (Q 4).reverse 1) := by
    rw [phaseThreeRowPad,hPrefix,hImagePort,hInitialPad]
  have hTargetDrop :
      (Q 5++[10]).drop k=(Q 5).drop k++[10] :=
    List.drop_append_of_le_length hkFive
  have hCut0 := padded_scan_append_drop
    ((Q 4).take k) ((Q 4).drop k) 0 1 (1+exitCarry (Q 4).reverse 1) 4
  have hCut :
      (Q 5).drop k++[10]=
        paddedScan ((Q 4).drop k) (exitCarry ((Q 4).take k) 0) 1
          (prefixSeamPad ((Q 4).take k) (exitCarry ((Q 4).drop k).reverse 1)
            (1+exitCarry (Q 4).reverse 1)) 4 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hs.phase4_map,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 4).drop k)
        (phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)) 1
        (phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)) 4=(Q 5).drop k++[10] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseThreeRowImage (PhaseThreeSourceEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hs.four_bounded x
    have hm : x∈(Q 4).take k++(Q 4).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 4).drop k) := by
    intro x hx
    apply hs.four_bounded x
    have hm : x∈(Q 4).take k++(Q 4).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hU : bounded ((Q 5).drop k) := by
    intro x hx
    apply hs.five_bounded x
    have hm : x∈(Q 5).take k++(Q 5).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)≤1 :=
    exit_bound (phaseThreeRowImage (PhaseThreeSourceEndpoint Q k)) 0 (by decide) hG
  have hConstraints := padded_reflected_one_endpoint_constraints
    ((Q 4).drop k) ((Q 5).drop k)
    (phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k))
    (phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)) hH hU hi hMap
  have hCompatible :
      PhaseThreeFiveEndpointCompatible (PhaseThreeSourceEndpoint Q k) (PhaseFiveTargetEndpoint Q k) := by
    constructor
    · intro hSmall
      change exitCarry ((Q 5).drop k).reverse 1=0
      apply hConstraints.1
      simpa only [hImagePort] using hSmall
    · intro hLarge
      change exitCarry ((Q 5).drop k).reverse 1=1
      apply hConstraints.2.1
      simpa only [hImagePort] using hLarge
  have hState :
      (PhaseThreeSourceEndpoint Q k).2.2≤
          phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k) →
        Terminal16State ((Q 5).drop k++[10,13])
          (phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)-
            (PhaseThreeSourceEndpoint Q k).2.2) := by
    intro hNonnegative
    have ht := hConstraints.2.2 (by simpa only [hImagePort] using hNonnegative)
    simpa only [hImagePort] using ht
  have hPossible :
      phaseThreeFiveEndpointPossible (PhaseThreeSourceEndpoint Q k) (PhaseFiveTargetEndpoint Q k)=true := by
    change decide (PhaseThreeFiveEndpointCompatible
      (PhaseThreeSourceEndpoint Q k) (PhaseFiveTargetEndpoint Q k))=true
    exact decide_eq_true hCompatible
  have hFull :
      k=(Q 3).length →
        (PhaseThreeSourceEndpoint Q k).2.1=1 ∧ (PhaseThreeSourceEndpoint Q k).2.2=1 ∧
        (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 ∧
        phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)=6 := by
    intro hK
    have hKFive : k=(Q 5).length := hK.trans hs.length_three_five
    have hKImage : k=(Q 4).length := hK.trans hs.length_three_four
    have hThreePorts :
        (PhaseThreeSourceEndpoint Q k).2.1=1 ∧ (PhaseThreeSourceEndpoint Q k).2.2=1 := by
      simpa only [PhaseThreeSourceEndpoint,hK] using complete_cut_endpoint_inlets (Q 3) 1 1 1
    have hFivePorts :
        (PhaseFiveTargetEndpoint Q k).2.1=1 ∧ (PhaseFiveTargetEndpoint Q k).2.2=0 := by
      simpa only [PhaseFiveTargetEndpoint,hKFive] using complete_cut_endpoint_inlets (Q 5) 1 1 0
    have hEmptyImage : (Q 4).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 4))
    have hEmptyTarget : (Q 5).drop k=[] := by
      simpa only [hKFive] using (List.drop_length (l:=Q 5))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [4+phaseThreeRowInlet (PhaseThreeSourceEndpoint Q k)+
      phaseThreeRowPad (PhaseThreeSourceEndpoint Q k)]=[10] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    exact ⟨hThreePorts.1,hThreePorts.2,hFivePorts.1,hFivePorts.2,by omega⟩
  exact ⟨hParent,
    { source_length := hk
      target_length := hkFive
      image_prefix := hPrefix
      image_endpoint := hImagePort
      initial_pad := hInitialPad
      complete_residual := hMap
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      full_cut := hFull }⟩

theorem closing_phase3_phase5_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 3).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseThreeFiveEndpointData Q k := by
  exact ⟨hWhole,(phase3_phase5_endpoint_compatibility Q B n k hWhole.1.1.1 hk).2⟩

theorem closing_phase3_phase5_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hn : n≤(Q 3).length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseThreeAnnotatedTerminalPrefix Q B n ∧
      PhaseFiveAnnotatedTerminalPrefix Q B n ∧
      PhaseThreeFiveEndpointData Q n := by
  have hParent := hWhole.1.1.1
  have hData := (phase3_phase5_endpoint_compatibility Q B n n hParent hn).2
  have hThree := phase3_annotated_terminal_prefix Q B n hParent hn
  have hFive := phase5_annotated_terminal_prefix Q B n hParent hData.target_length
  exact ⟨hWhole,hThree,hFive,hData⟩

#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveEndpointCompatibility.padded_reflected_one_append_fourteen
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveEndpointCompatibility.padded_reflected_one_endpoint_constraints
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveEndpointCompatibility.phase3_phase5_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveEndpointCompatibility.closing_phase3_phase5_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveEndpointCompatibility.closing_phase3_phase5_annotated_endpoint_compatibility
end PhaseThreeFiveEndpointCompatibility
end UniformCapLeftTailDynamics
