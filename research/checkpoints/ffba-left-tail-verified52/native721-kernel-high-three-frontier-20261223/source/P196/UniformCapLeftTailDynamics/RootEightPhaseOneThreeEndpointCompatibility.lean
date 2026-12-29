import P196.UniformCapLeftTailDynamics.RootEightClosingOriginalOneEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightEarlyOddCarryAnnotatedPredecessors

/-! Adjacent Q1/Q3 endpoint compatibility for the SAME complete phase2 map.
The reconstructed Q2 prefix uses Q1's source endpoint at reverse inlet0.
The target Q3 suffix uses reverse inlet1. These carries are not equated.
The terminal8/output16 map is converted exactly to terminal2/output10
before applying the accepted padded-seam boundary theorem.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseOneThreeSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open BackwardResidualCarryCompatibility CarryAnnotatedPrefixInverse
open EarlyOddCarryAnnotatedPredecessors
open ClosingOpeningSameWordPredecessor ClosingTenSameZeroOrigin
open ClosingOriginalOneEndpointCompatibility PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeEndpointCompatibility

theorem padded_terminal_eight_to_two
    (H U : List Nat) (i p : Nat)
    (hMap : paddedScan H i 0 p 8=U++[16]) :
    paddedScan H i 0 p 2=U++[10] := by
  induction H generalizing U i p with
  | nil =>
    change [8+i+p]=U++[16] at hMap
    have hLength := congrArg List.length hMap
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    have hNil : U=[] := List.length_eq_zero.mp (by omega)
    subst U
    have hCell : 8+i+p=16 := (List.cons.inj hMap).1
    have hCellTwo : 2+i+p=10 := by omega
    change [2+i+p]=[10]
    exact congrArg (fun a : Nat => [a]) hCellTwo
  | cons a H ih =>
    cases U with
    | nil =>
      have hLength := congrArg List.length hMap
      simp only [padded_scan_length,List.length_cons,List.length_nil,
        List.nil_append] at hLength
      omega
    | cons u U =>
      have hCut :
          ((a+i)%10+p)::paddedScan H ((a+i)/10) 0
            ((a+exitCarry H.reverse 0)%10) 8=u::(U++[16]) := by
        simpa only [padded_scan_cons,List.cons_append] using hMap
      have hHead := (List.cons.inj hCut).1
      have hTail := ih (U:=U) (i:=(a+i)/10)
        (p:=(a+exitCarry H.reverse 0)%10) (List.cons.inj hCut).2
      simpa only [padded_scan_cons,List.cons_append,hHead] using
        congrArg (List.cons u) hTail

theorem padded_terminal_eight_endpoint_constraints
    (H U : List Nat) (i p : Nat)
    (hH : bounded H) (hU : bounded U) (hi : i≤1)
    (hMap : paddedScan H i 0 p 8=U++[16]) :
    (p+i<exitCarry H.reverse 0 → exitCarry U.reverse 1=0) ∧
    (exitCarry H.reverse 0+10≤p+i → exitCarry U.reverse 1=1) ∧
    (exitCarry H.reverse 0≤p+i →
      Terminal16State U (p+i-exitCarry H.reverse 0)) := by
  have hTwo := padded_terminal_eight_to_two H U i p hMap
  have hBound : bounded (U++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hU x hx
    · have hTen : x=10 := List.mem_singleton.mp hx
      simpa only [hTen] using (show (10 : Nat)≤18 by decide)
  have hConstraints :=
    padded_seam_endpoint_constraints H (U++[10]) i p hH hBound hi hTwo
  have hReverse := terminal_ten_reverse_one U
  refine ⟨?_,?_,?_⟩
  · intro hSmall
    exact hReverse.symm.trans (hConstraints.1 hSmall)
  · intro hLarge
    exact hReverse.symm.trans (hConstraints.2 hLarge)
  · intro hNonnegative
    refine ⟨H,i,p,hH,hi,?_,?_⟩
    · omega
    · simpa only [phase38Scan,paddedScan] using hMap.symm

def OriginalThreeEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)

def phaseOneRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 1 row.2.1

def phaseOneRowInlet (row : EndpointRow) : Nat :=
  exitCarry (phaseOneRowImage row) 0

def phaseOneRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (phaseOneRowImage row) row.2.2 4

abbrev PhaseOneThreeEndpointCompatible (one three : EndpointRow) : Prop :=
  (phaseOneRowPad one+phaseOneRowInlet one<one.2.2 → three.2.1=0) ∧
  (one.2.2+10≤phaseOneRowPad one+phaseOneRowInlet one → three.2.1=1)

def phaseOneThreeEndpointPossible (one three : EndpointRow) : Bool :=
  decide (PhaseOneThreeEndpointCompatible one three)

structure PhaseOneThreeEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  source_length : k≤(Q 1).length
  target_length : k≤(Q 3).length
  image_prefix :
    phaseOneRowImage (OriginalOneEndpoint Q k)=(Q 2).take k
  image_endpoint :
    (OriginalOneEndpoint Q k).2.2=exitCarry ((Q 2).drop k).reverse 0
  complete_residual :
    paddedScan ((Q 2).drop k)
      (phaseOneRowInlet (OriginalOneEndpoint Q k)) 0
      (phaseOneRowPad (OriginalOneEndpoint Q k)) 8=(Q 3).drop k++[16]
  residual_state :
    (OriginalOneEndpoint Q k).2.2≤
        phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k) →
      Terminal16State ((Q 3).drop k)
        (phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k)-
          (OriginalOneEndpoint Q k).2.2)
  compatible :
    PhaseOneThreeEndpointCompatible (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
  possible :
    phaseOneThreeEndpointPossible (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)=true
  full_cut :
    k=(Q 1).length →
      (OriginalOneEndpoint Q k).2.1=0 ∧ (OriginalOneEndpoint Q k).2.2=0 ∧
      (OriginalThreeEndpoint Q k).2.1=1 ∧ (OriginalThreeEndpoint Q k).2.2=1 ∧
      phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k)=8

theorem phase1_phase3_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hk : k≤(Q 1).length) :
    PhaseOneThreeWholeState Q B n ∧ PhaseOneThreeEndpointData Q k := by
  have hs := hParent.2.2
  have hThree := hParent.1.2.2
  have hkThree : k≤(Q 3).length := by
    rw [←hs.length_one_three]
    exact hk
  have hkImage : k≤(Q 2).length := by
    rw [←hs.length_one_two]
    exact hk
  have hPrefix :
      phaseOneRowImage (OriginalOneEndpoint Q k)=(Q 2).take k := by
    rw [hs.alignment]
    simpa only [phaseOneRowImage,OriginalOneEndpoint] using
      (aligned_take_same_suffix_port (Q 1) 1 0 k hk)
  have hImagePort :
      (OriginalOneEndpoint Q k).2.2=exitCarry ((Q 2).drop k).reverse 0 := by
    change exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop k).reverse 0=
      exitCarry ((Q 2).drop k).reverse 0
    rw [hs.alignment]
  have hInlet :
      phaseOneRowInlet (OriginalOneEndpoint Q k)=exitCarry ((Q 2).take k) 0 := by
    rw [phaseOneRowInlet,hPrefix]
  have hPad :
      phaseOneRowPad (OriginalOneEndpoint Q k)=
        prefixSeamPad ((Q 2).take k) (exitCarry ((Q 2).drop k).reverse 0) 4 := by
    rw [phaseOneRowPad,hPrefix,hImagePort]
  have hTargetDrop :
      (Q 3++[16]).drop k=(Q 3).drop k++[16] :=
    List.drop_append_of_le_length hkThree
  have hCut0 := padded_scan_append_drop
    ((Q 2).take k) ((Q 2).drop k) 0 0 4 8
  have hCut :
      (Q 3).drop k++[16]=
        paddedScan ((Q 2).drop k) (exitCarry ((Q 2).take k) 0) 0
          (prefixSeamPad ((Q 2).take k) (exitCarry ((Q 2).drop k).reverse 0) 4) 8 := by
    simpa only [List.take_append_drop,List.length_take_of_le hkImage,
      hs.phase2_map,hTargetDrop] using hCut0
  have hMap :
      paddedScan ((Q 2).drop k)
        (phaseOneRowInlet (OriginalOneEndpoint Q k)) 0
        (phaseOneRowPad (OriginalOneEndpoint Q k)) 8=(Q 3).drop k++[16] := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (phaseOneRowImage (OriginalOneEndpoint Q k)) := by
    rw [hPrefix]
    intro x hx
    apply hs.two_bounded x
    have hm : x∈(Q 2).take k++(Q 2).drop k := List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((Q 2).drop k) := by
    intro x hx
    apply hs.two_bounded x
    have hm : x∈(Q 2).take k++(Q 2).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hU : bounded ((Q 3).drop k) := by
    intro x hx
    apply hThree.three_bounded x
    have hm : x∈(Q 3).take k++(Q 3).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : phaseOneRowInlet (OriginalOneEndpoint Q k)≤1 :=
    exit_bound (phaseOneRowImage (OriginalOneEndpoint Q k)) 0 (by decide) hG
  have hConstraints := padded_terminal_eight_endpoint_constraints
    ((Q 2).drop k) ((Q 3).drop k)
    (phaseOneRowInlet (OriginalOneEndpoint Q k))
    (phaseOneRowPad (OriginalOneEndpoint Q k)) hH hU hi hMap
  have hCompatible :
      PhaseOneThreeEndpointCompatible (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k) := by
    constructor
    · intro hSmall
      change exitCarry ((Q 3).drop k).reverse 1=0
      apply hConstraints.1
      simpa only [hImagePort] using hSmall
    · intro hLarge
      change exitCarry ((Q 3).drop k).reverse 1=1
      apply hConstraints.2.1
      simpa only [hImagePort] using hLarge
  have hState :
      (OriginalOneEndpoint Q k).2.2≤
          phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k) →
        Terminal16State ((Q 3).drop k)
          (phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k)-
            (OriginalOneEndpoint Q k).2.2) := by
    intro hNonnegative
    have hState0 := hConstraints.2.2 (by simpa only [hImagePort] using hNonnegative)
    simpa only [hImagePort] using hState0
  have hPossible :
      phaseOneThreeEndpointPossible (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)=true :=
    decide_eq_true hCompatible
  have hFull :
      k=(Q 1).length →
        (OriginalOneEndpoint Q k).2.1=0 ∧ (OriginalOneEndpoint Q k).2.2=0 ∧
        (OriginalThreeEndpoint Q k).2.1=1 ∧ (OriginalThreeEndpoint Q k).2.2=1 ∧
        phaseOneRowPad (OriginalOneEndpoint Q k)+phaseOneRowInlet (OriginalOneEndpoint Q k)=8 := by
    intro hK
    have hKThree : k=(Q 3).length := hK.trans hs.length_one_three
    have hKImage : k=(Q 2).length := hK.trans hs.length_one_two
    have hOnePorts :
        (OriginalOneEndpoint Q k).2.1=0 ∧ (OriginalOneEndpoint Q k).2.2=0 := by
      simpa only [OriginalOneEndpoint,hK] using complete_cut_endpoint_inlets (Q 1) 1 0 0
    have hThreePorts :
        (OriginalThreeEndpoint Q k).2.1=1 ∧ (OriginalThreeEndpoint Q k).2.2=1 := by
      simpa only [OriginalThreeEndpoint,hKThree] using complete_cut_endpoint_inlets (Q 3) 1 1 1
    have hEmptyImage : (Q 2).drop k=[] := by
      simpa only [hKImage] using (List.drop_length (l:=Q 2))
    have hEmptyTarget : (Q 3).drop k=[] := by
      simpa only [hKThree] using (List.drop_length (l:=Q 3))
    have hNilMap := hMap
    rw [hEmptyImage,hEmptyTarget] at hNilMap
    change [8+phaseOneRowInlet (OriginalOneEndpoint Q k)+
      phaseOneRowPad (OriginalOneEndpoint Q k)]=[16] at hNilMap
    have hCell := (List.cons.inj hNilMap).1
    exact ⟨hOnePorts.1,hOnePorts.2,hThreePorts.1,hThreePorts.2,by omega⟩
  exact ⟨hParent,
    { source_length := hk
      target_length := hkThree
      image_prefix := hPrefix
      image_endpoint := hImagePort
      complete_residual := hMap
      residual_state := hState
      compatible := hCompatible
      possible := hPossible
      full_cut := hFull }⟩

theorem closing_phase1_phase3_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ PhaseOneThreeEndpointData Q k := by
  exact ⟨hWhole,(phase1_phase3_endpoint_compatibility Q B n k hWhole.1.1 hk).2⟩

theorem closing_phase1_phase3_annotated_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hn : n≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseOneAnnotatedTerminalPrefix Q B n ∧
      PhaseThreeAnnotatedTerminalPrefix Q B n ∧
      PhaseOneThreeEndpointData Q n := by
  have hData := (phase1_phase3_endpoint_compatibility Q B n n hWhole.1.1 hn).2
  have hOne := phase1_annotated_terminal_prefix Q B n hWhole.1.1 hn
  have hThree := phase3_annotated_terminal_prefix Q B n hWhole.1.1.1 hData.target_length
  exact ⟨hWhole,hOne,hThree,hData⟩

#print axioms UniformCapLeftTailDynamics.PhaseOneThreeEndpointCompatibility.padded_terminal_eight_to_two
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeEndpointCompatibility.padded_terminal_eight_endpoint_constraints
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeEndpointCompatibility.phase1_phase3_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeEndpointCompatibility.closing_phase1_phase3_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeEndpointCompatibility.closing_phase1_phase3_annotated_endpoint_compatibility
end PhaseOneThreeEndpointCompatibility
end UniformCapLeftTailDynamics
