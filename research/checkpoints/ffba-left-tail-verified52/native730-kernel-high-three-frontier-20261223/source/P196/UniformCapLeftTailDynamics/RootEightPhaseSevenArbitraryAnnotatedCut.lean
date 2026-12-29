import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenEndpointCompatibility

/-! Arbitrary Q7-extension cuts under the unchanged Q/B/n parent.
The two already-established fixed-word helpers are reused by their exact
private names. Outer inlet1 and the strict/full terminal alternative stay literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open PhaseSevenAnnotatedTerminalPrefix PhaseFiveSevenEndpointCompatibility
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenArbitraryAnnotatedCut

macro "phase7_cut_exact_filter" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSevenAnnotatedTerminalPrefix
    `UniformCapLeftTailDynamics.PhaseSevenAnnotatedTerminalPrefix.phase7_fixed_word_exact_filter))

macro "phase7_cut_outer_one_mem" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSevenAnnotatedTerminalPrefix
    `UniformCapLeftTailDynamics.PhaseSevenAnnotatedTerminalPrefix.phase7_outer_one_annotated_mem))

structure PhaseSevenAnnotatedCut (Q : Nat → List Nat) (k : Nat) : Prop where
  target_length : k≤(Q 9).length
  source_length : k≤(phaseSevenExtension Q).length
  physical_length : k≤(Q 7).length
  physical_word : Q 7=8::(Q 7).tail
  source_bounded : bounded (phaseSevenExtension Q)
  image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0)
  source_forward : exitCarry (phaseSevenExtension Q) 0=0
  source_reverse : exitCarry (phaseSevenExtension Q).reverse 0=1
  complete_map :
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (phaseSevenExtension Q) 0 0).reverse 0) 8=
      Q 9++[16]
  terminal : Terminal16State (phaseSevenExtension Q++[10]) 7
  raw :
    PhaseSevenExtendedEndpoint Q k∈phase7AnnotatedRows ((Q 9).take k)
  checked :
    phase7AnnotatedTerminalPossible
      (PhaseSevenExtendedEndpoint Q k).1
      (PhaseSevenExtendedEndpoint Q k).2.1
      (PhaseSevenExtendedEndpoint Q k).2.2=true
  filtered :
    PhaseSevenExtendedEndpoint Q k∈phase7AnnotatedFilteredRows ((Q 9).take k)
  boundary :
    PhaseSevenExactTerminalBoundary ((Q 7).tail) (phaseSevenExtension Q) k

theorem phase7_arbitrary_annotated_cut
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n)
    (hk : k≤(Q 9).length) :
    PhaseSevenNinePredecessorPrefix Q B n ∧ PhaseSevenAnnotatedCut Q k := by
  have hQ8 : bounded (Q 8) := hParent.1.2.1
  rcases hParent.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hExt : phaseSevenExtension Q=V := by
    change (Q 7).tail++[4]=V
    rw [h7]
    exact hVword.symm
  have hkV : k≤V.length := by
    rw [←hLength9V]
    exact hk
  have hk7 : k≤(Q 7).length := by
    rw [hLength7V]
    exact hkV
  have hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  have hRaw0 := phase7_cut_outer_one_mem V (Q 9) k hV hG hVr hk hkV hMapV
  obtain ⟨hKeep0,hBoundary0⟩ :=
    phase7_cut_exact_filter U V k hVword hV hStateV hkV
  have hRaw :
      PhaseSevenExtendedEndpoint Q k∈phase7AnnotatedRows ((Q 9).take k) := by
    simpa only [PhaseSevenExtendedEndpoint,hExt] using hRaw0
  have hKeep :
      phase7AnnotatedTerminalPossible
        (PhaseSevenExtendedEndpoint Q k).1
        (PhaseSevenExtendedEndpoint Q k).2.1
        (PhaseSevenExtendedEndpoint Q k).2.2=true := by
    simpa only [PhaseSevenExtendedEndpoint,hExt] using hKeep0
  have hFiltered :
      PhaseSevenExtendedEndpoint Q k∈phase7AnnotatedFilteredRows ((Q 9).take k) :=
    List.mem_filter.mpr ⟨hRaw,hKeep⟩
  exact ⟨hParent,
    { target_length := hk
      source_length := by simpa only [hExt] using hkV
      physical_length := hk7
      physical_word := by simp only [h7,List.tail_cons]
      source_bounded := by simpa only [hExt] using hV
      image_bounded := by simpa only [hExt] using hG
      source_forward := by simpa only [hExt] using hVf
      source_reverse := by simpa only [hExt] using hVr
      complete_map := by simpa only [hExt] using hMapV
      terminal := by simpa only [hExt] using hStateV
      raw := hRaw
      checked := hKeep
      filtered := hFiltered
      boundary := by simpa only [h7,List.tail_cons,hExt] using hBoundary0 }⟩

theorem phase7_arbitrary_physical_prefix
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n)
    (hk : k+1≤(Q 9).length) :
    PhaseSevenNinePredecessorPrefix Q B n ∧
      (Q 7).take (k+1)=8::(phaseSevenExtension Q).take k := by
  have hCut := (phase7_arbitrary_annotated_cut Q B n (k+1) hParent hk).2
  have hV : phaseSevenExtension Q=(Q 7).tail++[4] := rfl
  have hPrefix := phase7_take_from_terminal_four
    ((Q 7).tail) (phaseSevenExtension Q) k hV hCut.source_length
  exact ⟨hParent,by simpa only [←hCut.physical_word] using hPrefix⟩

#print axioms phase7_arbitrary_annotated_cut
#print axioms phase7_arbitrary_physical_prefix
end PhaseSevenArbitraryAnnotatedCut
end UniformCapLeftTailDynamics
