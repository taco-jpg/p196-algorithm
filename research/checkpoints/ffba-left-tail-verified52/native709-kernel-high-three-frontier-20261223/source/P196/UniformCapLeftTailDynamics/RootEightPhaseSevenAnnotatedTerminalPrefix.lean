import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenResidualCarryCompatibility
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds

/-! The actual Q7 extension keeps outer inlet1 in both annotated inverse branches.
The complete physical parent and earlier residual-carry parent return first.
At a strict cut the source endpoint is the terminal-state endpoint.
At a full cut both annotated endpoints are0, while the terminal suffix carries1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor PhaseSevenResidualCarryCompatibility
open BackwardResidualCarryCompatibility CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenAnnotatedTerminalPrefix

def phase7AnnotatedRows (ys : List Nat) : List EndpointRow :=
  prefixPreimagesWithPorts ys [] 0 1 1 0 7 ++
  prefixPreimagesWithPorts ys [] 0 1 1 1 8

def phase7AnnotatedTerminalPossible (xs : List Nat) (r s : Nat) : Bool :=
  terminal16ExactPrefixPossible xs 7 r ||
    (decide (r=0 ∧ s=0) && terminal16ExactPrefixPossible xs 7 1)

def phase7AnnotatedFilteredRows (ys : List Nat) : List EndpointRow :=
  (phase7AnnotatedRows ys).filter
    (fun e => phase7AnnotatedTerminalPossible e.1 e.2.1 e.2.2)

abbrev PhaseSevenExactTerminalBoundary (U V : List Nat) (n : Nat) : Prop :=
  (n<V.length ∧ terminal16ExactPrefixPossible (V.take n) 7
      (exitCarry (V.drop n).reverse 0)=true) ∨
  (n=V.length ∧ V.take n=U++[4] ∧
    exitCarry (V.drop n).reverse 0=0 ∧
    exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0=0 ∧
    terminal16ExactPrefixPossible (V.take n) 7 1=true)

private theorem phase7_fixed_word_exact_filter
    (U V : List Nat) (n : Nat) (hVword : V=U++[4])
    (hV : bounded V) (hState : Terminal16State (V++[10]) 7)
    (hn : n≤V.length) :
    phase7AnnotatedTerminalPossible (V.take n)
      (exitCarry (V.drop n).reverse 0)
      (exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)=true ∧
    PhaseSevenExactTerminalBoundary U V n := by
  have hBound : bounded (V++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hV x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst x
      decide
  have hJoin : V.take n++(V.drop n++[10])=V++[10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hExact := terminal16_exact_prefix_possible_of_state
    (V.take n) (V.drop n++[10]) 7
    (exitCarry (V.drop n++[10]).reverse 1)
    (by simpa only [hJoin] using hBound)
    (by simpa only [hJoin] using hState) rfl
  have hCases := terminal_four_drop_reverse_cases U V n hVword hn
  rcases hCases with ⟨hStrict,hCarry⟩ | ⟨hFull,hEmpty,hZero,hCarry⟩
  · have hKeep : terminal16ExactPrefixPossible (V.take n) 7
        (exitCarry (V.drop n).reverse 0)=true := by
      simpa only [hCarry] using hExact
    exact ⟨by simp [phase7AnnotatedTerminalPossible,hKeep],
      Or.inl ⟨hStrict,hKeep⟩⟩
  · have hImageZero :
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0=0 := by
      simpa only [hFull] using (complete_cut_endpoint_inlets V 0 0 0).2
    have hPrefix : V.take n=U++[4] := by
      simpa only [hFull,List.take_length] using hVword
    have hKeep : terminal16ExactPrefixPossible (V.take n) 7 1=true := by
      simpa only [hCarry] using hExact
    exact ⟨by simp [phase7AnnotatedTerminalPossible,hZero,hImageZero,hKeep],
      Or.inr ⟨hFull,hPrefix,hZero,hImageZero,hKeep⟩⟩

private theorem phase7_outer_one_annotated_mem
    (V Y : List Nat) (n : Nat)
    (hV : bounded V)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0))
    (hReverse : exitCarry V.reverse 0=1)
    (hnY : n≤Y.length) (hnV : n≤V.length)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=Y++[16]) :
    (V.take n,exitCarry (V.drop n).reverse 0,
      exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)∈
      phase7AnnotatedRows (Y.take n) := by
  have hTake : (Y.take n).length=n := List.length_take_of_le hnY
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      Y.take n++(Y.drop n++[16]) := by
    rw [hMap,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, V=[]++T := ⟨V,by simp only [List.nil_append]⟩
  have hCover := prefix_preimages_with_ports_cover V [] (Y.take n)
    (Y.drop n++[16]) 0 0 1 0
    (7+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8
    hV hG (by decide) (by decide) (by decide) (by decide)
    (by simpa only [hTake] using hnV) hSeed hCut
  have hImageBound :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0≤1 :=
    exit_bound (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0
      (by decide) (fun x hx => hG x (List.mem_reverse.mp hx))
  have hImageCases :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0=1 := by
    omega
  change (V.take n,exitCarry (V.drop n).reverse 0,
      exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)∈
      prefixPreimagesWithPorts (Y.take n) [] 0 1 1 0 7 ++
      prefixPreimagesWithPorts (Y.take n) [] 0 1 1 1 8
  rcases hImageCases with h0 | h1
  · apply List.mem_append.mpr
    exact Or.inl (by simpa only [hTake,hReverse,h0,Nat.add_zero] using hCover)
  · apply List.mem_append.mpr
    exact Or.inr (by simpa only [hTake,hReverse,h1,Nat.reduceAdd] using hCover)

abbrev PhaseSevenAnnotatedTerminalPrefixState
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseSevenNinePredecessorPrefix Q B n ∧
    PhaseSevenResidualCarryState Q B n ∧
    ∃ U V a A, V=U++[4] ∧ Q 7=8::U ∧ Q 6=a::A ∧
      bounded V ∧ exitCarry V 0=0 ∧ exitCarry V.reverse 0=1 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
        Q 9++[16] ∧
      Terminal16State (V++[10]) 7 ∧
      n≤V.length ∧ (V.take n).length=n ∧
      (V.take n,exitCarry (V.drop n).reverse 0,
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)∈
        phase7AnnotatedRows ((Q 9).take n) ∧
      phase7AnnotatedTerminalPossible (V.take n)
        (exitCarry (V.drop n).reverse 0)
        (exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)=true ∧
      (V.take n,exitCarry (V.drop n).reverse 0,
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)∈
        phase7AnnotatedFilteredRows ((Q 9).take n) ∧
      PhaseSevenExactTerminalBoundary U V n

theorem phase7_parent_annotated_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n) :
    PhaseSevenAnnotatedTerminalPrefixState Q B n := by
  have hCarryParent := phase7_parent_residual_carry_compatibility Q B n hParent
  have hQ8 : bounded (Q 8) := hParent.1.2.1
  have hData := hParent.2
  rcases hData with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hnV : n≤V.length := by
    rw [←hTakeV]
    exact List.length_take_le' n V
  have hn9 : n≤(Q 9).length := by
    rw [hLength9V]
    exact hnV
  have hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  have hAnnotated := phase7_outer_one_annotated_mem V (Q 9) n
    hV hG hVr hn9 hnV hMapV
  obtain ⟨hKeep,hBoundary⟩ := phase7_fixed_word_exact_filter U V n
    hVword hV hStateV hnV
  have hFiltered :
      (V.take n,exitCarry (V.drop n).reverse 0,
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned V 0 0).drop n).reverse 0)∈
      phase7AnnotatedFilteredRows ((Q 9).take n) := by
    exact List.mem_filter.mpr ⟨hAnnotated,hKeep⟩
  exact ⟨hParent,hCarryParent,U,V,a,A,hVword,h7,h6,hV,hVf,hVr,hRow8,
    hMapV,hStateV,hnV,hTakeV,hAnnotated,hKeep,hFiltered,hBoundary⟩

#print axioms phase7_fixed_word_exact_filter
#print axioms phase7_outer_one_annotated_mem
#print axioms phase7_parent_annotated_terminal_prefix
end PhaseSevenAnnotatedTerminalPrefix
end UniformCapLeftTailDynamics
