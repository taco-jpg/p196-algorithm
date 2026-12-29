import P196.UniformCapLeftTailDynamics.RootEightPhaseSixSevenComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! The actual Q7 word is 8::U, while Q8 is aligned U 0 0 followed by 8.
The exact extended source V=U++[4] therefore has Q8=aligned V 0 0.
Its predecessor cover uses outer inlet1, not the inlet0 inv abbreviation.
Both complete phase6 maps and the whole accepted Q9 parent are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseSixSevenComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyNinePrefixFilters PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenReversePrefixBounds
open PhaseNineElevenSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenNineSameWordPredecessor

theorem aligned_terminal_four_source (U : List Nat)
    (hForward : exitCarry U 0=0) :
    N152CarrySeparation.NeutralRunInverse.aligned (U++[4]) 0 0=
      N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
    exitCarry (U++[4]) 0=0 ∧
    exitCarry (U++[4]).reverse 0=exitCarry U.reverse 0 := by
  have hFourReverse : exitCarry ([4] : List Nat).reverse 0=0 := rfl
  have hFourAligned :
      N152CarrySeparation.NeutralRunInverse.aligned [4] 0 0=[8] := rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [hFourReverse,hForward,hFourAligned] using
      N152CarrySeparation.NeutralRunInverse.aligned_append U [4] 0 0
  · rw [N152CarrySeparation.NeutralRunInverse.exit_append,hForward]
    rfl
  · rw [List.reverse_append,N152CarrySeparation.NeutralRunInverse.exit_append]
    rfl

theorem phase6_residual_terminal16
    (A U : List Nat) (a : Nat) (hA : bounded A) (ha : a=7 ∨ a=16)
    (hMap : paddedScan A (a/10) 0
      ((a+exitCarry A.reverse 0)%10) 2=U++[4]) :
    Terminal16State (U++[4,10]) 7 ∧
      U++[4,10,16]=phase38Scan (A++[2,8]) (a/10)
        ((a+exitCarry A.reverse 0)%10) := by
  have hReverse : exitCarry A.reverse 0≤1 :=
    N152CarrySeparation.NeutralRunInverse.exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hBits : exitCarry A.reverse 0=0 ∨ exitCarry A.reverse 0=1 := by
    omega
  have hInlet : a/10≤1 := by
    rcases ha with rfl | rfl <;> decide
  have hBalance : (a+exitCarry A.reverse 0)%10+a/10=
      7+exitCarry A.reverse 0 := by
    rcases ha with rfl | rfl
    · rcases hBits with h0 | h1
      · simp only [h0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      · simp only [h1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    · rcases hBits with h0 | h1
      · simp only [h0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      · simp only [h1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hState := padded_terminal16_state A (U++[4]) (a/10) 0
    ((a+exitCarry A.reverse 0)%10) 2 7 hA hInlet
    (by decide) (by decide) hBalance hMap.symm
  have hEmbed := phase38_padded_two_tail_embedding A (a/10) 0
    ((a+exitCarry A.reverse 0)%10) 2 hA hInlet (by decide) (by decide)
  refine ⟨?_,?_⟩
  · simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  · simpa only [Nat.reduceMul,Nat.reduceAdd,hMap,
      List.append_assoc,List.cons_append,List.nil_append] using hEmbed.symm

theorem phase8_outer_one_prefix_mem
    (V Y : List Nat) (n : Nat)
    (hV : bounded V)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0))
    (hReverse : exitCarry V.reverse 0=1)
    (hnY : n≤Y.length) (hnV : n≤V.length)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      Y++[16]) :
    V.take n∈
      prefixPreimages (Y.take n) [] 0 1 1 0 7 ++
      prefixPreimages (Y.take n) [] 0 1 1 1 8 := by
  have hLength : (Y.take n).length=n := List.length_take_of_le hnY
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      Y.take n++(Y.drop n++[16]) := by
    rw [hMap,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, V=[]++T := ⟨V,by simp only [List.nil_append]⟩
  have hMember := prefix_preimages_cover V [] (Y.take n) (Y.drop n++[16])
    0 0 1 0
    (7+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8
    hV hG (by decide) (by decide) (by decide) (by decide)
    (by rw [hLength]; exact hnV) hSeed hCut
  have hImageBound :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0≤1 :=
    N152CarrySeparation.NeutralRunInverse.exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0
      (by decide) (fun x hx => hG x (List.mem_reverse.mp hx))
  have hImageCases :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0=1 := by
    omega
  rcases hImageCases with h0 | h1
  · apply List.mem_append.mpr
    exact Or.inl (by simpa only [hLength,hReverse,h0,Nat.add_zero] using hMember)
  · apply List.mem_append.mpr
    exact Or.inr (by simpa only [hLength,hReverse,h1,Nat.reduceAdd] using hMember)

abbrev PhaseSevenNinePredecessorPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseNineElevenPredecessorPrefix Q B n ∧
    ∃ U V a A, V=U++[4] ∧
      bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      phase6Prefix (Q 6)=Q 7++[4] ∧ phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      bounded (Q 6) ∧ bounded (Q 7) ∧ bounded V ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=1 ∧
      paddedScan (Q 6) 0 0 (1+exitCarry (Q 6).reverse 0) 2=Q 7++[4] ∧
      paddedScan A (a/10) 0 ((a+exitCarry A.reverse 0)%10) 2=U++[4] ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
        Q 9++[16] ∧
      Terminal16State (Q 7++[4,10]) 1 ∧ Terminal16State (V++[10]) 7 ∧
      Q 7++[4,10,16]=phase38Scan (Q 6++[2,8]) 0
        (1+exitCarry (Q 6).reverse 0) ∧
      U++[4,10,16]=phase38Scan (A++[2,8]) (a/10)
        ((a+exitCarry A.reverse 0)%10) ∧
      (Q 7).length=(Q 6).length ∧
      (Q 8).length=V.length ∧ (Q 9).length=V.length ∧
      (Q 7).length=V.length ∧
      (V.take n).length=n ∧ ((Q 7).take n).length=n ∧
      V.take n∈prefixPreimages ((Q 9).take n) [] 0 1 1 0 7 ++
        prefixPreimages ((Q 9).take n) [] 0 1 1 1 8 ∧
      terminal16StrongPrefixPossible (V.take n) 7=true ∧
      terminal16StrongPrefixPossible ((Q 7).take n) 1=true

theorem phase7_phase9_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseNineElevenPredecessorPrefix Q B n) :
    PhaseSevenNinePredecessorPrefix Q B n := by
  have hParentData := hParent
  rcases hParentData with
    ⟨_,hQ8,_,_,_,_,_,hMap8,_,_,_,hLength9,_,_,hTakeLength9,_,_⟩
  have hn9 : n≤(Q 9).length := by
    rw [←hTakeLength9]
    exact List.length_take_le' n (Q 9)
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
    hPrefix6,hResidual6,h6f,h6r⟩ := returning_phase6_seven_complete_cut Q h
  let V : List Nat := U++[4]
  have hVword : V=U++[4] := rfl
  have hHeadBound : a≤18 := by
    rcases ha with rfl | rfl <;> decide
  have hQ6 : bounded (Q 6) := by
    intro x hx
    rw [h6] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact hHeadBound
    · exact hA x hx
  have hQ7 : bounded (Q 7) := by
    intro x hx
    rw [h7] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      decide
    · exact hU x hx
  have hV : bounded V := by
    intro x hx
    rw [hVword] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hU x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst x
      decide
  obtain ⟨hAligned,hVForward,hVReverse⟩ := aligned_terminal_four_source U hUf
  have hRow8 : Q 8=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 := by
    rw [hVword,hAligned]
    exact h8
  have hVf : exitCarry V 0=0 := hVForward
  have hVr : exitCarry V.reverse 0=1 := hVReverse.trans hUr
  have hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  have hMap6 : paddedScan (Q 6) 0 0
      (1+exitCarry (Q 6).reverse 0) 2=Q 7++[4] := by
    simpa only [phase6Prefix,paddedScan] using hPrefix6
  have hMapResidual : paddedScan A (a/10) 0
      ((a+exitCarry A.reverse 0)%10) 2=U++[4] := by
    simpa only [phase6Residual,paddedScan] using hResidual6
  have hMapV : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      Q 9++[16] := by
    simpa only [hRow8] using hMap8
  have hState7raw := padded_terminal16_state (Q 6) (Q 7++[4]) 0 0
    (1+exitCarry (Q 6).reverse 0) 2 1 hQ6 (by decide) (by decide)
    (by decide) (by simp only [Nat.add_zero]) hMap6.symm
  have hState7 : Terminal16State (Q 7++[4,10]) 1 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hState7raw
  have hEmbed7 := phase38_padded_two_tail_embedding (Q 6) 0 0
    (1+exitCarry (Q 6).reverse 0) 2 hQ6 (by decide) (by decide) (by decide)
  have hWhole7 : Q 7++[4,10,16]=phase38Scan (Q 6++[2,8]) 0
      (1+exitCarry (Q 6).reverse 0) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,hMap6,List.append_assoc,
      List.cons_append,List.nil_append] using hEmbed7.symm
  obtain ⟨hStateU,hWholeU⟩ := phase6_residual_terminal16 A U a hA ha hMapResidual
  have hStateV : Terminal16State (V++[10]) 7 := by
    simpa only [hVword,List.append_assoc,List.cons_append,List.nil_append] using hStateU
  have hLength7raw := congrArg List.length hMap6
  rw [padded_scan_length] at hLength7raw
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hLength7raw
  have hLength7 : (Q 7).length=(Q 6).length :=
    (Nat.add_right_cancel hLength7raw).symm
  have hLength8 : (Q 8).length=V.length := by
    rw [hRow8,aligned_length]
  have hLength9V : (Q 9).length=V.length := hLength9.trans hLength8
  have hLength7V : (Q 7).length=V.length := by
    simp only [h7,hVword,List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
  have hnV : n≤V.length := by
    rw [←hLength9V]
    exact hn9
  have hn7 : n≤(Q 7).length := by
    rw [hLength7V]
    exact hnV
  have hTakeV : (V.take n).length=n := List.length_take_of_le hnV
  have hTake7 : ((Q 7).take n).length=n := List.length_take_of_le hn7
  have hMember := phase8_outer_one_prefix_mem V (Q 9) n hV hG hVr hn9 hnV hMapV
  have hBoundV : bounded (V++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hV x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst x
      decide
  have hJoinV : V.take n++(V.drop n++[10])=V++[10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeepV : terminal16StrongPrefixPossible (V.take n) 7=true :=
    terminal16_strong_prefix_possible_of_state (V.take n) (V.drop n++[10]) 7
      (by simpa only [hJoinV] using hBoundV)
      (by simpa only [hJoinV] using hStateV)
  have hBound7 : bounded (Q 7++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ7 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hJoin7 : (Q 7).take n++((Q 7).drop n++[4,10])=Q 7++[4,10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeep7 : terminal16StrongPrefixPossible ((Q 7).take n) 1=true :=
    terminal16_strong_prefix_possible_of_state
      ((Q 7).take n) ((Q 7).drop n++[4,10]) 1
      (by simpa only [hJoin7] using hBound7)
      (by simpa only [hJoin7] using hState7)
  exact ⟨hParent,U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6,ha,hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
    hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
    hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩

theorem returning_phase7_phase13_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseSevenNinePredecessorPrefix Q B n := by
  have hParent := returning_phase9_phase13_predecessor_prefix Q h B n hTrace hn
  exact phase7_phase9_predecessor_prefix Q h B n hParent

#print axioms UniformCapLeftTailDynamics.PhaseSevenNineSameWordPredecessor.aligned_terminal_four_source
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineSameWordPredecessor.phase6_residual_terminal16
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineSameWordPredecessor.phase8_outer_one_prefix_mem
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineSameWordPredecessor.phase7_phase9_predecessor_prefix
#print axioms UniformCapLeftTailDynamics.PhaseSevenNineSameWordPredecessor.returning_phase7_phase13_predecessor_prefix
end PhaseSevenNineSameWordPredecessor
end UniformCapLeftTailDynamics
