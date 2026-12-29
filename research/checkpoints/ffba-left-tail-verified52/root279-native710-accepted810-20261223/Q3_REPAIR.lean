import P196.UniformCapLeftTailDynamics.RootEightPhaseTwoThreeComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! The accepted complete phase2/3/4 maps attach the same actual Q3 to Q5.
The phase2 terminal16 is already complete: Q3 has terminal state4 without
an extra suffix. The reflected-one phase4 map instead gives Q5++[10,13]
at state1. The predecessor and prefix checks retain both whole parents.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseFiveSevenSameWordPredecessor TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSameWordPredecessor

abbrev PhaseTwoSevenWholeReturn (Q : Nat → List Nat) : Prop :=
  ∃ U a A b B v C u D x E, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10

structure ThreeFiveSameWordData (Q : Nat → List Nat) : Prop where
  two_bounded : bounded (Q 2)
  three_bounded : bounded (Q 3)
  four_bounded : bounded (Q 4)
  five_bounded : bounded (Q 5)
  alignment : Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1
  three_forward : exitCarry (Q 3) 1=1
  three_reverse : exitCarry (Q 3).reverse 1=1
  head_rows :
    ((Q 3).headD 0=10 ∧ (Q 5).headD 0=3) ∨
    ((Q 3).headD 0=12 ∧ (Q 5).headD 0=7)
  phase2_map :
    paddedScan (Q 2) 0 0 (4+exitCarry (Q 2).reverse 0) 8=Q 3++[16]
  phase4_map :
    paddedScan (Q 4) 0 1 (1+exitCarry (Q 4).reverse 1) 4=Q 5++[10]
  same_three_five_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).reverse 1) 4=
      Q 5++[10]
  terminal_three : Terminal16State (Q 3) 4
  terminal_five : Terminal16State (Q 5++[10,13]) 1
  length_two_three : (Q 2).length=(Q 3).length
  length_three_four : (Q 3).length=(Q 4).length
  length_four_five : (Q 4).length=(Q 5).length
  length_three_five : (Q 3).length=(Q 5).length

abbrev PhaseThreeFiveWholeState
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseFiveSevenPredecessorPrefix Q B n ∧
    PhaseTwoSevenWholeReturn Q ∧ ThreeFiveSameWordData Q

private theorem bounded_head_tail
    (X T : List Nat) (x : Nat)
    (hX : X=x::T) (hx : x≤18) (hT : bounded T) : bounded X := by
  intro a ha
  rw [hX] at ha
  rcases List.mem_cons.mp ha with ha | ha
  · subst a
    exact hx
  · exact hT a ha

private theorem padded_singleton_length
    (G X : List Nat) (i j p t q : Nat)
    (hm : paddedScan G i j p t=X++[q]) :
    G.length=X.length := by
  have hl := congrArg List.length hm
  rw [padded_scan_length,List.length_append] at hl
  simp only [List.length_cons,List.length_nil] at hl
  omega

theorem phase3_phase5_same_word_state
    (Q : Nat → List Nat) (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseFiveSevenPredecessorPrefix Q B n) :
    PhaseThreeFiveWholeState Q B n := by
  have hEarlier : PhaseTwoSevenWholeReturn Q :=
    returning_phase2_three_four_five_six_seven_complete_cut Q h
  have hEarlierWhole := hEarlier
  rcases hEarlier with
    ⟨U,a,A,b,B5,v,C,u,D,x,E,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6,ha,hPrefix6,hResidual6,h6f,h6r,hAlign5,h5f,h5r,
      hB5,hB5ne,h5,hRows5,hB5f,hAlignB5,
      hC,hCne,h4,hRows4,hPrefix4,hResidual4,h4f,h4r,
      hAlign3,h3f,h3r,hD,hDne,h3,hRows3,hDf,hAlignD,
      hE,hEne,h2,hRows2,hDr,hPrefix2,hResidual2,h2f,h2r⟩
  have hBounds : x≤18 ∧ u≤18 ∧ v≤18 ∧ b≤18 := by
    rcases hRows2 with ⟨hu,hv,hb,_,hx⟩ | ⟨hu,hv,hb,_,hx⟩
    · rcases hx with hx | hx <;> exact ⟨by omega,by omega,by omega,by omega⟩
    · rcases hx with hx | hx <;> exact ⟨by omega,by omega,by omega,by omega⟩
  have hQ2 := bounded_head_tail (Q 2) E x h2 hBounds.1 hE
  have hQ3 := bounded_head_tail (Q 3) D u h3 hBounds.2.1 hD
  have hQ4 := bounded_head_tail (Q 4) C v h4 hBounds.2.2.1 hC
  have hQ5 := bounded_head_tail (Q 5) B5 b h5 hBounds.2.2.2 hB5
  have hHeads :
      ((Q 3).headD 0=10 ∧ (Q 5).headD 0=3) ∨
      ((Q 3).headD 0=12 ∧ (Q 5).headD 0=7) := by
    rcases hRows2 with ⟨hu,_,hb,_,_⟩ | ⟨hu,_,hb,_,_⟩
    · exact Or.inl ⟨by simpa only [h3,List.headD_cons] using hu,
        by simpa only [h5,List.headD_cons] using hb⟩
    · exact Or.inr ⟨by simpa only [h3,List.headD_cons] using hu,
        by simpa only [h5,List.headD_cons] using hb⟩
  have hMap2 :
      paddedScan (Q 2) 0 0 (4+exitCarry (Q 2).reverse 0) 8=Q 3++[16] := by
    simpa only [paddedScan,PhaseTwoThreeComplete.phase2Prefix] using hPrefix2
  have hMap4 :
      paddedScan (Q 4) 0 1 (1+exitCarry (Q 4).reverse 1) 4=Q 5++[10] := by
    simpa only [paddedScan,PhaseFourFiveComplete.phase4Prefix] using hPrefix4
  have hMap35 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).reverse 1) 4=
        Q 5++[10] := by
    simpa only [hAlign3] using hMap4
  have hTerminal3 : Terminal16State (Q 3) 4 := by
    refine ⟨Q 2,0,4+exitCarry (Q 2).reverse 0,hQ2,by decide,?_,?_⟩
    · simp only [Nat.add_zero]
    · simpa only [phase38Scan,paddedScan] using hMap2.symm
  have hTerminal5 : Terminal16State (Q 5++[10,13]) 1 := by
    have hs := padded_terminal16_state (Q 4) (Q 5++[10])
      0 1 (1+exitCarry (Q 4).reverse 1) 4 1 hQ4
      (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hMap4.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
  have hLength23 := padded_singleton_length (Q 2) (Q 3) 0 0
    (4+exitCarry (Q 2).reverse 0) 8 16 hMap2
  have hLength34 : (Q 3).length=(Q 4).length := by
    rw [hAlign3,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  have hLength45 := padded_singleton_length (Q 4) (Q 5) 0 1
    (1+exitCarry (Q 4).reverse 1) 4 10 hMap4
  exact ⟨hParent,hEarlierWhole,
    { two_bounded := hQ2
      three_bounded := hQ3
      four_bounded := hQ4
      five_bounded := hQ5
      alignment := hAlign3
      three_forward := h3f
      three_reverse := h3r
      head_rows := hHeads
      phase2_map := hMap2
      phase4_map := hMap4
      same_three_five_map := hMap35
      terminal_three := hTerminal3
      terminal_five := hTerminal5
      length_two_three := hLength23
      length_three_four := hLength34
      length_four_five := hLength45
      length_three_five := hLength34.trans hLength45 }⟩

theorem phase3_phase5_predecessor_prefix
    (Q : Nat → List Nat) (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseFiveSevenPredecessorPrefix Q B n)
    (hn : n≤(Q 5).length) :
    PhaseThreeFiveWholeState Q B n ∧
      ((Q 3).take n).length=n ∧
      (Q 3).take n∈inv ((Q 5).take n) [] 1 1 1 ∧
      terminal16StrongPrefixPossible ((Q 3).take n) 4=true := by
  have hWhole := phase3_phase5_same_word_state Q h B n hParent
  have hs := hWhole.2.2
  have hn3 : n≤(Q 3).length := by
    rw [hs.length_three_five]
    exact hn
  have hTake3 : ((Q 3).take n).length=n := List.length_take_of_le hn3
  have hTake5 : ((Q 5).take n).length=n := List.length_take_of_le hn
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [hs.alignment] using hs.four_bounded
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).reverse 1) 4=
      (Q 5).take n++((Q 5).drop n++[10]) := by
    rw [hs.same_three_five_map,←List.append_assoc,List.take_append_drop]
  have hMem := full_padded_prefix_mem (Q 3) [] ((Q 5).take n)
    ((Q 5).drop n++[10]) 1 1 1 1 1 4
    hs.three_bounded hImage (by decide) (by decide) (by decide)
    hs.three_reverse (by rw [hTake5]; exact hn3)
    ⟨Q 3,by simp only [List.nil_append]⟩ hCut
  have hMember : (Q 3).take n∈inv ((Q 5).take n) [] 1 1 1 := by
    simpa only [hTake5] using hMem
  have hBound : bounded ((Q 3).take n++(Q 3).drop n) := by
    simpa only [List.take_append_drop] using hs.three_bounded
  have hState : Terminal16State ((Q 3).take n++(Q 3).drop n) 4 := by
    simpa only [List.take_append_drop] using hs.terminal_three
  have hCheck := terminal16_strong_prefix_possible_of_state
    ((Q 3).take n) ((Q 3).drop n) 4 hBound hState
  exact ⟨hWhole,hTake3,hMember,hCheck⟩

theorem phase7_take_from_terminal_four
    (U V : List Nat) (k : Nat)
    (hV : V=U++[4]) (hn : k+1≤V.length) :
    (8::U).take (k+1)=8::V.take k := by
  have hk : k≤U.length := by
    rw [hV,List.length_append] at hn
    simp only [List.length_cons,List.length_nil] at hn
    omega
  change 8::U.take k=8::V.take k
  rw [hV,List.take_append_of_le_length hk]

theorem phase7_ten_prefix_and_phase5_predecessor
    (Q : Nat → List Nat) (B : List Nat)
    (hParent : PhaseFiveSevenPredecessorPrefix Q B 10) :
    PhaseFiveSevenPredecessorPrefix Q B 10 ∧
      ∃ U V, V=U++[4] ∧ Q 7=8::U ∧ 10≤V.length ∧
        (Q 7).take 10=8::V.take 9 ∧
        (Q 5).take 10∈inv (8::V.take 9) [] 1 0 1 := by
  rcases hParent.2 with
    ⟨U,V,a,A,b,C,hV,h7,h6,h5,h8,hQ5,hC,hCne,hAlign5,h5f,h5r,
      hRows,hCf,hAlignC,hMap,hResidual,hTerminalV,hLength56,hLength67,
      hTake5,hMember5⟩
  have hLength57 : (Q 5).length=(Q 7).length :=
    hLength56.trans hLength67
  have hn5 : 10≤(Q 5).length := by
    rw [←hTake5]
    exact List.length_take_le' 10 (Q 5)
  have hLength7V : (Q 7).length=V.length := by
    simp only [h7,hV,List.length_cons,List.length_append,List.length_nil]
  have hnV : 10≤V.length := by
    rw [←hLength7V,←hLength57]
    exact hn5
  have hPrefix : (Q 7).take 10=8::V.take 9 := by
    rw [h7]
    exact phase7_take_from_terminal_four U V 9 hV hnV
  exact ⟨hParent,U,V,hV,h7,hnV,hPrefix,by simpa only [hPrefix] using hMember5⟩

#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.bounded_head_tail
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.padded_singleton_length
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.phase3_phase5_same_word_state
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.phase3_phase5_predecessor_prefix
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.phase7_take_from_terminal_four
#print axioms UniformCapLeftTailDynamics.PhaseThreeFiveSameWordPredecessor.phase7_ten_prefix_and_phase5_predecessor
end PhaseThreeFiveSameWordPredecessor
end UniformCapLeftTailDynamics
