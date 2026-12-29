import P196.UniformCapLeftTailDynamics.RootEightPhaseZeroOneTwoComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! The same actual root0 word feeds Q1 and the complete phase2 map.
The accepted phase1 image has reverse inlet0 exit0, so the Q1 predecessor
uses the single actual image-carry0 branch, not a freely chosen image port.
The exact phase0 terminal embedding gives Q1++[4,10] at state4.
Both previously retained whole parents and the entire opening return remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThreeFiveSameWordPredecessor TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeSameWordPredecessor

abbrev PhaseZeroSevenWholeReturn (Q : Nat → List Nat) : Prop :=
  ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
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
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0

structure OneThreeSameWordData (Q : Nat → List Nat) : Prop where
  zero_bounded : bounded (Q 0)
  one_bounded : bounded (Q 1)
  two_bounded : bounded (Q 2)
  alignment : Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0
  one_forward : exitCarry (Q 1) 1=0
  one_reverse : exitCarry (Q 1).reverse 0=1
  image_reverse : exitCarry (Q 2).reverse 0=0
  root_rows :
    (((Q 0).headD 0=8 ∨ (Q 0).headD 0=17) ∧
      (Q 1).headD 0=12 ∧ (Q 3).headD 0=10 ∧ (Q 5).headD 0=3) ∨
    ((Q 0).headD 0=18 ∧
      (Q 1).headD 0=13 ∧ (Q 3).headD 0=12 ∧ (Q 5).headD 0=7)
  phase0_map :
    paddedScan (Q 0) 1 0 (3+exitCarry (Q 0).reverse 0) 2=Q 1++[4]
  phase2_map :
    paddedScan (Q 2) 0 0 4 8=Q 3++[16]
  same_one_three_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      Q 3++[16]
  terminal_one : Terminal16State (Q 1++[4,10]) 4
  terminal_one_exact_source :
    Q 1++[4,10,16]=
      phase38Scan (Q 0++[2,8]) 1 (3+exitCarry (Q 0).reverse 0)
  length_zero_one : (Q 0).length=(Q 1).length
  length_one_two : (Q 1).length=(Q 2).length
  length_one_three : (Q 1).length=(Q 3).length

abbrev PhaseOneThreeWholeState
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseThreeFiveWholeState Q B n ∧
    PhaseZeroSevenWholeReturn Q ∧ OneThreeSameWordData Q

private theorem phase0_state_balance (r : Nat) : (3+r)+1=4+r := by omega

theorem phase1_phase3_same_word_state
    (Q : Nat → List Nat) (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n) :
    PhaseOneThreeWholeState Q B n := by
  have hOpening : PhaseZeroSevenWholeReturn Q :=
    returning_phase0_one_two_three_four_five_six_seven_complete_cut Q h
  have hOpeningWhole := hOpening
  rcases hOpening with
    ⟨U,a,A,b,B5,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6,ha,hPrefix6,hResidual6,h6f,h6r,hAlign5,h5f,h5r,
      hB5,hB5ne,h5,hRows5,hB5f,hAlignB5,
      hC,hCne,h4,hRows4,hPrefix4,hResidual4,h4f,h4r,
      hAlign3,h3f,h3r,hD,hDne,h3,hRows3,hDf,hAlignD,
      hE,hEne,h2,hRows2,hDr,hPrefix2,hResidual2,h2f,h2r,
      hG,hGne,h0,hq,hF,hFne,h1,hRootRows,hPrefix0,hResidual0,
      hAlign1,h1f,h1r,hFr,hFf,hAlignF,h0f,h0r,h2r0,h2f0⟩
  have hqBound : q≤18 := by
    rcases hq with hq | hq | hq <;> omega
  have hyBound : y≤18 := by
    rcases hRootRows with ⟨_,hy,_,_,_,_,_⟩ | ⟨_,hy,_,_,_,_,_⟩ <;> omega
  have hQ0 : bounded (Q 0) := by
    intro z hz
    rw [h0] at hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z
      exact hqBound
    · exact hG z hz
  have hQ1 : bounded (Q 1) := by
    intro z hz
    rw [h1] at hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z
      exact hyBound
    · exact hF z hz
  have hQ2 : bounded (Q 2) := hParent.2.2.two_bounded
  have hRootHeads :
      (((Q 0).headD 0=8 ∨ (Q 0).headD 0=17) ∧
        (Q 1).headD 0=12 ∧ (Q 3).headD 0=10 ∧ (Q 5).headD 0=3) ∨
      ((Q 0).headD 0=18 ∧
        (Q 1).headD 0=13 ∧ (Q 3).headD 0=12 ∧ (Q 5).headD 0=7) := by
    rcases hRootRows with ⟨hq,hy,_,hu,_,hb,_⟩ | ⟨hq,hy,_,hu,_,hb,_⟩
    · exact Or.inl ⟨by simpa only [h0,List.headD_cons] using hq,
        by simpa only [h1,List.headD_cons] using hy,
        by simpa only [h3,List.headD_cons] using hu,
        by simpa only [h5,List.headD_cons] using hb⟩
    · exact Or.inr ⟨by simpa only [h0,List.headD_cons] using hq,
        by simpa only [h1,List.headD_cons] using hy,
        by simpa only [h3,List.headD_cons] using hu,
        by simpa only [h5,List.headD_cons] using hb⟩
  have hMap0 :
      paddedScan (Q 0) 1 0 (3+exitCarry (Q 0).reverse 0) 2=Q 1++[4] := by
    simpa only [paddedScan,PhaseZeroOneTwoComplete.phase0Prefix] using hPrefix0
  have hMap2 : paddedScan (Q 2) 0 0 4 8=Q 3++[16] := by
    simpa only [paddedScan,PhaseTwoThreeComplete.phase2Prefix,h2r0,Nat.add_zero]
      using hPrefix2
  have hMap13 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0)
        0 0 4 8=Q 3++[16] := by
    simpa only [hAlign1] using hMap2
  have hTerminal1 : Terminal16State (Q 1++[4,10]) 4 := by
    have hs := padded_terminal16_state (Q 0) (Q 1++[4])
      1 0 (3+exitCarry (Q 0).reverse 0) 2 4 hQ0
      (by decide) (by decide) (by decide)
      (phase0_state_balance (exitCarry (Q 0).reverse 0)) hMap0.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
  have hExact1 :
      Q 1++[4,10,16]=
        phase38Scan (Q 0++[2,8]) 1 (3+exitCarry (Q 0).reverse 0) := by
    have he := phase38_padded_two_tail_embedding (Q 0) 1 0
      (3+exitCarry (Q 0).reverse 0) 2 hQ0
      (by decide) (by decide) (by decide)
    simpa only [hMap0,List.append_assoc,List.cons_append,List.nil_append]
      using he.symm
  have hLength01 : (Q 0).length=(Q 1).length := by
    have hl := congrArg List.length hMap0
    simp only [padded_scan_length,List.length_append,List.length_cons,List.length_nil]
      at hl
    omega
  have hLength12 : (Q 1).length=(Q 2).length := by
    rw [hAlign1,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  exact ⟨hParent,hOpeningWhole,
    { zero_bounded := hQ0
      one_bounded := hQ1
      two_bounded := hQ2
      alignment := hAlign1
      one_forward := h1f
      one_reverse := h1r
      image_reverse := h2r0
      root_rows := hRootHeads
      phase0_map := hMap0
      phase2_map := hMap2
      same_one_three_map := hMap13
      terminal_one := hTerminal1
      terminal_one_exact_source := hExact1
      length_zero_one := hLength01
      length_one_two := hLength12
      length_one_three := hLength12.trans hParent.2.2.length_two_three }⟩

private theorem bounded_append_four_ten (X : List Nat) (hX : bounded X) :
    bounded (X++[4,10]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x hx
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> decide

theorem phase1_phase3_predecessor_prefix
    (Q : Nat → List Nat) (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hn : n≤(Q 3).length) :
    PhaseOneThreeWholeState Q B n ∧
      ((Q 1).take n).length=n ∧
      (Q 1).take n∈prefixPreimages ((Q 3).take n) [] 1 0 1 0 4 ∧
      terminal16StrongPrefixPossible ((Q 1).take n) 4=true := by
  have hWhole := phase1_phase3_same_word_state Q h B n hParent
  have hs := hWhole.2.2
  have hn1 : n≤(Q 1).length := by
    rw [hs.length_one_three]
    exact hn
  have hTake1 : ((Q 1).take n).length=n := List.length_take_of_le hn1
  have hTake3 : ((Q 3).take n).length=n := List.length_take_of_le hn
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hs.alignment] using hs.two_bounded
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hs.alignment] using hs.image_reverse
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      (Q 3).take n++((Q 3).drop n++[16]) := by
    rw [hs.same_one_three_map,←List.append_assoc,List.take_append_drop]
  have hMem := prefix_preimages_cover (Q 1) [] ((Q 3).take n)
    ((Q 3).drop n++[16]) 1 0 0 0 4 8
    hs.one_bounded hImage (by decide) (by decide) (by decide) (by decide)
    (by rw [hTake3]; exact hn1) ⟨Q 1,by simp only [List.nil_append]⟩ hCut
  have hMember : (Q 1).take n∈prefixPreimages ((Q 3).take n) [] 1 0 1 0 4 := by
    simpa only [hTake3,hs.one_reverse,hImageReverse] using hMem
  have hBound :
      bounded ((Q 1).take n++((Q 1).drop n++[4,10])) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact bounded_append_four_ten (Q 1) hs.one_bounded
  have hState :
      Terminal16State ((Q 1).take n++((Q 1).drop n++[4,10])) 4 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_one
  have hCheck := terminal16_strong_prefix_possible_of_state
    ((Q 1).take n) ((Q 1).drop n++[4,10]) 4 hBound hState
  exact ⟨hWhole,hTake1,hMember,hCheck⟩

#print axioms UniformCapLeftTailDynamics.PhaseOneThreeSameWordPredecessor.phase0_state_balance
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeSameWordPredecessor.phase1_phase3_same_word_state
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeSameWordPredecessor.bounded_append_four_ten
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeSameWordPredecessor.phase1_phase3_predecessor_prefix
end PhaseOneThreeSameWordPredecessor
end UniformCapLeftTailDynamics
