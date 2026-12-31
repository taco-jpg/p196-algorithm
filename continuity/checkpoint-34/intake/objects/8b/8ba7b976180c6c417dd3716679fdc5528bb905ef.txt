import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyEightCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyEightOneZeroCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyFourTwentySixOneCut

/-! Attach the phase20/22/24/26 contradiction to the unchanged original
D7 record. The phase20 carry t20 is distinct from the phase23 carry t26.
The complete phase28 cut and all predecessor records remain retained.
The source-one/target-zero ports are conditional output premises only.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenPhaseTwentySixCut B581U9SevenPhaseEighteenTwentyPorts
open B581Row107U9SevenPhaseTwentyEightCarryPhysical
open B581U9PhaseTwentyEightOneZeroCut B581U9PhaseTwentyFourTwentySixOneCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical

private theorem phase26_one_flags_normalize
    (u : Nat) (hu : u≤1) :
    (6+4*1+2*1+1+1)/10=1 ∧
    (6+4*1+2*1+1+u)%10=3+u := by
  exact ⟨by decide,by omega⟩

private theorem phase20_complement_one_heads
    (t20 e20 v20 y : Nat) (he20 : e20≤1)
    (hComplement : 1+t20=1)
    (hCases : SevenPhaseTwentyHeadCases t20 e20 v20 y) :
    y=12 ∨ y=13 := by
  unfold SevenPhaseTwentyHeadCases at hCases
  omega

structure U9SevenPhaseTwentyEightOneZeroOriginalCutData
    (Q : Nat → List Nat) : Prop where
  phase28 :
    let U := (Q 23).drop 10
    let R := (Q 25).drop 10
    let q := exitCarry ((Q 21).drop 11).reverse 1
    let t26 := exitCarry U.reverse 1
    let r26 := exitCarry R.reverse 0
    let u26 := exitCarry (aligned R 0 0).reverse 0
    let x := (6+4*q+2*t26+r26+1)%10+
      (4+(6+4*q+2*t26+r26+u26)/10)
    PhaseTwentyEightOneZeroData ((Q 27).drop 9) ((Q 27).drop 10)
      ((Q 29).drop 9) q t26 r26 u26 x
  phase24_26 : PhaseTwentyFourTwentySixOneData
    ((Q 23).drop 10) ((Q 25).drop 10) ((Q 27).drop 10)
  phase22 :
    ∃ C y,
      (Q 21).drop 11=y::C ∧
      (y=12 ∨ y=13) ∧ bounded C ∧ bounded (aligned (y::C) 1 1) ∧
      paddedScan (aligned (y::C) 1 1) 0 1
        (4+exitCarry (aligned (y::C) 1 1).reverse 1) 4=(Q 23).drop 10 ∧
      9≤((Q 23).drop 10).headD 0 ∧ ((Q 23).drop 10).headD 0≤12

structure U9SevenPhaseTwentyEightOneZeroOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseTwentyEightCarryOriginalData Q B
  one_zero_cut :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      exitCarry ((Q 27).drop 9).reverse 1=1 →
      exitCarry ((Q 29).drop 9).reverse 1=0 →
      U9SevenPhaseTwentyEightOneZeroOriginalCutData Q
  one_zero_impossible :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ¬(exitCarry ((Q 27).drop 9).reverse 1=1 ∧
        exitCarry ((Q 29).drop 9).reverse 1=0)
  zero_target :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      exitCarry ((Q 29).drop 9).reverse 1=0 →
      exitCarry ((Q 21).drop 11).reverse 1=0 ∧
      exitCarry ((Q 27).drop 9).reverse 1=0

theorem closing_b581_row107_u9_seven_phase28_one_zero_exclusion_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseTwentyEightOneZeroOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase28_carry_relation
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hCut :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        exitCarry ((Q 27).drop 9).reverse 1=1 →
        exitCarry ((Q 29).drop 9).reverse 1=0 →
        U9SevenPhaseTwentyEightOneZeroOriginalCutData Q := by
    intro X hThree hSourceOne hTargetZero
    let U := (Q 23).drop 10
    let R := (Q 25).drop 10
    let A := (Q 27).drop 10
    let W := (Q 27).drop 9
    let T := (Q 29).drop 9
    let q := exitCarry ((Q 21).drop 11).reverse 1
    let t26 := exitCarry U.reverse 1
    let r26 := exitCarry R.reverse 0
    let u26 := exitCarry (aligned R 0 0).reverse 0
    let x := (6+4*q+2*t26+r26+1)%10+
      (4+(6+4*q+2*t26+r26+u26)/10)
    obtain ⟨A0,hQ25,hq,ht26,hr26,hu26,hQ27,hDrop27,hTakeNine,hU,hR,hI26,hA0,
        hLength24,hLength26,hRState,h24Frame,h24Exact,hAState0,h26Frame,h26Exact⟩ :=
      hOld.2.2.earlier.earlier.earlier.late X hThree
    obtain ⟨T0,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW,hI28,hT0,
        hLength28,hs,hTState,h28Frame,h28Exact⟩ :=
      hOld.2.2.earlier.earlier.late X hThree
    have hACanonical : A0=A := hDrop27.symm
    have hTCanonical : T0=T := hDrop29.symm
    have hWWord : W=x::A := by
      have hh := hBridge
      change W=(u9SevenPhaseTwentySevenPrefix q t26 r26 u26).drop 9++A at hh
      simpa only [u9SevenPhaseTwentySevenPrefix,List.drop_succ_cons,
        List.drop_zero,List.cons_append,List.nil_append,x] using hh
    have hWState : Terminal16State (W++[16,16]) 5 :=
      hOld.2.2.earlier.source_terminal X hThree
    have hTargetZero0 : exitCarry T0.reverse 1=0 := by
      simpa only [hDrop29] using hTargetZero
    have hSelected0 := phase28_source_one_target_zero_complete_cut
      W A T0 q t26 r26 u26 x hq ht26 hr26 hu26 rfl hWWord hWState hT0
        hTState h28Frame h28Exact hSourceOne hTargetZero0
    have hSelected : PhaseTwentyEightOneZeroData W A T q t26 r26 u26 x :=
      Eq.mp (congrArg (fun L : List Nat =>
        PhaseTwentyEightOneZeroData W A L q t26 r26 u26 x) hTCanonical) hSelected0
    obtain ⟨U0,R0,h19Reverse,hq24,hQ23,hDrop23,hU0,hUState0,h22Frame,h22Exact,
        hQ25Old,hDrop25,hR0,hLengthOld,htOld,hRStateOld,h24FrameOld,h24ExactOld⟩ :=
      hOld.2.2.earlier.earlier.earlier.earlier.late X hThree
    have hUCanonical : U0=U := hDrop23.symm
    have hUStateCanonical : Terminal16State (U++[13]) (3+q) :=
      Eq.mp (congrArg (fun L : List Nat =>
        Terminal16State (L++[13]) (3+q)) hUCanonical) hUState0
    have hUStateFour : Terminal16State (U++[13]) 4 := by
      simpa only [hSelected.q_one,Nat.reduceAdd] using hUStateCanonical
    have hRStateFour : Terminal16State (R++[4,10]) 4 := by
      change Terminal16State (R++[4,10]) (1+2*q+t26) at hRState
      simpa only [hSelected.q_one,hSelected.t_one,Nat.reduceMul,Nat.reduceAdd]
        using hRState
    have h24Three : paddedScan (aligned U 0 1) 1 0
        (3+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] := by
      change paddedScan (aligned U 0 1) 1 0
        (2*q+t26+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] at h24Exact
      simpa only [hSelected.q_one,hSelected.t_one,Nat.reduceMul,Nat.reduceAdd]
        using h24Exact
    have h26Canonical : paddedScan (aligned R 0 0)
        ((6+4*q+2*t26+r26+1)/10) 0
        ((6+4*q+2*t26+r26+u26)%10) 8=A++[16] :=
      h26Exact.trans (congrArg (fun L : List Nat => L++[16]) hACanonical)
    have h26Digits := phase26_one_flags_normalize u26 hu26
    have h26Three : paddedScan (aligned R 0 0) 1 0
        (3+exitCarry (aligned R 0 0).reverse 0) 8=A++[16] := by
      have hh := h26Canonical
      rw [hSelected.q_one,hSelected.t_one,hSelected.r_one] at hh
      rw [h26Digits.1,h26Digits.2] at hh
      simpa only [u26] using hh
    have hEarlierCut := phase24_phase26_state_four_complete_cut U R A
      hU hR hSelected.tail27_bounded h24Frame.image_bounded hI26
      hUStateFour hRStateFour hSelected.tail27_state
      hSelected.t_one hSelected.r_one hSelected.tail27_reverse h24Three h26Three
    obtain ⟨N20,T19,C21,y,hN20Word,hT19Word,hC21Word,hT19,hT19Image,hC21,
        ht20,he20,hv20,h19Port,hComplement,h20Cases,h18Frame,h18Exact,h20Exact⟩ :=
      hOld.2.2.earlier.earlier.earlier.earlier.earlier.late X hThree
    have hComplementOne : 1+exitCarry N20.reverse 1=1 := by
      change q+exitCarry N20.reverse 1=1 at hComplement
      simpa only [hSelected.q_one] using hComplement
    have hHead21 : y=12 ∨ y=13 :=
      phase20_complement_one_heads (exitCarry N20.reverse 1)
        (exitCarry T19.reverse 0) (exitCarry (aligned T19 1 0).reverse 0)
        y he20 hComplementOne h20Cases
    have h22Canonical : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
        (3+q+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U :=
      h22Exact.trans hUCanonical
    have h22Four : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
        (4+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U := by
      simpa only [hSelected.q_one,Nat.reduceAdd] using h22Canonical
    have hImage22Word : bounded (aligned (y::C21) 1 1) :=
      Eq.mp (congrArg (fun L : List Nat => bounded (aligned L 1 1)) hC21Word)
        h22Frame.image_bounded
    have h22Word : paddedScan (aligned (y::C21) 1 1) 0 1
        (4+exitCarry (aligned (y::C21) 1 1).reverse 1) 4=U :=
      Eq.mp (congrArg (fun L : List Nat => paddedScan (aligned L 1 1) 0 1
        (4+exitCarry (aligned L 1 1).reverse 1) 4=U) hC21Word) h22Four
    have h22Bound := phase22_twelve_thirteen_head_upper
      C21 U y hHead21 hC21 hImage22Word h22Word
    exact
      { phase28 := hSelected
        phase24_26 := hEarlierCut
        phase22 := ⟨C21,y,hC21Word,hHead21,hC21,hImage22Word,h22Word,
          h22Bound.2.1,h22Bound.2.2⟩ }
  have hImpossible :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        ¬(exitCarry ((Q 27).drop 9).reverse 1=1 ∧
          exitCarry ((Q 29).drop 9).reverse 1=0) := by
    intro X hThree hPorts
    have hData := hCut X hThree hPorts.1 hPorts.2
    obtain ⟨C,y,hWord,hy,hC,hImage,hMap,hLower,hUpper⟩ := hData.phase22
    exact phase22_twelve_thirteen_state_four_cut_impossible C
      ((Q 23).drop 10) ((Q 25).drop 10) ((Q 27).drop 10) y hy hC hImage hMap
      hData.phase24_26
  have hZeroTarget :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        exitCarry ((Q 29).drop 9).reverse 1=0 →
        exitCarry ((Q 21).drop 11).reverse 1=0 ∧
        exitCarry ((Q 27).drop 9).reverse 1=0 := by
    intro X hThree hTargetZero
    have hRelation := hOld.2.2.carry_relation X hThree
    rcases hRelation with ⟨hQZero,hSame⟩|⟨hQOne,hOpposite⟩
    · exact ⟨hQZero,hSame.symm.trans hTargetZero⟩
    · have hSourceOne : exitCarry ((Q 27).drop 9).reverse 1=1 := by
        simpa only [hTargetZero,Nat.zero_add] using hOpposite
      exact False.elim (hImpossible X hThree ⟨hSourceOne,hTargetZero⟩)
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      one_zero_cut := hCut
      one_zero_impossible := hImpossible
      zero_target := hZeroTarget }⟩

#print axioms closing_b581_row107_u9_seven_phase28_one_zero_exclusion_physical
end B581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical
end UniformCapLeftTailDynamics
