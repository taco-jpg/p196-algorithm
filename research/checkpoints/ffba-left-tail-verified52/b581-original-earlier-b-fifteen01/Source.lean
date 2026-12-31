import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenBPhaseThirtyPredecessor
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenBPhaseTwentyEightFifteen

/-! Attach the phase24/28 fifteen selection to the SAME original D trace.
The common original guards remain unchanged. The two following zero ports
are explicit conditions of the returned B-row clause. The full earlier
carrier, both phase30 alternatives before selection, and all literal maps
and terminal borders are retained. SOURCE_ONLY_NOT_COMPILED. -/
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
open B581U9PhaseTwentyFourTwentySixOneCut
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581DHeadTenBPhaseThirtyPredecessor B581DHeadTenBPhaseTwentyEightFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDBEarlierFifteenPhysical

private theorem phase26_one_head (t r u : Nat)
    (ht : t≤1) (hr : r≤1) (hu : u≤1) :
    (6+4*1+2*t+r+1)%10+(4+(6+4*1+2*t+r+u)/10)=6+2*t+r := by
  have hd : (6+4*1+2*t+r+u)/10=1 := by omega
  have hm : (6+4*1+2*t+r+1)%10=1+2*t+r := by omega
  rw [hd,hm]
  omega

structure OriginalTwentyFourTwentyEightFifteenData
    (Q : Nat → List Nat) : Prop where
  phase22 :
    ∃ C y, (Q 21).drop 11=y::C ∧ (y=12 ∨ y=13) ∧
      bounded C ∧ bounded (aligned (y::C) 1 1) ∧
      paddedScan (aligned (y::C) 1 1) 0 1
        (4+exitCarry (aligned (y::C) 1 1).reverse 1) 4=(Q 23).drop 10 ∧
      9≤((Q 23).drop 10).headD 0 ∧ ((Q 23).drop 10).headD 0≤12
  phase24_28 : PhaseTwentyEightFifteenData
    ((Q 23).drop 10) ((Q 25).drop 10) ((Q 27).drop 9) ((Q 29).drop 9)
    (exitCarry ((Q 23).drop 10).reverse 1)
    (exitCarry ((Q 25).drop 10).reverse 0)

/-- Conditional original-carrier attachment. The head10/head15 premise
is supplied below by the complete SAME phase30/32 predecessor. -/
theorem original_phase24_phase28_b_fifteen
    (Q : Nat → List Nat) (B : List Nat)
    (hEarlier : U9SevenPhaseTwentyEightCarryOriginalData Q B)
    (X : List Nat)
    (hThree : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X)
    (hqOne : exitCarry ((Q 21).drop 11).reverse 1=1)
    (hsZero : exitCarry ((Q 27).drop 9).reverse 1=0)
    (hTarget : (Q 29).drop 9=10::((Q 29).drop 9).tail ∨
      (Q 29).drop 9=15::((Q 29).drop 9).tail) :
    OriginalTwentyFourTwentyEightFifteenData Q := by
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let W := (Q 27).drop 9
  let T := (Q 29).drop 9
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t23 := exitCarry U.reverse 1
  let r25 := exitCarry R.reverse 0
  let u26 := exitCarry (aligned R 0 0).reverse 0
  let x := (6+4*q+2*t23+r25+1)%10+(4+(6+4*q+2*t23+r25+u26)/10)
  have hQ : q=1 := hqOne
  have hS : exitCarry W.reverse 1=0 := hsZero
  obtain ⟨S,hQ25,hq,ht23,hr25,hu26,hQ27,hDrop27,hTake27,hU,hR,hI26,hSBound,
      hLength24,hLength26,hRState,h24Frame,h24Exact,hSState,h26Frame,h26Exact⟩ :=
    hEarlier.earlier.earlier.earlier.late X hThree
  obtain ⟨T0,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW,hI28,hT0,
      hLength28,hs,hTState,h28Frame,h28Exact⟩ :=
    hEarlier.earlier.earlier.late X hThree
  have hTCanonical : T0=T := hDrop29.symm
  have hT : bounded T :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hTCanonical) hT0
  have hWRaw : W=x::((Q 27).drop 10) := by
    have hh := hBridge
    change W=(u9SevenPhaseTwentySevenPrefix q t23 r25 u26).drop 9++
      (Q 27).drop 10 at hh
    simpa only [u9SevenPhaseTwentySevenPrefix,List.drop_succ_cons,
      List.drop_zero,List.cons_append,List.nil_append,x] using hh
  have hX : x=6+2*t23+r25 := by
    change (6+4*q+2*t23+r25+1)%10+
      (4+(6+4*q+2*t23+r25+u26)/10)=6+2*t23+r25
    rw [hQ]
    exact phase26_one_head t23 r25 u26 ht23 hr25 hu26
  have hWExact : W=(6+2*t23+r25)::((Q 27).drop 10) := by
    simpa only [hX] using hWRaw
  have hWTail : W.tail=(Q 27).drop 10 := by
    simpa only [List.tail_cons] using congrArg List.tail hWExact
  have hWShape : W=(6+2*t23+r25)::W.tail :=
    hWExact.trans (congrArg (fun A : List Nat => (6+2*t23+r25)::A) hWTail.symm)
  have hWState : Terminal16State (W++[16,16]) 5 :=
    hEarlier.earlier.source_terminal X hThree
  have hMap24 : paddedScan (aligned U 0 1) 1 0
      (2+t23+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] := by
    change paddedScan (aligned U 0 1) 1 0
      (2*q+t23+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] at h24Exact
    simpa only [hQ,Nat.reduceMul] using h24Exact
  have hMap28 : paddedScan (aligned W 0 1) 1 1
      (6+exitCarry (aligned W 0 1).reverse 1) 4=T++[10] := by
    have hh := h28Exact.trans (congrArg (fun A : List Nat => A++[10]) hTCanonical)
    change paddedScan (aligned W 0 1) 1 1
      (6+exitCarry W.reverse 1+exitCarry (aligned W 0 1).reverse 1) 4=T++[10] at hh
    simpa only [hS,Nat.add_zero] using hh
  obtain ⟨U0,R0,h19Reverse,hq24,hQ23,hDrop23,hU0,hState23,
      h22Frame,h22Exact,hQ25Old,hDrop25,hR0,hLength24Old,htOld,
      hState25Old,h24FrameOld,h24ExactOld⟩ :=
    hEarlier.earlier.earlier.earlier.earlier.late X hThree
  have hUCanonical : U0=U := hDrop23.symm
  obtain ⟨N20,T19,C21,y,hN20Word,hT19Word,hC21Word,hT19,hT19Image,hC21,
      ht20,he20,hv20,h19Port,hComplement,h20Cases,h18Frame,h18Exact,h20Exact⟩ :=
    hEarlier.earlier.earlier.earlier.earlier.earlier.late X hThree
  have hComplementOne : 1+exitCarry N20.reverse 1=1 := by
    change q+exitCarry N20.reverse 1=1 at hComplement
    simpa only [hQ] using hComplement
  have hHead21 : y=12 ∨ y=13 := by
    unfold SevenPhaseTwentyHeadCases at h20Cases
    clear h18Exact h20Exact h24ExactOld h28Exact h26Exact h24Exact hMap24 hMap28
    omega
  have h22Canonical : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (3+q+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U :=
    h22Exact.trans hUCanonical
  have h22Four : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (4+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U := by
    simpa only [hQ,Nat.reduceAdd] using h22Canonical
  have hImage22Word : bounded (aligned (y::C21) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 1 1)) hC21Word)
      h22Frame.image_bounded
  have h22Word : paddedScan (aligned (y::C21) 1 1) 0 1
      (4+exitCarry (aligned (y::C21) 1 1).reverse 1) 4=U :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 1 1) 0 1
      (4+exitCarry (aligned A 1 1).reverse 1) 4=U) hC21Word) h22Four
  have h22Bound := phase22_twelve_thirteen_head_upper
    C21 U y hHead21 hC21 hImage22Word h22Word
  have hCut := phase24_phase28_b_fifteen U R W T t23 r25
    hU hR hW hT ht23 hr25 h22Bound.2.1 h24Frame.image_bounded hI28
    rfl rfl hS hWShape hWState hMap24 hMap28 hTarget
  exact {
    phase22 := ⟨C21,y,hC21Word,hHead21,hC21,hImage22Word,h22Word,
      h22Bound.2.1,h22Bound.2.2⟩
    phase24_28 := hCut }

abbrev OriginalBPhaseThirtyTwoCut (Q : Nat → List Nat) : Prop :=
  let A := ((Q 31).drop 6).tail.tail
  let C := ((Q 33).drop 6).tail.tail
  A≠[] ∧ C≠[] ∧ A=9::A.tail ∧ exitCarry A.tail.reverse 0=0 ∧
    bounded A.tail ∧ Terminal16State (A.tail++[10]) 1

structure OriginalDBFifteenCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDCommonPositiveCarryCutData Q
  phase32 : OriginalBPhaseThirtyTwoCut Q
  phase30 : PhaseThirtyNineTargetData ((Q 29).drop 9) (((Q 31).drop 6).tail.tail)
  phase24_28 : OriginalTwentyFourTwentyEightFifteenData Q
  selected_phase30 :
    let T := (Q 29).drop 9
    let A := ((Q 31).drop 6).tail.tail
    T=15::T.tail ∧ exitCarry T.tail.reverse 1=0 ∧
      exitCarry (aligned T 0 1).reverse 0=1 ∧
      aligned T 0 1=10::aligned T.tail 1 1 ∧
      Terminal16State (T.tail++[10,13]) 8 ∧
      paddedScan (aligned T.tail 1 1) 1 0
        (exitCarry (aligned T.tail 1 1).reverse 0) 2=A.tail

structure U9SevenDBEarlierFifteenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDCommonPositiveCarryOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      exitCarry ((Q 31).drop 6).tail.tail.reverse 0=0 →
      exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0 →
      OriginalDBFifteenCutData Q

theorem closing_b581_row107_u9_seven_d_b_earlier_fifteen_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDBEarlierFifteenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hCarry : U9SevenPhaseTwentyEightCarryOriginalData Q B :=
    hKeep.2.2.phase28.earlier
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hAZero hBZero
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  have hEarly := hOld.earlier.refined
  let W := (Q 31).drop 6
  let V := (Q 33).drop 6
  let A := W.tail.tail
  let C := V.tail.tail
  let T := (Q 29).drop 9
  have hAr : exitCarry A.reverse 0=0 := hAZero
  have hCr : exitCarry C.reverse 1=0 := hBZero
  have hWWord : W.tail=16::A := by
    simpa only [List.tail_cons] using congrArg List.tail hOld.word31
  have hA : bounded A := fun y hy => hEarly.tail31_bounded y
    (by rw [hWWord]; exact List.mem_cons_of_mem 16 hy)
  have hC : bounded C := fun y hy => hEarly.tail33_bounded y
    (List.mem_of_mem_tail hy)
  let G := aligned A 1 0
  have hImageWord : aligned W.tail 1 0=13::G := by
    simp only [hWWord,aligned_cons,hAr,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,G]
  have hG : bounded G := fun y hy => hEarly.image32_tail_bounded y
    (by rw [hImageWord]; exact List.mem_cons_of_mem 13 hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hImageReverse : exitCarry (aligned W.tail 1 0).reverse 0=1 := by
    have hh : (13+u)/10=1 := by omega
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,u] using hh
  have hMap0 : paddedScan (13::G) 0 0 4 8=V.tail++[16] := by
    have hh := hEarly.phase32_tail_map
    rw [hImageReverse,hImageWord] at hh
    simpa only [Nat.reduceAdd] using hh
  have hm : (13+u)%10=3+u := by omega
  have hFull : 7::paddedScan G 1 0 (3+u) 8=V.tail++[16] := by
    have hh := hMap0
    rw [padded_scan_cons] at hh
    change 7::paddedScan G 1 0 ((13+u)%10) 8=V.tail++[16] at hh
    simpa only [hm] using hh
  have hVNe : V.tail≠[] := by
    intro hNil
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull
    have hBad : (7 : Nat)=16 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    exact (by decide : ¬(7 : Nat)=16) hBad
  obtain ⟨v,J,hVShape⟩ := List.exists_cons_of_ne_nil hVNe
  have hVHead : v=7 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull
    simpa only [hVShape,List.cons_append,List.headD_cons] using hh.symm
  have hVWord0 : V.tail=7::J := by simpa only [hVHead] using hVShape
  have hJCanonical : J=C := by
    simpa only [List.tail_cons] using (congrArg List.tail hVWord0).symm
  have hVWord : V.tail=7::C :=
    hVWord0.trans (congrArg (fun L : List Nat => 7::L) hJCanonical)
  have hMap32 : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=C++[16] := by
    have hh := congrArg List.tail hFull
    simpa only [hVWord,List.cons_append,List.tail_cons,G,u] using hh
  have hAState : Terminal16State (A++[10]) 8 := by
    have hh := hEarly.tail31_state
    rw [hWWord,List.cons_append] at hh
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (A++[10]) 8 16 hh (by decide) (by decide)
  obtain ⟨T0,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW27,hImage28,hT0,
      hLength28,hs,hTState,h28Frame,h28Exact⟩ :=
    hCarry.earlier.earlier.late X hThree
  have hTCanonical : T0=T := hDrop29.symm
  have hT : bounded T :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hTCanonical) hT0
  have hTState0 : Terminal16State (T0++[10,13]) 7 := by
    simpa only [hOld.phase27_zero,Nat.add_zero] using hTState
  have hTStateSeven : Terminal16State (T++[10,13]) 7 :=
    Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++[10,13]) 7)
      hTCanonical) hTState0
  have hPredecessor := same_phase30_phase32_b_predecessor T A C
    hT hA hC hOld.phase30_image_bounded hG
    hTStateSeven hAState hOld.phase29_one hAr hCr
    hOld.phase30_following_map hMap32
  have hTarget : T=10::T.tail ∨ T=15::T.tail := by
    rcases hPredecessor.2.alternatives with hTen|hFifteen
    · exact Or.inl hTen.1
    · exact Or.inr hFifteen.1
  have hSelected := original_phase24_phase28_b_fifteen Q B hCarry X hThree
    hOld.phase21_one hOld.phase27_zero hTarget
  have hFifteen :
      T=15::T.tail ∧ exitCarry T.tail.reverse 1=0 ∧
      exitCarry (aligned T 0 1).reverse 0=1 ∧
      aligned T 0 1=10::aligned T.tail 1 1 ∧
      Terminal16State (T.tail++[10,13]) 8 ∧
      paddedScan (aligned T.tail 1 1) 1 0
        (exitCarry (aligned T.tail 1 1).reverse 0) 2=A.tail := by
    rcases hPredecessor.2.alternatives with hTen|hFifteen
    · have hBad : (10 : Nat)=15 := by
        have hh := congrArg (fun L : List Nat => L.headD 0)
          (hTen.1.symm.trans hSelected.phase24_28.word29)
        simpa only [List.headD_cons] using hh
      exact False.elim ((by decide : ¬(10 : Nat)=15) hBad)
    · exact hFifteen
  exact {
    earlier := hOld
    phase32 := hPredecessor.1
    phase30 := hPredecessor.2
    phase24_28 := hSelected
    selected_phase30 := hFifteen }

#print axioms original_phase24_phase28_b_fifteen
#print axioms closing_b581_row107_u9_seven_d_b_earlier_fifteen_physical
end B581Row107U9SevenDBEarlierFifteenPhysical
end UniformCapLeftTailDynamics
