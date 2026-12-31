import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDBEarlierFifteenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DBEarlierPositiveTwentyCoupling

/-! Attach the positive phase20/22/24/26/28 coupling to the SAME original
B-row carrier. The phase20 carry remains distinct from phase23 carry.
All original guards, complete records, canonical tails and literal states
are retained. SOURCE_ONLY_NOT_COMPILED. -/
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
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDBEarlierFifteenPhysical
open B581DBEarlierPositiveTwentyCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDBEarlierPositivePhysical

structure OriginalDBEarlierPositiveCutData (Q : Nat → List Nat) : Prop where
  earlier : OriginalDBFifteenCutData Q
  coupled : EarlierPositiveHeadsData
    (((Q 19).drop 11).tail) (((Q 21).drop 11).tail)
    ((Q 23).drop 10) ((Q 25).drop 10)
    (((Q 27).drop 9).tail) (((Q 29).drop 9).tail)
    (exitCarry (((Q 19).drop 11).tail).reverse 0)
  word19 : (Q 19).drop 11=13::((Q 19).drop 11).tail
  word21 : (Q 21).drop 11=13::((Q 21).drop 11).tail

/-- The existing original carrier supplies every raw input on the same
canonical words. No independent phase20 or phase23 port is assumed. -/
theorem original_b_earlier_positive_heads
    (Q : Nat → List Nat) (B : List Nat)
    (hCarry : U9SevenPhaseTwentyEightCarryOriginalData Q B)
    (X : List Nat)
    (hThree : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X)
    (hOld : OriginalDBFifteenCutData Q) :
    OriginalDBEarlierPositiveCutData Q := by
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let W := (Q 27).drop 9
  let T29 := (Q 29).drop 9
  let F := W.tail
  let N := T29.tail
  let q21 := exitCarry ((Q 21).drop 11).reverse 1
  let t23 := exitCarry U.reverse 1
  let r25 := exitCarry R.reverse 0
  let u26 := exitCarry (aligned R 0 0).reverse 0
  have hQ : q21=1 := hOld.earlier.phase21_one
  have hFifteen := hOld.phase24_28.phase24_28
  have hT23 : t23=1 := hFifteen.phase23_one
  have hR25 : r25=0 := hFifteen.phase25_zero
  obtain ⟨S,hQ25,hq,ht23,hr25,hu26,hQ27,hDrop27,hTake27,hU,hR,hI26,hSBound,
      hLength24,hLength26,hRState,h24Frame,h24Exact,hSState,h26Frame,h26Exact⟩ :=
    hCarry.earlier.earlier.earlier.late X hThree
  obtain ⟨T0,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW,hI28,hT0,
      hLength28,hs,hTState,h28Frame,h28Exact⟩ :=
    hCarry.earlier.earlier.late X hThree
  obtain ⟨U0,R0,h19Reverse,hq24,hQ23,hDrop23,hU0,hState23,
      h22Frame,h22Exact,hQ25Old,hDrop25,hR0,hLength24Old,htOld,
      hState25Old,h24FrameOld,h24ExactOld⟩ :=
    hCarry.earlier.earlier.earlier.earlier.late X hThree
  obtain ⟨N18,T19,C21,y,hN18Word,hT19Word,hC21Word,hT19,hT19Image,hC21,
      ht18,he20,hv20,h19Port,hComplement,h20Cases,h18Frame,h18Exact,h20Exact⟩ :=
    hCarry.earlier.earlier.earlier.earlier.earlier.late X hThree
  let e20 := exitCarry T19.reverse 0
  have hN18Zero : exitCarry N18.reverse 1=0 := by
    have hh := hComplement
    change q21+exitCarry N18.reverse 1=1 at hh
    rw [hQ] at hh
    omega
  have hY : y=12+e20 := by
    have hh := h20Cases
    unfold SevenPhaseTwentyHeadCases at hh
    rw [hN18Zero] at hh
    omega
  have hWord19 : (Q 19).drop 11=13::T19 := by
    simpa only [hN18Zero,Nat.add_zero] using hT19Word
  have hWord21 : (Q 21).drop 11=(12+e20)::C21 := by
    simpa only [hY] using hC21Word
  have hT19Canonical : T19=((Q 19).drop 11).tail := by
    simpa only [List.tail_cons] using (congrArg List.tail hWord19).symm
  have hC21Canonical : C21=((Q 21).drop 11).tail := by
    simpa only [List.tail_cons] using (congrArg List.tail hWord21).symm
  have hFCanonical : F=(Q 27).drop 10 := by
    have hh := congrArg List.tail hBridge
    change F=((u9SevenPhaseTwentySevenPrefix q21 t23 r25 u26).drop 9++
      (Q 27).drop 10).tail at hh
    simpa only [u9SevenPhaseTwentySevenPrefix,List.drop_succ_cons,
      List.drop_zero,List.cons_append,List.nil_append,List.tail_cons] using hh
  have hSCanonical : S=F := hDrop27.symm.trans hFCanonical.symm
  have hUCanonical : U0=U := hDrop23.symm
  have hMap18 : paddedScan (aligned N18 0 1) 1 0
      (5+exitCarry (aligned N18 0 1).reverse 0) 2=T19++[4] := by
    simpa only [hN18Zero,Nat.add_zero] using h18Exact
  have hState19 : Terminal16State (T19++[4,10]) 6 := by
    have hh := padded_terminal16_state (aligned N18 0 1) (T19++[4])
      1 0 (5+exitCarry (aligned N18 0 1).reverse 0) 2 6
      h18Frame.image_bounded (by decide) (by decide) (by decide)
      (by omega) hMap18.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have h20Div : (7+2*exitCarry N18.reverse 1+e20+1)/10=0 := by
    rw [hN18Zero]
    have he : e20≤1 := he20
    omega
  have hMap20 : paddedScan (aligned T19 1 0) 0 0
      ((7+e20+exitCarry (aligned T19 1 0).reverse 0)%10) 8=C21++[16] := by
    have hh := h20Exact
    change paddedScan (aligned T19 1 0)
      ((7+2*exitCarry N18.reverse 1+e20+1)/10) 0
      ((7+2*exitCarry N18.reverse 1+e20+
        exitCarry (aligned T19 1 0).reverse 0)%10) 8=C21++[16] at hh
    rw [h20Div,hN18Zero] at hh
    simpa only [Nat.mul_zero,Nat.add_zero] using hh
  have h22Canonical : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (3+q21+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U :=
    h22Exact.trans hUCanonical
  have h22Four : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (4+exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U := by
    simpa only [hQ,Nat.reduceAdd] using h22Canonical
  have hImage22 : bounded (aligned ((12+e20)::C21) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 1 1)) hWord21)
      h22Frame.image_bounded
  have hMap22 : paddedScan (aligned ((12+e20)::C21) 1 1) 0 1
      (4+exitCarry (aligned ((12+e20)::C21) 1 1).reverse 1) 4=U :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 1 1) 0 1
      (4+exitCarry (aligned A 1 1).reverse 1) 4=U) hWord21) h22Four
  have hState23Four : Terminal16State (U0++[13]) 4 := by
    change Terminal16State (U0++[13]) (3+q21) at hState23
    simpa only [hQ,Nat.reduceAdd] using hState23
  have hState23 : Terminal16State (U++[13]) 4 :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (A++[13]) 4)
      hUCanonical) hState23Four
  have hState25 : Terminal16State (R++[4,10]) 4 := by
    change Terminal16State (R++[4,10]) (1+2*q21+t23) at hRState
    simpa only [hQ,hT23,Nat.reduceMul,Nat.reduceAdd] using hRState
  have hMap24 : paddedScan (aligned U 0 1) 1 0
      (3+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] := by
    have hh := hFifteen.phase24_map
    change paddedScan (aligned U 0 1) 1 0
      (2+t23+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] at hh
    simpa only [hT23,Nat.reduceAdd] using hh
  have h26Div : (6+4*q21+2*t23+r25+1)/10=1 := by
    rw [hQ,hT23,hR25] <;> decide
  have h26Mod : (6+4*q21+2*t23+r25+u26)%10=2+u26 := by
    rw [hQ,hT23,hR25]
    omega
  have hMap26 : paddedScan (aligned R 0 0) 1 0
      (2+exitCarry (aligned R 0 0).reverse 0) 8=F++[16] := by
    have hh := h26Exact.trans (congrArg (fun A : List Nat => A++[16]) hSCanonical)
    change paddedScan (aligned R 0 0) ((6+4*q21+2*t23+r25+1)/10) 0
      ((6+4*q21+2*t23+r25+u26)%10) 8=F++[16] at hh
    rw [h26Div,h26Mod] at hh
    exact hh
  obtain ⟨C0,y0,hC0Word,hY0,hC0Bound,hI22Old,hMap22Old,hLower,hUpper⟩ :=
    hOld.phase24_28.phase22
  have hInput : EarlierBData T19 C21 U R F N e20 := {
    bounded19 := hT19
    bounded21_tail := hC21
    bounded23 := hFifteen.bounded23
    bounded25 := hFifteen.bounded25
    bounded27_tail := hFifteen.following27_bounded
    bounded29_tail := fun z hz => hFifteen.bounded29 z (List.mem_of_mem_tail hz)
    image20_bounded := hT19Image
    image22_bounded := hImage22
    image24_bounded := hFifteen.image24_bounded
    image26_bounded := hI26
    image28_bounded := hFifteen.following28_image_bounded
    phase20_bit := he20
    phase19_reverse := rfl
    phase23_reverse := hT23
    phase25_reverse := hR25
    phase27_tail_reverse := hFifteen.following27_reverse
    phase29_tail_reverse := hOld.selected_phase30.2.1
    phase19_state := hState19
    phase23_state := hState23
    phase25_state := hState25
    phase27_tail_state := hFifteen.following27_state
    phase29_tail_state := hOld.selected_phase30.2.2.2.2.1
    phase20_map := hMap20
    phase22_map := hMap22
    phase24_map := hMap24
    phase26_map := hMap26
    phase28_map := hFifteen.following28_map
    source23_lower := hLower
    source23_upper := hUpper }
  have hCut := earlier_b_phase20_positive_heads T19 C21 U R F N e20 hInput
  have hCut19 : EarlierPositiveHeadsData (((Q 19).drop 11).tail) C21 U R F N
      (exitCarry (((Q 19).drop 11).tail).reverse 0) :=
    Eq.mp (congrArg (fun A : List Nat => EarlierPositiveHeadsData A C21 U R F N
      (exitCarry A.reverse 0)) hT19Canonical) hCut
  have hCanonical : EarlierPositiveHeadsData
      (((Q 19).drop 11).tail) (((Q 21).drop 11).tail) U R F N
      (exitCarry (((Q 19).drop 11).tail).reverse 0) :=
    Eq.mp (congrArg (fun C : List Nat => EarlierPositiveHeadsData
      (((Q 19).drop 11).tail) C U R F N
      (exitCarry (((Q 19).drop 11).tail).reverse 0)) hC21Canonical) hCut19
  have hWord21Thirteen : (Q 21).drop 11=13::C21 := by
    have hh := hWord21
    rw [hCut.phase20_one] at hh
    simpa only [Nat.reduceAdd] using hh
  exact {
    earlier := hOld
    coupled := hCanonical
    word19 := hWord19.trans (congrArg (fun A : List Nat => 13::A) hT19Canonical)
    word21 := hWord21Thirteen.trans
      (congrArg (fun C : List Nat => 13::C) hC21Canonical) }

structure U9SevenDBEarlierPositiveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDBEarlierFifteenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      exitCarry ((Q 31).drop 6).tail.tail.reverse 0=0 →
      exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0 →
      OriginalDBEarlierPositiveCutData Q

theorem closing_b581_row107_u9_seven_d_b_earlier_positive_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDBEarlierPositiveOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_b_earlier_fifteen_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hCarry : U9SevenPhaseTwentyEightCarryOriginalData Q B :=
    hKeep.2.2.earlier.phase28.earlier
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hAZero hBZero
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hAZero hBZero
  exact original_b_earlier_positive_heads Q B hCarry X hThree hOld

#print axioms original_b_earlier_positive_heads
#print axioms closing_b581_row107_u9_seven_d_b_earlier_positive_physical
end B581Row107U9SevenDBEarlierPositivePhysical
end UniformCapLeftTailDynamics
