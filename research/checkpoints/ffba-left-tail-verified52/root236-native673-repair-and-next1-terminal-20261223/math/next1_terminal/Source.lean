import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFortyFiveSevenOneLength

/-! The SAME actual next1 ten-arm source has a complete terminal pullback.
The original phase40 terminal10 and phase42 terminal4 maps remain present.
The full previous physical return is retained. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenLaterSources
open PhaseFortyFortyTwoSevenOneFollowing
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyOneFortyThreeSevenOneTerminalSources

/-- Reuse the accepted complete aligned-terminal identity at the two
new selected output values. No independent carry realization is asserted. -/
private theorem aligned_two_eleven_preimages
    (a x j : Nat) (ha : a≤18) (hx : x≤1)
    (hout : (a+x)/10=1)
    (hj : j=(a+x)%10+(a+1)%10) :
    (j=2 → a=10 ∧ x=1) ∧ (j=11 → a=15 ∧ x=0) := by
  have hlin := ffba_next1_tail_aligned_linear a x ha hx hout
  simp only [←hj] at hlin
  clear hout hj
  refine ⟨?_,?_⟩
  all_goals
    intro hv
    rcases hlin with ⟨ha9,hx1,hj0⟩ | ⟨ha10,hjline⟩
    · omega
    · omega

/-- The arbitrary initial pad does not replace the true terminal cell.
The complete phase42 equation is used on the same bounded aligned word. -/
theorem seven_one_phase42_terminal_source_cut
    (C H R : List Nat) (r : Nat)
    (hC : bounded C) (hCne : C≠[]) (hCf : exitCarry C 0=1)
    (hHword : H=aligned C 0 1) (hH : bounded H)
    (hmap : sevenOnePhase42Residual H r=R++[4]) :
    JTerminalSources C H := by
  obtain ⟨A,a,hCa⟩ := ffba_next1_tail_split_last C hCne
  have hA : bounded A := by
    intro c hc
    apply hC c
    rw [hCa]
    exact List.mem_append.mpr (Or.inl hc)
  have ha : a≤18 := by
    apply hC a
    rw [hCa]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let x := exitCarry A 0
  have hx : x≤1 := exit_bound A 0 (by decide) hA
  have hport : (a+x)/10=1 := by
    rw [hCa,exit_append] at hCf
    simpa only [exitCarry,x] using hCf
  have hahi : (a+1)/10=1 := by omega
  let j := (a+x)%10+(a+1)%10
  let H0 := aligned A 0 1
  have hHsplit : H=H0++[j] := by
    rw [hHword,hCa,ffba_next1_tail_aligned_last,hahi]
  have hH0 : bounded H0 := by
    intro c hc
    apply hH c
    rw [hHsplit]
    exact List.mem_append.mpr (Or.inl hc)
  have hj : j≤18 := by
    apply hH j
    rw [hHsplit]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let y := exitCarry H0 1
  have hy : y≤1 := exit_bound H0 1 (by decide) hH0
  have hlast : 2+(j+y)/10+j%10=4 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hmap
    rw [hHsplit] at hh
    simpa only [sevenOnePhase42Residual,paddedScan,ffba_next1_tail_full_zip_last,
      List.getLastD_concat,exit_append,exitCarry,Nat.add_zero,y] using hh
  have hcases := ffba_next1_tail_terminal4 j y hj hy hlast
  have hpre := aligned_two_eleven_preimages a x j ha hx hport rfl
  change H=aligned A 0 1++[j] at hHsplit
  rcases hcases with hj2 | hj11
  · obtain ⟨ha10,hx1⟩ := hpre.1 hj2
    refine Or.inl ⟨A,hA,?_,?_,?_⟩
    · simpa only [ha10] using hCa
    · simpa only [x] using hx1
    · simpa only [hj2] using hHsplit
  · obtain ⟨ha15,hx0⟩ := hpre.2 hj11
    refine Or.inr ⟨A,hA,?_,?_,?_⟩
    · simpa only [ha15] using hCa
    · simpa only [x] using hx0
    · simpa only [hj11] using hHsplit

abbrev SevenOneEarlyTerminalTrace (Q : Nat → List Nat) : Prop :=
  ∃ (Y C H R : List Nat) (r : Nat),
    bounded Y ∧ bounded C ∧ 3≤C.length ∧ exitCarry C 0=1 ∧
    r=exitCarry C.reverse 1 ∧ r≤1 ∧
    H=aligned C 0 1 ∧ bounded H ∧
    Q 40=2::14::1::7::15::2::Y ∧
    Q 41=10::7::6::8::13::8::C ∧
    Q 42=1::15::12::17::6::(17+r)::H ∧
    Q 43=6::7::9::11::14::(14+r)::R ∧
    bounded R ∧ exitCarry R 1=0 ∧ R.length=C.length ∧
    elevenFollowingPhase40 2 Y=C++[10] ∧
    sevenOnePhase42Residual H r=R++[4] ∧ JTerminalSources C H

/-- Q42 identifies the complete H and its actual reflected port. This
joins the terminal cut to the C in the original Q41 word, without assuming
that the aligned operation is injective. The whole current trace remains. -/
theorem seven_one_actual_early_terminal_cut
    (Q : Nat → List Nat) (W : List Nat)
    (hCurrent : SevenOneFortyFiveFollowingBounds Q W)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10)
    (hNine : 9≤(Q 43).length) :
    SevenOneFortyFiveFollowingBounds Q W ∧ SevenOneEarlyTerminalTrace Q := by
  have hSaved := hCurrent
  obtain ⟨v,Z,Y,C,hW,hZ,hv,hYdef,hY,h40word,h41word,hC,hCne,hCf,
    h40map,hCr,h42early,h38v,h39v,h40v,h42head⟩ := hCurrent.1.2 hTen
  obtain ⟨C',H,R,T,S,r,q,z,w,hC',hCne',hCf',hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  have hJoinH := congrArg (fun L : List Nat => L.drop 6)
    (h42word.symm.trans h42early)
  change H=aligned C 0 1 at hJoinH
  have hJoinPort := congrArg (fun L : List Nat =>
      L.tail.tail.tail.tail.tail.headD 0) (h42word.symm.trans h42early)
  change 17+r=17+exitCarry C.reverse 1 at hJoinPort
  have hrC : r=exitCarry C.reverse 1 := Nat.add_left_cancel hJoinPort
  have hHC : H.length=C.length := by
    rw [hJoinH]
    exact PhaseFourteenThirtySmallOnePrefixInverse.aligned_length C 0 1
  have hRthree : 3≤R.length := by
    have hlen := hNine
    rw [h43word] at hlen
    simp only [List.length_cons] at hlen
    omega
  have hCthree : 3≤C.length := by
    simpa only [hRlen,hHC] using hRthree
  have hRC : R.length=C.length := hRlen.trans hHC
  have hcut := seven_one_phase42_terminal_source_cut C H R r
    hC hCne hCf hJoinH hH h42Residual
  exact ⟨hSaved,Y,C,H,R,r,hY,hC,hCthree,hCf,hrC,hr,hJoinH,hH,
    h40word,h41word,h42word,h43word,hR,hRf,hRC,h40map,h42Residual,hcut⟩

theorem seven_one_early_terminal_actual_last_cells
    (Q : Nat → List Nat) (hTrace : SevenOneEarlyTerminalTrace Q) :
    ((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
    ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11) := by
  obtain ⟨Y,C,H,R,r,hY,hC,hCthree,hCf,hrdef,hr,hHdef,hH,
    h40word,h41word,h42word,h43word,hR,hRf,hRC,h40map,h42map,hcut⟩ := hTrace
  rcases hcut with ⟨A,hA,hC10,hAf,hH2⟩ | ⟨A,hA,hC15,hAf,hH11⟩
  · have h41split : Q 41=(10::7::6::8::13::8::A)++[10] := by
      simpa only [hC10,List.cons_append] using h41word
    have h42split : Q 42=(1::15::12::17::6::(17+r)::aligned A 0 1)++[2] := by
      simpa only [hH2,List.cons_append] using h42word
    exact Or.inl ⟨by simp only [h41split,List.getLastD_concat],
      by simp only [h42split,List.getLastD_concat]⟩
  · have h41split : Q 41=(10::7::6::8::13::8::A)++[15] := by
      simpa only [hC15,List.cons_append] using h41word
    have h42split : Q 42=(1::15::12::17::6::(17+r)::aligned A 0 1)++[11] := by
      simpa only [hH11,List.cons_append] using h42word
    exact Or.inr ⟨by simp only [h41split,List.getLastD_concat],
      by simp only [h42split,List.getLastD_concat]⟩

theorem returning_phase39_seven_one_early_terminal_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11))) := by
  have hKeep := returning_phase39_seven_one_phase42_length Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen
  have hTrace := (seven_one_actual_early_terminal_cut Q W
    hKeep.1.1.1.1.1 hTen (hKeep.2 hTen).2).2
  exact ⟨hTrace,seven_one_early_terminal_actual_last_cells Q hTrace⟩

#print axioms seven_one_phase42_terminal_source_cut
#print axioms seven_one_actual_early_terminal_cut
#print axioms seven_one_early_terminal_actual_last_cells
#print axioms returning_phase39_seven_one_early_terminal_cut

end PhaseFortyOneFortyThreeSevenOneTerminalSources
end UniformCapLeftTailDynamics
