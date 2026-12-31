import Lean
import P196.Actual196FirstGrowingOneSixteenTwelveEightScalar
import P196.Actual196FirstGrowingOneSixteenTwelveCoupling

/-!
Keep the complete SAME incoming and original successor frames.
The I8=8 survivor forces its full eighth row and the original S fields
S5=7, S6=4, S7=1, S8<=1. This does not exclude the surviving history.
The previously proved seventh alternatives and initial ports are reused.
-/
namespace Actual196FirstGrowingOneSixteenTwelveEightCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveEightScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "oneTwelveEightScalar%" n:ident : term => do
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingOneSixteenTwelveEightScalar
    (`Actual196FirstGrowingOneSixteenTwelveEightScalar ++ n.getId)))

theorem second_eighth_full_successor
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=12) (hi8 : I 8=8) :
    FirstGrowingEighthFrame L N M V 1 I H G F E A P C ∧
    OneOriginalSuccessorFrame V W C B D R S ∧
    H 8=18 ∧ G 8=16 ∧ F 8=13 ∧ E 8=7 ∧ A 8=11 ∧ P 8=6 ∧
    C 8=9 ∧ B 8=9 ∧
    DecimalDigits.carry I (L-9)=1 ∧
    DecimalDigits.carry H (L-9)=0 ∧
    DecimalDigits.carry G (L-9)=0 ∧
    DecimalDigits.carry F (L-9)=1 ∧
    DecimalDigits.carry C (V-9)=1 ∧
    DecimalDigits.carry B (V-9)=1 ∧
    D 6=0 ∧ D 7=0 ∧ D 8=0 ∧
    R 5=12 ∧ R 6=1 ∧ R 7=0 ∧
    S 5=7 ∧ S 6=4 ∧ S 7=1 ∧
    S 8=DecimalDigits.carry D (V-9) ∧ S 8≤1 := by
  have hLN := input.width_EA
  have hNM := input.width_AP
  have hMV := input.width_PC
  obtain ⟨hcases,_hir8,hnext⟩ :=
    one_sixteen_twelve_full_successor_cases L N M V W I H G F E A P C B D R S
      input original hL hi6 hi7 (by omega)
  have hf7 : F 7=6 := by
    rcases hnext with hthree | height
    · have hbad := hthree.1
      omega
    · exact height.2.2.1
  have hsecond :
      H 7=5 ∧ G 7=12 ∧ F 7=6 ∧ E 7=13 ∧ A 7=4 ∧ P 7=12 ∧ C 7=9 ∧ B 7=9 ∧
      DecimalDigits.carry I (L-8)=0 ∧ DecimalDigits.carry H (L-8)=1 ∧
      DecimalDigits.carry G (L-8)=1 ∧ DecimalDigits.carry F (L-8)=1 ∧
      DecimalDigits.carry C (V-8)=1 ∧ DecimalDigits.carry B (V-8)=1 := by
    unfold TwelveSeventhCases at hcases
    rcases hcases with hfirst | hsecond | hthird
    · have hbad := hfirst.2.2.1
      omega
    · exact hsecond
    · have hbad := hthird.2.2.1
      omega
  obtain ⟨hH7,hG7,_hF7,hE7,hA7,hP7,hC7,hB7,
    _hIr8,_hHr8,_hGr8,hFr8,hCr8,hBr8⟩ := hsecond
  obtain ⟨loC6,backB6⟩ :=
    (oneTwelveCouplingPrior% one_original_initial_ports) V W C B D R S original
  have bitC7 := (oneTwelveCouplingPrior% back_bit) C V 7 input.admissible_C
  have bitB7 := (oneTwelveCouplingPrior% back_bit) B V 7 original.admissible_B
  have bitP6 := (oneTwelveCouplingPrior% back_bit) P M 6 input.admissible_P
  have mapPC6 := (oneTwelveCouplingPrior% growing_cell) M V 6 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 6=SevenColumn.lowDigit (P 6) (DecimalDigits.carry P 6)+
    SevenColumn.lowDigit (P 5) (DecimalDigits.carry P (M-6)) at mapPC6
  rw [input.low_P_six,input.previous_P] at mapPC6
  simp only [Nat.reduceAdd] at mapPC6
  have hc6bound : C 6≤12 := by
    unfold SevenColumn.lowDigit at mapPC6
    omega
  have revC6 := (positiveBoundaryAccepted% reverse_frame) C V 6
    input.admissible_C (by omega)
  have revB6 := (positiveBoundaryAccepted% reverse_frame) B V 6
    original.admissible_B (by omega)
  simp only [Nat.reduceAdd] at revC6 revB6
  rw [input.back_C_six] at revC6
  rw [backB6] at revB6
  have mapCB6 := (oneTwelveCouplingPrior% nongrowing_cell) V 6 C B
    original.admissible_C (by omega) original.mode_C original.map_CB
  simp only [Nat.reduceAdd] at mapCB6
  rw [loC6] at mapCB6
  obtain ⟨hC6,hB6,_hCr7,hBr7⟩ :=
    (oneTwelveEightScalar% small_source_two_reverse_ones)
      (C 6) (B 6) (DecimalDigits.carry C (V-7)) (DecimalDigits.carry B (V-7))
      hc6bound bitC7 bitB7 revC6 mapCB6 revB6
  have loC7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    simp only [hC6,loC6,Nat.add_zero,Nat.reduceDiv]
  have loC8 : DecimalDigits.carry C 8=0 := by
    change (C 7+DecimalDigits.carry C 7)/10=0
    simp only [hC7,loC7,Nat.add_zero,Nat.reduceDiv]
  have loI8 : DecimalDigits.carry I 8=1 := by
    change (I 7+DecimalDigits.carry I 7)/10=1
    rw [hi7]
    have hb := DecimalDigits.carry_bounded I L input.admissible_I.2.2.1 7 (by omega)
    omega
  have loH8 : DecimalDigits.carry H 8=0 := by
    change (H 7+DecimalDigits.carry H 7)/10=0
    rw [hH7]
    have hb := DecimalDigits.carry_bounded H L input.admissible_H.2.2.1 7 (by omega)
    omega
  have loG8 : DecimalDigits.carry G 8=1 := by
    change (G 7+DecimalDigits.carry G 7)/10=1
    rw [hG7]
    have hb := DecimalDigits.carry_bounded G L input.admissible_G.2.2.1 7 (by omega)
    omega
  have loF8 : DecimalDigits.carry F 8=0 := by
    change (F 7+DecimalDigits.carry F 7)/10=0
    rw [hf7]
    have hb := DecimalDigits.carry_bounded F L input.admissible_F.2.2.1 7 (by omega)
    omega
  have loE8 : DecimalDigits.carry E 8=1 := by
    change (E 7+DecimalDigits.carry E 7)/10=1
    rw [hE7]
    have hb := DecimalDigits.carry_bounded E L input.admissible_E.2.2.1 7 (by omega)
    omega
  have loA8 : DecimalDigits.carry A 8=0 := by
    change (A 7+DecimalDigits.carry A 7)/10=0
    rw [hA7]
    have hb := DecimalDigits.carry_bounded A N input.admissible_A.2.2.1 7 (by omega)
    omega
  have loP8 : DecimalDigits.carry P 8=1 := by
    change (P 7+DecimalDigits.carry P 7)/10=1
    rw [hP7]
    have hb := DecimalDigits.carry_bounded P M input.admissible_P.2.2.1 7 (by omega)
    omega
  have bitI9 := (oneTwelveCouplingPrior% back_bit) I L 9 input.admissible_I
  have bitH9 := (oneTwelveCouplingPrior% back_bit) H L 9 input.admissible_H
  have bitG9 := (oneTwelveCouplingPrior% back_bit) G L 9 input.admissible_G
  have bitF9 := (oneTwelveCouplingPrior% back_bit) F L 9 input.admissible_F
  have bitE9 := (oneTwelveCouplingPrior% back_bit) E L 9 input.admissible_E
  have bitA9 := (oneTwelveCouplingPrior% back_bit) A N 9 input.admissible_A
  have bitP9 := (oneTwelveCouplingPrior% back_bit) P M 9 input.admissible_P
  have bitC9 := (oneTwelveCouplingPrior% back_bit) C V 9 input.admissible_C
  have bitB9 := (oneTwelveCouplingPrior% back_bit) B V 9 original.admissible_B
  have revF8 := (positiveBoundaryAccepted% reverse_frame) F L 8
    input.admissible_F (by omega)
  simp only [Nat.reduceAdd] at revF8
  have revE8 := (positiveBoundaryAccepted% reverse_frame) E L 8
    input.admissible_E (by omega)
  simp only [Nat.reduceAdd] at revE8
  have revA8 := (positiveBoundaryAccepted% reverse_frame) A N 8
    input.admissible_A (by omega)
  simp only [Nat.reduceAdd] at revA8
  have revP8 := (positiveBoundaryAccepted% reverse_frame) P M 8
    input.admissible_P (by omega)
  simp only [Nat.reduceAdd] at revP8
  have revC8 := (positiveBoundaryAccepted% reverse_frame) C V 8
    input.admissible_C (by omega)
  simp only [Nat.reduceAdd] at revC8
  have revB8 := (positiveBoundaryAccepted% reverse_frame) B V 8
    original.admissible_B (by omega)
  simp only [Nat.reduceAdd] at revB8
  rw [hFr8] at revF8
  rw [hCr8] at revC8
  rw [hBr8] at revB8
  have mapIH8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  simp only [Nat.reduceAdd] at mapIH8
  rw [loI8,hi8] at mapIH8
  have mapHG8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 H G
    input.admissible_H (by omega) input.mode_H input.map_HG
  simp only [Nat.reduceAdd] at mapHG8
  rw [loH8] at mapHG8
  have mapGF8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 G F
    input.admissible_G (by omega) input.mode_G input.map_GF
  simp only [Nat.reduceAdd] at mapGF8
  rw [loG8] at mapGF8
  have mapFE8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 F E
    input.admissible_F (by omega) input.mode_F input.map_FE
  simp only [Nat.reduceAdd] at mapFE8
  rw [loF8] at mapFE8
  have mapCB8 := (oneTwelveCouplingPrior% nongrowing_cell) V 8 C B
    original.admissible_C (by omega) original.mode_C original.map_CB
  simp only [Nat.reduceAdd] at mapCB8
  rw [loC8] at mapCB8
  have mapEA8 := (oneTwelveCouplingPrior% growing_cell) L N 8 E A
    input.admissible_E input.width_EA (by omega) (by decide) input.mode_E input.map_EA
  simp only [Nat.reduceSub] at mapEA8
  rw [loE8,hE7,←revE8] at mapEA8
  have mapAP8 := (oneTwelveCouplingPrior% growing_cell) N M 8 A P
    input.admissible_A input.width_AP (by omega) (by decide) input.mode_A input.map_AP
  simp only [Nat.reduceSub] at mapAP8
  rw [loA8,hA7,←revA8] at mapAP8
  have mapPC8 := (oneTwelveCouplingPrior% growing_cell) M V 8 P C
    input.admissible_P input.width_PC (by omega) (by decide) input.mode_P input.map_PC
  simp only [Nat.reduceSub] at mapPC8
  rw [loP8,hP7,←revP8] at mapPC8
  obtain ⟨hH8,hG8,hF8,hE8,hA8,hP8,hC8,hB8,hIr9,hHr9,hGr9,hFr9,hCr9,hBr9⟩ :=
    second_eighth_values (H 8) (G 8) (F 8) (E 8) (A 8) (P 8) (C 8) (B 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
      (DecimalDigits.carry E (L-9)) (DecimalDigits.carry A (N-9))
      (DecimalDigits.carry P (M-9)) (DecimalDigits.carry C (V-9))
      (DecimalDigits.carry B (V-9))
      bitI9 bitH9 bitG9 bitF9 bitE9 bitA9 bitP9 bitC9 bitB9
      (input.admissible_E.2.2.1 8 (by omega))
      mapIH8 mapHG8 mapGF8 revF8 mapFE8 mapEA8 mapAP8 mapPC8 revC8 mapCB8 revB8
  have pC0 : C 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_C
  have pC1 : C 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_C
  have pC2 : C 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_C
  have pC3 : C 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_C
  have pC4 : C 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_C
  have loC5 : DecimalDigits.carry C 5=0 := by
    simp only [DecimalDigits.carry,pC0,pC1,pC2,pC3,pC4,Nat.reduceAdd,Nat.reduceDiv]
  have pB0 : B 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_B
  have pB1 : B 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_B
  have pB2 : B 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_B
  have pB3 : B 3=8 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_B
  have pB4 : B 4=10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_B
  have loB5 : DecimalDigits.carry B 5=1 := by
    simp only [DecimalDigits.carry,pB0,pB1,pB2,pB3,pB4,Nat.reduceAdd,Nat.reduceDiv]
  have pD0 : D 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_D
  have pD1 : D 1=17 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_D
  have pD2 : D 2=8 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_D
  have pD3 : D 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_D
  have pD4 : D 4=1 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_D
  have loD5 : DecimalDigits.carry D 5=0 := by
    simp only [DecimalDigits.carry,pD0,pD1,pD2,pD3,pD4,Nat.reduceAdd,Nat.reduceDiv]
  have pR0 : R 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_R
  have pR1 : R 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_R
  have pR2 : R 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_R
  have pR3 : R 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_R
  have pR4 : R 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_R
  have loR5 : DecimalDigits.carry R 5=0 := by
    simp only [DecimalDigits.carry,pR0,pR1,pR2,pR3,pR4,Nat.reduceAdd,Nat.reduceDiv]
  have pC5 : C 5=8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) original.prefix_C
  have hB5 : B 5=17 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 5 C B
      original.admissible_C (by omega) original.mode_C original.map_CB
    simpa only [Nat.reduceAdd,pC5,loC5,original.back_C_six,
      SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using he
  have hD5 : D 5=16 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 5 B D
      original.admissible_B (by omega) original.mode_B original.map_BD
    simpa only [Nat.reduceAdd,hB5,loB5,backB6,
      SevenColumn.lowDigit,Nat.reduceMod] using he
  have loB6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    simp only [hB5,loB5,Nat.reduceAdd,Nat.reduceDiv]
  have loB7 : DecimalDigits.carry B 7=1 := by
    change (B 6+DecimalDigits.carry B 6)/10=1
    simp only [hB6,loB6,Nat.reduceAdd,Nat.reduceDiv]
  have loB8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    simp only [hB7,loB7,Nat.reduceAdd,Nat.reduceDiv]
  have hD6 : D 6=0 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 6 B D
      original.admissible_B (by omega) original.mode_B original.map_BD
    simpa only [Nat.reduceAdd,hB6,loB6,hBr7,
      SevenColumn.lowDigit,Nat.reduceMod] using he
  have hD7 : D 7=0 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 7 B D
      original.admissible_B (by omega) original.mode_B original.map_BD
    simpa only [Nat.reduceAdd,hB7,loB7,hBr8,
      SevenColumn.lowDigit,Nat.reduceMod] using he
  have hD8 : D 8=0 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 8 B D
      original.admissible_B (by omega) original.mode_B original.map_BD
    simpa only [Nat.reduceAdd,hB8,loB8,hBr9,
      SevenColumn.lowDigit,Nat.reduceMod] using he
  have backD6 : DecimalDigits.carry D (V-6)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) D V 6
      original.admissible_D (by omega)
    simp only [Nat.reduceAdd,hD6] at he
    have hb := (oneTwelveCouplingPrior% back_bit) D V 7 original.admissible_D
    unfold SevenColumn.carry at he
    omega
  have backD7 : DecimalDigits.carry D (V-7)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) D V 7
      original.admissible_D (by omega)
    simp only [Nat.reduceAdd,hD7] at he
    have hb := (oneTwelveCouplingPrior% back_bit) D V 8 original.admissible_D
    unfold SevenColumn.carry at he
    omega
  have backD8 : DecimalDigits.carry D (V-8)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) D V 8
      original.admissible_D (by omega)
    simp only [Nat.reduceAdd,hD8] at he
    have hb := (oneTwelveCouplingPrior% back_bit) D V 9 original.admissible_D
    unfold SevenColumn.carry at he
    omega
  have bitD9 := (oneTwelveCouplingPrior% back_bit) D V 9 original.admissible_D
  have loD6 : DecimalDigits.carry D 6=1 := by
    change (D 5+DecimalDigits.carry D 5)/10=1
    simp only [hD5,loD5,Nat.reduceAdd,Nat.reduceDiv]
  have loD7 : DecimalDigits.carry D 7=0 := by
    change (D 6+DecimalDigits.carry D 6)/10=0
    simp only [hD6,loD6,Nat.reduceAdd,Nat.reduceDiv]
  have loD8 : DecimalDigits.carry D 8=0 := by
    change (D 7+DecimalDigits.carry D 7)/10=0
    simp only [hD7,loD7,Nat.reduceAdd,Nat.reduceDiv]
  have hR5 : R 5=12 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 5 D R
      original.admissible_D (by omega) original.mode_D original.map_DR
    simpa only [Nat.reduceAdd,hD5,loD5,backD6,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] using he
  have hR6 : R 6=1 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 6 D R
      original.admissible_D (by omega) original.mode_D original.map_DR
    simpa only [Nat.reduceAdd,hD6,loD6,backD7,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] using he
  have hR7 : R 7=0 := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 7 D R
      original.admissible_D (by omega) original.mode_D original.map_DR
    simpa only [Nat.reduceAdd,hD7,loD7,backD8,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] using he
  have hR8 : R 8=DecimalDigits.carry D (V-9) := by
    have he := (oneTwelveCouplingPrior% nongrowing_cell) V 8 D R
      original.admissible_D (by omega) original.mode_D original.map_DR
    simp only [Nat.reduceAdd,hD8,loD8,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.reduceMod] at he
    omega
  have backR5 : DecimalDigits.carry R (V-5)=1 := by
    have he := (positiveBoundaryAccepted% reverse_frame) R V 5
      original.admissible_R (by omega)
    simp only [Nat.reduceAdd,hR5] at he
    have hb := (oneTwelveCouplingPrior% back_bit) R V 6 original.admissible_R
    unfold SevenColumn.carry at he
    omega
  have backR6 : DecimalDigits.carry R (V-6)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) R V 6
      original.admissible_R (by omega)
    simp only [Nat.reduceAdd,hR6] at he
    have hb := (oneTwelveCouplingPrior% back_bit) R V 7 original.admissible_R
    unfold SevenColumn.carry at he
    omega
  have backR7 : DecimalDigits.carry R (V-7)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) R V 7
      original.admissible_R (by omega)
    simp only [Nat.reduceAdd,hR7] at he
    have hb := (oneTwelveCouplingPrior% back_bit) R V 8 original.admissible_R
    unfold SevenColumn.carry at he
    omega
  have backR8 : DecimalDigits.carry R (V-8)=0 := by
    have he := (positiveBoundaryAccepted% reverse_frame) R V 8
      original.admissible_R (by omega)
    simp only [Nat.reduceAdd,hR8] at he
    have hb := (oneTwelveCouplingPrior% back_bit) R V 9 original.admissible_R
    unfold SevenColumn.carry at he
    omega
  have loR6 : DecimalDigits.carry R 6=1 := by
    change (R 5+DecimalDigits.carry R 5)/10=1
    simp only [hR5,loR5,Nat.reduceAdd,Nat.reduceDiv]
  have loR7 : DecimalDigits.carry R 7=0 := by
    change (R 6+DecimalDigits.carry R 6)/10=0
    simp only [hR6,loR6,Nat.reduceAdd,Nat.reduceDiv]
  have loR8 : DecimalDigits.carry R 8=0 := by
    change (R 7+DecimalDigits.carry R 7)/10=0
    simp only [hR7,loR7,Nat.reduceAdd,Nat.reduceDiv]
  have hS5 : S 5=7 := by
    have he := (oneTwelveCouplingPrior% growing_cell) V W 5 R S
      original.admissible_R original.width_RS (by omega) (by decide)
      original.mode_R original.map_RS
    simpa only [Nat.reduceSub,hR5,pR4,loR5,backR5,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] using he
  have hS6 : S 6=4 := by
    have he := (oneTwelveCouplingPrior% growing_cell) V W 6 R S
      original.admissible_R original.width_RS (by omega) (by decide)
      original.mode_R original.map_RS
    simpa only [Nat.reduceSub,hR6,hR5,loR6,backR6,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] using he
  have hS7 : S 7=1 := by
    have he := (oneTwelveCouplingPrior% growing_cell) V W 7 R S
      original.admissible_R original.width_RS (by omega) (by decide)
      original.mode_R original.map_RS
    simpa only [Nat.reduceSub,hR7,hR6,loR7,backR7,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] using he
  have hS8 : S 8=DecimalDigits.carry D (V-9) := by
    have he := (oneTwelveCouplingPrior% growing_cell) V W 8 R S
      original.admissible_R original.width_RS (by omega) (by decide)
      original.mode_R original.map_RS
    simp only [Nat.reduceSub,hR8,hR7,loR8,backR8,
      SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at he
    omega
  exact ⟨input,original,hH8,hG8,hF8,hE8,hA8,hP8,hC8,hB8,
    hIr9,hHr9,hGr9,hFr9,hCr9,hBr9,hD6,hD7,hD8,hR5,hR6,hR7,
    hS5,hS6,hS7,hS8,by omega⟩

end Actual196FirstGrowingOneSixteenTwelveEightCoupling

#print axioms Actual196FirstGrowingOneSixteenTwelveEightCoupling.second_eighth_full_successor
