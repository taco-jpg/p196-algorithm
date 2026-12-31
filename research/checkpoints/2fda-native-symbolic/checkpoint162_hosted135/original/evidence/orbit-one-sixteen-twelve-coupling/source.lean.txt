import P196.Actual196FirstGrowingOneSixteenTwelveScalar
import P196.Actual196FirstGrowingOneSixteenFourteenCoupling

/-!
SAME-word seventh/eighth restrictions for v=1, I6=16, I7=12.
The common fifth/sixth extraction is attributed to the preceding fourteen
and eleven consumers. All original words, widths and complete maps remain.
Only the seventh/eighth scalar implications receive new arithmetic credit.
-/
namespace Actual196FirstGrowingOneSixteenTwelveCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenScalar
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "oneTwelveCouplingPrior%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingOneSixteenFourteenCoupling
    (`Actual196FirstGrowingOneSixteenFourteenCoupling ++ n.getId)
  pure (Lean.mkIdent name)

theorem one_sixteen_twelve_full_successor_cases
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=12) (hi8 : I 8≤12) :
    TwelveSeventhCases (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7) (B 7)
      (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
      (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
      (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
      (DecimalDigits.carry C (V-8)) (DecimalDigits.carry B (V-8)) ∧
    DecimalDigits.carry I (L-8)=0 ∧
    ((I 8=3 ∧ DecimalDigits.carry H (L-8)=0 ∧ F 7=4 ∧ E 7=9) ∨
     (I 8=8 ∧ DecimalDigits.carry H (L-8)=1 ∧ F 7=6 ∧ E 7=13)) := by
  have hLN := input.width_EA
  have hNM := input.width_AP
  have hMV := input.width_PC
  obtain ⟨loC6,backB6⟩ := (oneTwelveCouplingPrior% one_original_initial_ports) V W C B D R S original
  have bitsI (j : Nat) : DecimalDigits.carry I (L-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) I L j input.admissible_I
  have bitsH (j : Nat) : DecimalDigits.carry H (L-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) H L j input.admissible_H
  have bitsG (j : Nat) : DecimalDigits.carry G (L-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) G L j input.admissible_G
  have bitsF (j : Nat) : DecimalDigits.carry F (L-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) F L j input.admissible_F
  have bitsE (j : Nat) : DecimalDigits.carry E (L-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) E L j input.admissible_E
  have bitsA (j : Nat) : DecimalDigits.carry A (N-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) A N j input.admissible_A
  have bitsP (j : Nat) : DecimalDigits.carry P (M-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) P M j input.admissible_P
  have bitsC (j : Nat) : DecimalDigits.carry C (V-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) C V j input.admissible_C
  have bitsB (j : Nat) : DecimalDigits.carry B (V-j)<2 :=
    (oneTwelveCouplingPrior% back_bit) B V j original.admissible_B
  have revG6 : SevenColumn.carry (G 6)
      (DecimalDigits.carry G (L-7))=DecimalDigits.carry G (L-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) G L 6
        input.admissible_G (by omega))
  rw [input.back_G_six] at revG6
  have revE6 : SevenColumn.carry (E 6)
      (DecimalDigits.carry E (L-7))=DecimalDigits.carry E (L-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 6
        input.admissible_E (by omega))
  have revA6 : SevenColumn.carry (A 6)
      (DecimalDigits.carry A (N-7))=DecimalDigits.carry A (N-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) A N 6
        input.admissible_A (by omega))
  have revP6 : SevenColumn.carry (P 6)
      (DecimalDigits.carry P (M-7))=DecimalDigits.carry P (M-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) P M 6
        input.admissible_P (by omega))
  have revC6 : SevenColumn.carry (C 6)
      (DecimalDigits.carry C (V-7))=DecimalDigits.carry C (V-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) C V 6
        input.admissible_C (by omega))
  rw [input.back_C_six] at revC6
  have revB6 : SevenColumn.carry (B 6)
      (DecimalDigits.carry B (V-7))=DecimalDigits.carry B (V-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) B V 6
        original.admissible_B (by omega))
  rw [backB6] at revB6
  have mapIH6 := (oneTwelveCouplingPrior% nongrowing_cell) L 6 I H
    input.admissible_I (by omega)
    input.mode_I input.map_IH
  change H 6=SevenColumn.lowDigit (I 6) (DecimalDigits.carry I 6)+
    SevenColumn.lowDigit (I 6) (DecimalDigits.carry I (L-7)) at mapIH6
  rw [input.low_I_six,hi6] at mapIH6
  have mapHG6 := (oneTwelveCouplingPrior% nongrowing_cell) L 6 H G
    input.admissible_H (by omega)
    input.mode_H input.map_HG
  change G 6=SevenColumn.lowDigit (H 6) (DecimalDigits.carry H 6)+
    SevenColumn.lowDigit (H 6) (DecimalDigits.carry H (L-7)) at mapHG6
  rw [input.low_H_six] at mapHG6
  have mapGF6 := (oneTwelveCouplingPrior% nongrowing_cell) L 6 G F
    input.admissible_G (by omega)
    input.mode_G input.map_GF
  change F 6=SevenColumn.lowDigit (G 6) (DecimalDigits.carry G 6)+
    SevenColumn.lowDigit (G 6) (DecimalDigits.carry G (L-7)) at mapGF6
  rw [input.low_G_six] at mapGF6
  have mapFE6 := (oneTwelveCouplingPrior% nongrowing_cell) L 6 F E
    input.admissible_F (by omega)
    input.mode_F input.map_FE
  change E 6=SevenColumn.lowDigit (F 6) (DecimalDigits.carry F 6)+
    SevenColumn.lowDigit (F 6) (DecimalDigits.carry F (L-7)) at mapFE6
  rw [input.low_F_six] at mapFE6
  have mapEA6 := (oneTwelveCouplingPrior% growing_cell) L N 6 E A
    input.admissible_E input.width_EA (by omega) (by decide)
    input.mode_E input.map_EA
  change A 6=SevenColumn.lowDigit (E 6) (DecimalDigits.carry E 6)+
    SevenColumn.lowDigit (E 5) (DecimalDigits.carry E (L-6)) at mapEA6
  rw [input.low_E_six,input.previous_E,← revE6] at mapEA6
  have mapAP6 := (oneTwelveCouplingPrior% growing_cell) N M 6 A P
    input.admissible_A input.width_AP (by omega) (by decide)
    input.mode_A input.map_AP
  change P 6=SevenColumn.lowDigit (A 6) (DecimalDigits.carry A 6)+
    SevenColumn.lowDigit (A 5) (DecimalDigits.carry A (N-6)) at mapAP6
  rw [input.low_A_six,input.previous_A,← revA6] at mapAP6
  have mapPC6 := (oneTwelveCouplingPrior% growing_cell) M V 6 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 6=SevenColumn.lowDigit (P 6) (DecimalDigits.carry P 6)+
    SevenColumn.lowDigit (P 5) (DecimalDigits.carry P (M-6)) at mapPC6
  rw [input.low_P_six,input.previous_P,← revP6] at mapPC6
  have mapCB6 := (oneTwelveCouplingPrior% nongrowing_cell) V 6 C B
    original.admissible_C (by omega)
    original.mode_C original.map_CB
  change B 6=SevenColumn.lowDigit (C 6) (DecimalDigits.carry C 6)+
    SevenColumn.lowDigit (C 6) (DecimalDigits.carry C (V-7)) at mapCB6
  rw [loC6] at mapCB6
  have boundP6 := input.admissible_P.2.2.1 6 (by omega)
  obtain ⟨valH6,valG6,valF6,valE6,valA6,valP6,valC6,_valB6,
      _backI7,_backH7,_backG7,backF7,backC7,backB7⟩ :=
    one_sixteen_sixth_values (H 6) (G 6) (F 6) (E 6) (A 6) (P 6) (C 6) (B 6)
      (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
      (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
      (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
      (DecimalDigits.carry P (M-7)) (DecimalDigits.carry C (V-7))
      (DecimalDigits.carry B (V-7)) (by omega)
      (bitsI 7) (bitsH 7) (bitsG 7) (bitsF 7) (bitsE 7)
      (bitsA 7) (bitsP 7) (bitsC 7) (bitsB 7)
      mapIH6 mapHG6 revG6 mapGF6 mapFE6
      (by simpa only [Nat.reduceAdd] using mapEA6)
      (by simpa only [Nat.reduceAdd] using mapAP6)
      (by simpa only [Nat.reduceAdd] using mapPC6)
      revC6 mapCB6 revB6
  have loI7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    simp only [hi6,input.low_I_six,Nat.reduceAdd,Nat.reduceDiv]
  have loH7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    simp only [valH6,input.low_H_six,Nat.reduceAdd,Nat.reduceDiv]
  have loG7 : DecimalDigits.carry G 7=1 := by
    change (G 6+DecimalDigits.carry G 6)/10=1
    simp only [valG6,input.low_G_six,Nat.reduceAdd,Nat.reduceDiv]
  have loF7 : DecimalDigits.carry F 7=0 := by
    change (F 6+DecimalDigits.carry F 6)/10=0
    simp only [valF6,input.low_F_six,Nat.reduceAdd,Nat.reduceDiv]
  have loE7 : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    simp only [valE6,input.low_E_six,Nat.reduceAdd,Nat.reduceDiv]
  have loA7 : DecimalDigits.carry A 7=0 := by
    change (A 6+DecimalDigits.carry A 6)/10=0
    simp only [valA6,input.low_A_six,Nat.reduceAdd,Nat.reduceDiv]
  have loP7 : DecimalDigits.carry P 7=1 := by
    change (P 6+DecimalDigits.carry P 6)/10=1
    simp only [valP6,input.low_P_six,Nat.reduceAdd,Nat.reduceDiv]
  have loC7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    simp only [valC6,loC6,Nat.reduceAdd,Nat.reduceDiv]
  have revF7 : SevenColumn.carry (F 7)
      (DecimalDigits.carry F (L-8))=DecimalDigits.carry F (L-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) F L 7
        input.admissible_F (by omega))
  rw [backF7] at revF7
  have revE7 : SevenColumn.carry (E 7)
      (DecimalDigits.carry E (L-8))=DecimalDigits.carry E (L-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 7
        input.admissible_E (by omega))
  have revA7 : SevenColumn.carry (A 7)
      (DecimalDigits.carry A (N-8))=DecimalDigits.carry A (N-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) A N 7
        input.admissible_A (by omega))
  have revP7 : SevenColumn.carry (P 7)
      (DecimalDigits.carry P (M-8))=DecimalDigits.carry P (M-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) P M 7
        input.admissible_P (by omega))
  have revC7 : SevenColumn.carry (C 7)
      (DecimalDigits.carry C (V-8))=DecimalDigits.carry C (V-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) C V 7
        input.admissible_C (by omega))
  rw [backC7] at revC7
  have revB7 : SevenColumn.carry (B 7)
      (DecimalDigits.carry B (V-8))=DecimalDigits.carry B (V-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) B V 7
        original.admissible_B (by omega))
  rw [backB7] at revB7
  have mapIH7 := (oneTwelveCouplingPrior% nongrowing_cell) L 7 I H
    input.admissible_I (by omega)
    input.mode_I input.map_IH
  change H 7=SevenColumn.lowDigit (I 7) (DecimalDigits.carry I 7)+
    SevenColumn.lowDigit (I 7) (DecimalDigits.carry I (L-8)) at mapIH7
  rw [loI7,hi7] at mapIH7
  have mapHG7 := (oneTwelveCouplingPrior% nongrowing_cell) L 7 H G
    input.admissible_H (by omega)
    input.mode_H input.map_HG
  change G 7=SevenColumn.lowDigit (H 7) (DecimalDigits.carry H 7)+
    SevenColumn.lowDigit (H 7) (DecimalDigits.carry H (L-8)) at mapHG7
  rw [loH7] at mapHG7
  have mapGF7 := (oneTwelveCouplingPrior% nongrowing_cell) L 7 G F
    input.admissible_G (by omega)
    input.mode_G input.map_GF
  change F 7=SevenColumn.lowDigit (G 7) (DecimalDigits.carry G 7)+
    SevenColumn.lowDigit (G 7) (DecimalDigits.carry G (L-8)) at mapGF7
  rw [loG7] at mapGF7
  have mapFE7 := (oneTwelveCouplingPrior% nongrowing_cell) L 7 F E
    input.admissible_F (by omega)
    input.mode_F input.map_FE
  change E 7=SevenColumn.lowDigit (F 7) (DecimalDigits.carry F 7)+
    SevenColumn.lowDigit (F 7) (DecimalDigits.carry F (L-8)) at mapFE7
  rw [loF7] at mapFE7
  have mapEA7 := (oneTwelveCouplingPrior% growing_cell) L N 7 E A
    input.admissible_E input.width_EA (by omega) (by decide)
    input.mode_E input.map_EA
  change A 7=SevenColumn.lowDigit (E 7) (DecimalDigits.carry E 7)+
    SevenColumn.lowDigit (E 6) (DecimalDigits.carry E (L-7)) at mapEA7
  rw [loE7,valE6,← revE7] at mapEA7
  have mapAP7 := (oneTwelveCouplingPrior% growing_cell) N M 7 A P
    input.admissible_A input.width_AP (by omega) (by decide)
    input.mode_A input.map_AP
  change P 7=SevenColumn.lowDigit (A 7) (DecimalDigits.carry A 7)+
    SevenColumn.lowDigit (A 6) (DecimalDigits.carry A (N-7)) at mapAP7
  rw [loA7,valA6,← revA7] at mapAP7
  have mapPC7 := (oneTwelveCouplingPrior% growing_cell) M V 7 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 7=SevenColumn.lowDigit (P 7) (DecimalDigits.carry P 7)+
    SevenColumn.lowDigit (P 6) (DecimalDigits.carry P (M-7)) at mapPC7
  rw [loP7,valP6,← revP7] at mapPC7
  have mapCB7 := (oneTwelveCouplingPrior% nongrowing_cell) V 7 C B
    original.admissible_C (by omega)
    original.mode_C original.map_CB
  change B 7=SevenColumn.lowDigit (C 7) (DecimalDigits.carry C 7)+
    SevenColumn.lowDigit (C 7) (DecimalDigits.carry C (V-8)) at mapCB7
  rw [loC7] at mapCB7
  have boundE7 := input.admissible_E.2.2.1 7 (by omega)
  have hcases := twelve_seventh_values
    (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7) (B 7)
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
    (DecimalDigits.carry P (M-8)) (DecimalDigits.carry C (V-8))
    (DecimalDigits.carry B (V-8))
    (bitsI 8) (bitsH 8) (bitsG 8) (bitsF 8) (bitsE 8)
    (bitsA 8) (bitsP 8) (bitsC 8) (bitsB 8) (by omega)
    mapIH7 mapHG7 mapGF7 revF7 mapFE7
    (by simpa only [Nat.reduceAdd] using mapEA7)
    (by simpa only [Nat.reduceAdd] using mapAP7)
    (by simpa only [Nat.reduceAdd] using mapPC7)
    revC7 mapCB7 revB7
  have hbounds : H 7≤6 ∧ 11≤G 7 ∧ G 7≤14 ∧ F 7≤9 := by
    rcases hcases with ha | hb | hc
    · have hh := ha.1
      have hg := ha.2.1
      have hf := ha.2.2.1
      omega
    · have hh := hb.1
      have hg := hb.2.1
      have hf := hb.2.2.1
      omega
    · have hh := hc.1
      have hg := hc.2.1
      have hf := hc.2.2.1
      omega
  have loI8 : DecimalDigits.carry I 8=1 := by
    change (I 7+DecimalDigits.carry I 7)/10=1
    simp only [hi7,loI7,Nat.reduceAdd,Nat.reduceDiv]
  have loH8 : DecimalDigits.carry H 8=0 := by
    change (H 7+DecimalDigits.carry H 7)/10=0
    rw [loH7]
    omega
  have loG8 : DecimalDigits.carry G 8=1 := by
    change (G 7+DecimalDigits.carry G 7)/10=1
    rw [loG7]
    omega
  have loF8 : DecimalDigits.carry F 8=0 := by
    change (F 7+DecimalDigits.carry F 7)/10=0
    rw [loF7]
    omega
  have revI8 : SevenColumn.carry (I 8)
      (DecimalDigits.carry I (L-9))=DecimalDigits.carry I (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) I L 8
        input.admissible_I (by omega))
  have revH8 : SevenColumn.carry (H 8)
      (DecimalDigits.carry H (L-9))=DecimalDigits.carry H (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) H L 8
        input.admissible_H (by omega))
  have revG8 : SevenColumn.carry (G 8)
      (DecimalDigits.carry G (L-9))=DecimalDigits.carry G (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) G L 8
        input.admissible_G (by omega))
  have revF8 : SevenColumn.carry (F 8)
      (DecimalDigits.carry F (L-9))=DecimalDigits.carry F (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) F L 8
        input.admissible_F (by omega))
  have revE8 : SevenColumn.carry (E 8)
      (DecimalDigits.carry E (L-9))=DecimalDigits.carry E (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 8
        input.admissible_E (by omega))
  have mapIH8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  change H 8=SevenColumn.lowDigit (I 8) (DecimalDigits.carry I 8)+
    SevenColumn.lowDigit (I 8) (DecimalDigits.carry I (L-9)) at mapIH8
  rw [loI8] at mapIH8
  have mapHG8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 H G
    input.admissible_H (by omega) input.mode_H input.map_HG
  change G 8=SevenColumn.lowDigit (H 8) (DecimalDigits.carry H 8)+
    SevenColumn.lowDigit (H 8) (DecimalDigits.carry H (L-9)) at mapHG8
  rw [loH8] at mapHG8
  have mapGF8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 G F
    input.admissible_G (by omega) input.mode_G input.map_GF
  change F 8=SevenColumn.lowDigit (G 8) (DecimalDigits.carry G 8)+
    SevenColumn.lowDigit (G 8) (DecimalDigits.carry G (L-9)) at mapGF8
  rw [loG8] at mapGF8
  have mapFE8 := (oneTwelveCouplingPrior% nongrowing_cell) L 8 F E
    input.admissible_F (by omega) input.mode_F input.map_FE
  change E 8=SevenColumn.lowDigit (F 8) (DecimalDigits.carry F 8)+
    SevenColumn.lowDigit (F 8) (DecimalDigits.carry F (L-9)) at mapFE8
  rw [loF8] at mapFE8
  refine ⟨hcases,?_⟩
  rcases hcases with ha | hb | hc
  · rcases ha with ⟨_hH,_hG,hF,hE,_hA,_hP,_hC,
      hIback,hHback,hGback,hFback,hEback,_htail⟩
    rw [hIback] at revI8
    rw [hHback] at revH8
    rw [hGback] at revG8
    rw [hFback] at revF8
    rw [hEback] at revE8
    have hI3 := first_seventh_case_eighth_three (I 8) (H 8) (G 8) (F 8) (E 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
      (DecimalDigits.carry E (L-9))
      (bitsI 9) (bitsH 9) (bitsG 9) (bitsF 9) (bitsE 9)
      revI8 revH8 revG8 revF8 revE8 mapIH8 mapHG8 mapGF8 mapFE8
    exact ⟨hIback,Or.inl ⟨hI3,hHback,hF,hE⟩⟩
  · rcases hb with ⟨_hH,_hG,hF,hE,_hA,_hP,_hC,_hB,
      hIback,hHback,hGback,hFback,_hCback,_hBback⟩
    rw [hIback] at revI8
    rw [hHback] at revH8
    rw [hGback] at revG8
    rw [hFback] at revF8
    have hI8 := second_seventh_case_eighth_eight (I 8) (H 8) (G 8) (F 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
      (bitsI 9) (bitsH 9) (bitsG 9) (bitsF 9)
      revI8 revH8 revG8 revF8 mapIH8 mapHG8 mapGF8
    exact ⟨hIback,Or.inr ⟨hI8,hHback,hF,hE⟩⟩
  · rcases hc with ⟨_hH,_hG,_hF,_hE,_hA,_hP,_hC,
      hIback,hHback,_hGback,_hFback,_htail⟩
    rw [hIback] at revI8
    rw [hHback] at revH8
    exact (bounded_next_two_reverse_ones_impossible (I 8) (H 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      hi8 (bitsI 9) (bitsH 9) revI8 revH8 mapIH8).elim

end Actual196FirstGrowingOneSixteenTwelveCoupling

#print axioms Actual196FirstGrowingOneSixteenTwelveCoupling.one_sixteen_twelve_full_successor_cases
