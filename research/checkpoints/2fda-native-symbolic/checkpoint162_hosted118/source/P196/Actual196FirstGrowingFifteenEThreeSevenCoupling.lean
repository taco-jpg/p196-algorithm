import Lean
import P196.Actual196FirstGrowingFifteenEThreeSevenScalar
import P196.Actual196FirstGrowingFifteenEThreePortsCoupling

/-!
Exclude one selected ninth coefficient using the SAME complete E3 maps.
The inherited private emission record is consumed through exact projections;
its witnesses, widths and both carry directions are retained.
-/
namespace Actual196FirstGrowingFifteenEThreeSevenCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeSevenFolded%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

macro "eThreeSevenPorts%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreePortsCoupling
    (`Actual196FirstGrowingFifteenEThreePortsCoupling ++ n.getId)))

private theorem selected_indices (K S L N M V : Nat)
    (hK : 8≤K) (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    8<L ∧ 6<V ∧ 7<V := by omega

private theorem eleven_reverse_zero (i r : Nat) (hi : i=11)
    (hc : (i=10 ∧ r=1) ∨ (i=11 ∧ r=0)) : r=0 := by
  rcases hc with hc | hc
  · omega
  · exact hc.2

theorem fifteen_e_three_eleven_ninth_not_seven
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (hI7 : I 7=11) : I 8≠7 := by
  intro hI8
  have base := hp.previous_remaining.previous.previous.1
  have sixth := hp.previous_remaining.previous.sixth
  have incoming := hp.previous_incoming
  obtain ⟨h8L,h6V,h7V⟩ := selected_indices K S L N M V
    incoming.source_width incoming.width_qj incoming.width_ji
    base.width_EA base.width_AP base.width_PC
  have hir8 := eleven_reverse_zero (I 7) (DecimalDigits.carry I (L-8))
    hI7 hp.target_reverse_cases
  have em7 := (eThreeSevenPorts% e_three_seventh_emissions)
    L N M V v I H G F E A P C hp.previous_remaining hp.original_three
  have hIH7 := (eThreeSevenPorts% EThreeSeventhEmissions.ih) em7
  have hH7 : H 7=3 := by
    simpa only [hI7,hir8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH7
  have hIl8 : DecimalDigits.carry I 8=1 := by
    change SevenColumn.carry (I 7) (DecimalDigits.carry I 7)=1
    rw [hI7,sixth.i_lower_seven]
    decide +kernel
  have hHl8 : DecimalDigits.carry H 8=0 := by
    change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
    rw [hH7,sixth.h_lower_seven]
    decide +kernel
  have hIH8 := (eThreeSevenFolded% nongrowing_emission) I L 8
    base.admissible_I h8L base.mode_I
  simp only [Nat.reduceAdd] at hIH8
  rw [base.map_IH 8 h8L,hI8,hIl8] at hIH8
  have hHr8 := (eThreeSevenFolded% reverse_frame) H L 8 base.admissible_H h8L
  simp only [Nat.reduceAdd] at hHr8
  obtain ⟨hH8,hHr8one⟩ := e_three_seven_first_port
    (DecimalDigits.carry I (L-9)) (H 8)
    (DecimalDigits.carry H (L-9)) (DecimalDigits.carry H (L-8))
    ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
    hIH8 hHr8
  have hHG7 := (eThreeSevenPorts% EThreeSeventhEmissions.hg) em7
  have hG7 : G 7=8 := by
    simpa only [hH7,hHr8one,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG7
  have hGl8 : DecimalDigits.carry G 8=0 := by
    change SevenColumn.carry (G 7) (DecimalDigits.carry G 7)=0
    rw [hG7,sixth.g_lower_seven]
    decide +kernel
  have hHG8 := (eThreeSevenFolded% nongrowing_emission) H L 8
    base.admissible_H h8L base.mode_H
  simp only [Nat.reduceAdd] at hHG8
  rw [base.map_HG 8 h8L,hHl8] at hHG8
  have hGF8 := (eThreeSevenFolded% nongrowing_emission) G L 8
    base.admissible_G h8L base.mode_G
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 h8L,hGl8] at hGF8
  have hGr8 := (eThreeSevenFolded% reverse_frame) G L 8 base.admissible_G h8L
  have hFr8 := (eThreeSevenFolded% reverse_frame) F L 8 base.admissible_F h8L
  simp only [Nat.reduceAdd] at hGr8 hFr8
  obtain ⟨hGr8one,hFr8zero,_hG8,_hF8⟩ := e_three_seven_later_ports
    (H 8) (G 8) (F 8) (DecimalDigits.carry I (L-9))
    (DecimalDigits.carry H (L-9)) (DecimalDigits.carry G (L-9))
    (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 9 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 9 base.admissible_F)
    hH8 hHG8 hGr8 hGF8 hFr8
  have hGF7 := (eThreeSevenPorts% EThreeSeventhEmissions.gf) em7
  have hFE7 := (eThreeSevenPorts% EThreeSeventhEmissions.fe) em7
  have hC6 : C 6=9 := by
    simpa only [hp.original_three,Nat.reduceAdd] using hp.previous_remaining.c_six
  have hCr6 := (eThreeSevenFolded% reverse_frame) C V 6 base.admissible_C h6V
  simp only [Nat.reduceAdd] at hCr6
  rw [hC6,base.back_C_six] at hCr6
  have hCbit7 := (eThreeSevenFolded% port_bit) C V 7 base.admissible_C
  have hCback7 : DecimalDigits.carry C (V-7)=1 :=
    ((eThreeSevenAccepted% nine_column_carry)
      (DecimalDigits.carry C (V-7)) hCbit7).symm.trans hCr6
  have hCr7 := (eThreeSevenFolded% reverse_frame) C V 7 base.admissible_C h7V
  simp only [Nat.reduceAdd] at hCr7
  exact e_three_seven_terminal_impossible (F 7) (E 7) (A 7) (P 7) (C 7)
    (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
    (DecimalDigits.carry P (M-8)) (DecimalDigits.carry C (V-8))
    ((eThreeSevenFolded% port_bit) E L 8 base.admissible_E)
    ((eThreeSevenFolded% port_bit) A N 8 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 8 base.admissible_P)
    ((eThreeSevenFolded% port_bit) C V 8 base.admissible_C)
    (by simpa only [hG7,hGr8one] using hGF7)
    (by simpa only [hFr8zero] using hFE7)
    ((eThreeSevenPorts% EThreeSeventhEmissions.ea) em7)
    ((eThreeSevenPorts% EThreeSeventhEmissions.ap) em7)
    ((eThreeSevenPorts% EThreeSeventhEmissions.pc) em7)
    (hCr7.trans hCback7)

#print axioms fifteen_e_three_eleven_ninth_not_seven
end Actual196FirstGrowingFifteenEThreeSevenCoupling
