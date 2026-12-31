import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

/-!
Continue only the two retained low I18 tenth alternatives I10=4 or9.
All earlier actual histories and independent next reverse ports remain.
The same growing terminal chain and original successor give new fields;
no whole-arm or global impossibility is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenLowFourNineTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196FirstGrowingFifteenEThreeTenEighteenTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
open Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowFourNineReuse%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth
    (`Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth ++ n.getId)))

private theorem four_nine_three_nongrowing_fields
    (i h g f u v w : Nat)
    (hi : i=4 ∨ i=9) (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (hHcarry : SevenColumn.carry h v=0)
    (hGcarry : SevenColumn.carry g w=1)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w) :
    u=0 ∧ h=9 ∧ v=0 ∧ g=9 ∧ w=1 ∧ f=0 := by
  have hh : u=0 ∧ h=9 := by
    rcases hi with h4 | h9
    · have hm : (4+u)%10=4+u := Nat.mod_eq_of_lt (by omega)
      rw [h4] at hIH
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hm] at hIH
      unfold SevenColumn.carry at hHcarry
      omega
    · rw [h9] at hIH
      have hu0 : u=0 := by
        by_cases hz : u=0
        · exact hz
        · have ho : u=1 := by omega
          have hh0 : h=0 := by
            simpa only [ho,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
          have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
          have hg : g=1+v := by
            simpa only [hh0,SevenColumn.lowDigit,Nat.zero_add,
              Nat.reduceMod,hvm] using hHG
          unfold SevenColumn.carry at hGcarry
          omega
      have hh9 : h=9 := by
        simpa only [hu0,SevenColumn.lowDigit,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod] using hIH
      exact ⟨hu0,hh9⟩
  have hv0 : v=0 := by
    rw [hh.2] at hHcarry
    unfold SevenColumn.carry at hHcarry
    omega
  have hg9 : g=9 := by
    simpa only [hh.2,hv0,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hHG
  have hw1 : w=1 := by
    rw [hg9] at hGcarry
    unfold SevenColumn.carry at hGcarry
    omega
  have hf0 : f=0 := by
    simpa only [hg9,hw1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  exact ⟨hh.1,hh.2,hv0,hg9,hw1,hf0⟩

private theorem small_tenth_reverse_sum
    (c cr b br bn d dr dn : Nat)
    (hc : c=4 ∨ c=5) (hcr : cr≤1) (hbn : bn≤1) (hdn : dn≤1)
    (hB : b=SevenColumn.lowDigit c 0+SevenColumn.lowDigit c cr)
    (hbr : SevenColumn.carry b bn=br)
    (hD : d=SevenColumn.lowDigit b 0+SevenColumn.lowDigit b bn)
    (hdr : SevenColumn.carry d dn=dr) :
    1≤2*br+dr ∧ 2*br+dr≤3 ∧ (c=5 → br=1 ∧ dr=0) := by
  have hcrCases : cr=0 ∨ cr=1 := by omega
  have hbnCases : bn=0 ∨ bn=1 := by omega
  rcases hc with rfl | rfl
  <;> rcases hcrCases with rfl | rfl
  <;> rcases hbnCases with rfl | rfl
  <;> simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hB
  <;> subst b
  <;> simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hD
  <;> subst d
  <;> simp only [SevenColumn.carry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] at hbr hdr
  <;> omega
private theorem low_four_nine_terminal_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi9 : I 9=18) (hi10 : I 10=4 ∨ I 10=9)
    (hh9 : H 9=17) (hg9 : G 9=14) (hg8 : G 8=9)
    (hhr10 : DecimalDigits.carry H (L-10)=0)
    (hgr10 : DecimalDigits.carry G (L-10)=1)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (hf9 : F 9=9) (hfr10 : DecimalDigits.carry F (L-10)=0)
    (hc8 : C 8=17) :
    DecimalDigits.carry I (L-11)=0 ∧ H 10=9 ∧
    DecimalDigits.carry H (L-11)=0 ∧ G 10=9 ∧
    DecimalDigits.carry G (L-11)=1 ∧ F 10=0 ∧
    (E 10=1 ∨ E 10=2) ∧ C 10=E 10+3 ∧ (C 10=4 ∨ C 10=5) := by
  have base := history.previous_ports.previous_remaining.previous.previous.1
  have h10L : 10<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := history.previous_ports.previous_incoming.width_qj
    have hSL := history.previous_ports.previous_incoming.width_ji
    omega
  have h10N : 10<N := by have hLN := base.width_EA; omega
  have h10M : 10<M := by have hNM := base.width_AP; omega
  have h10V : 10<V := by have hMV := base.width_PC; omega
  obtain ⟨hfl10,_he8,he9,hel10,her10,_ha8,ha9,hal10,_hp8,hp9,hpl10⟩ :=
    (lowFourNineReuse% low_selected_ninth_fields) R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi7 hg8 hgr9 hf9 hfr10 hc8
  have hil10 : DecimalDigits.carry I 10=1 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 9 (by omega)
    change (I 9+DecimalDigits.carry I 9)/10=1
    rw [hi9]
    omega
  have hhl10 : DecimalDigits.carry H 10=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 9 (by omega)
    change (H 9+DecimalDigits.carry H 9)/10=1
    rw [hh9]
    omega
  have hgl10 : DecimalDigits.carry G 10=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 9 (by omega)
    change (G 9+DecimalDigits.carry G 9)/10=1
    rw [hg9]
    omega
  have hir11 := (eThreeNinthFolded% port_bit) I L 11 base.admissible_I
  have hhr11 := (eThreeNinthFolded% port_bit) H L 11 base.admissible_H
  have hgr11 := (eThreeNinthFolded% port_bit) G L 11 base.admissible_G
  have hfr11 := (eThreeNinthFolded% port_bit) F L 11 base.admissible_F
  have hHrev := (eThreeNinthFolded% reverse_frame) H L 10 base.admissible_H h10L
  have hGrev := (eThreeNinthFolded% reverse_frame) G L 10 base.admissible_G h10L
  simp only [Nat.reduceAdd] at hHrev hGrev
  rw [hhr10] at hHrev
  rw [hgr10] at hGrev
  have hIH := (eThreeNinthFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  have hHG := (eThreeNinthFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  have hGF := (eThreeNinthFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE := (eThreeNinthFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [base.map_IH 10 h10L,hil10] at hIH
  rw [base.map_HG 10 h10L,hhl10] at hHG
  rw [base.map_GF 10 h10L,hgl10] at hGF
  rw [base.map_FE 10 h10L,hfl10] at hFE
  obtain ⟨hir0,hh10,hhr0,hg10,hgr1,hf10⟩ := four_nine_three_nongrowing_fields
    (I 10) (H 10) (G 10) (F 10)
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11))
    hi10 (by omega) (by omega) (by omega) hHrev hGrev hIH hHG hGF
  rw [hf10] at hFE
  have hfm : DecimalDigits.carry F (L-11)%10=DecimalDigits.carry F (L-11) :=
    Nat.mod_eq_of_lt (by omega)
  have he10 : E 10=1+DecimalDigits.carry F (L-11) := by
    simpa only [SevenColumn.lowDigit,Nat.zero_add,Nat.reduceMod,hfm] using hFE
  have he10lo : 1≤E 10 := by omega
  have he10hi : E 10≤2 := by omega
  have heCases : E 10=1 ∨ E 10=2 := by omega
  have hEA := (eThreeNinthFolded% growing_emission) E L 10
    base.admissible_E h10L (by decide) base.mode_E
  simp only [Nat.reduceSub] at hEA
  rw [base.map_EA 10 h10N,hel10,he9,her10] at hEA
  have hem : E 10%10=E 10 := Nat.mod_eq_of_lt (by omega)
  have ha10 : A 10=E 10+9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod,hem] using hEA
  have har11 := (eThreeNinthFolded% port_bit) A N 11 base.admissible_A
  have hArev := (eThreeNinthFolded% reverse_frame) A N 10 base.admissible_A h10N
  simp only [Nat.reduceAdd] at hArev
  have har10 : DecimalDigits.carry A (N-10)=1 := by
    rw [ha10] at hArev
    unfold SevenColumn.carry at hArev
    omega
  have hAP := (eThreeNinthFolded% growing_emission) A N 10
    base.admissible_A h10N (by decide) base.mode_A
  simp only [Nat.reduceSub] at hAP
  rw [base.map_AP 10 h10M,hal10,ha9,har10] at hAP
  have ham : (A 10+1)%10=E 10 := by omega
  have hp10 : P 10=E 10+9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,ham] using hAP
  have hpr11 := (eThreeNinthFolded% port_bit) P M 11 base.admissible_P
  have hPrev := (eThreeNinthFolded% reverse_frame) P M 10 base.admissible_P h10M
  simp only [Nat.reduceAdd] at hPrev
  have hpr10 : DecimalDigits.carry P (M-10)=1 := by
    rw [hp10] at hPrev
    unfold SevenColumn.carry at hPrev
    omega
  have hPC := (eThreeNinthFolded% growing_emission) P M 10
    base.admissible_P h10M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hPC
  rw [base.map_PC 10 h10V,hpl10,hp9,hpr10] at hPC
  have hpm : (P 10+1)%10=E 10 := by omega
  have hc10 : C 10=E 10+3 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hpm] using hPC
  exact ⟨hir0,hh10,hhr0,hg10,hgr1,hf10,heCases,hc10,by omega⟩

theorem original_fourteen_seventeen_small_tenth
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 10<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2)
    (hc10 : C 10=4 ∨ C 10=5) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 8=3 ∧ 4≤R 9 ∧ R 9≤6 ∧ 7≤S 9 ∧ S 9≤9 ∧
    (C 10=5 → S 9=8) := by
  have hc10lo : 4≤C 10 := by rcases hc10 with h4 | h5 <;> omega
  have hc10hi : C 10≤5 := by rcases hc10 with h4 | h5 <;> omega
  obtain ⟨_same,_hr7,hr8,_hs6,_hs7,_hs8⟩ :=
    original_fourteen_seventeen_two_next V W C B D R S history
      (by omega) hc6 hc7 hc8 hc9 hs5
  obtain ⟨hcl7,_hb6,_hbl6,hbl7⟩ :=
    (lowTwoOriginal% fixed_sixth_lower_fields) V W C B D R S history hc6
  have hcl8 : DecimalDigits.carry C 8=1 := by
    change (C 7+DecimalDigits.carry C 7)/10=1
    rw [hc7,hcl7]
  have hcl9 : DecimalDigits.carry C 9=1 := by
    change (C 8+DecimalDigits.carry C 8)/10=1
    rw [hc8,hcl8]
  have hcl10 : DecimalDigits.carry C 10=0 := by
    change (C 9+DecimalDigits.carry C 9)/10=0
    rw [hc9,hcl9]
  have hcr11 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-11) (Nat.sub_le V 11)
  have hCr10 := (positiveBoundaryAccepted% reverse_frame) C V 10
    history.admissible_C hwidth
  simp only [Nat.reduceAdd] at hCr10
  have hcr10 : DecimalDigits.carry C (V-10)=0 := by
    unfold SevenColumn.carry at hCr10
    omega
  have hCr9 := (positiveBoundaryAccepted% reverse_frame) C V 9
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr9
  rw [hc9,hcr10] at hCr9
  have hcr9 : DecimalDigits.carry C (V-9)=0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hCr9.symm
  have hCr8 := (positiveBoundaryAccepted% reverse_frame) C V 8
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr8
  rw [hc8,hcr9] at hCr8
  have hcr8 : DecimalDigits.carry C (V-8)=1 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hCr8.symm
  have hCB7 := (positiveBoundaryAccepted% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  have hCB8 := (positiveBoundaryAccepted% nongrowing_emission) C V 8
    history.admissible_C (by omega) history.mode_C
  have hCB9 := (positiveBoundaryAccepted% nongrowing_emission) C V 9
    history.admissible_C (by omega) history.mode_C
  have hCB10 := (positiveBoundaryAccepted% nongrowing_emission) C V 10
    history.admissible_C hwidth history.mode_C
  simp only [Nat.reduceAdd] at hCB7 hCB8 hCB9 hCB10
  rw [history.map_CB 7 (by omega),hc7,hcl7,hcr8] at hCB7
  rw [history.map_CB 8 (by omega),hc8,hcl8,hcr9] at hCB8
  rw [history.map_CB 9 (by omega),hc9,hcl9,hcr10] at hCB9
  rw [history.map_CB 10 hwidth,hcl10] at hCB10
  have hb7 : B 7=9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hCB7
  have hb8 : B 8=15 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hCB8
  have hb9 : B 9=5 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hCB9
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hbl9 : DecimalDigits.carry B 9=1 := by
    change (B 8+DecimalDigits.carry B 8)/10=1
    rw [hb8,hbl8]
  have hbl10 : DecimalDigits.carry B 10=0 := by
    change (B 9+DecimalDigits.carry B 9)/10=0
    rw [hb9,hbl9]
  have hbr10bit := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hbr11 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-11) (Nat.sub_le V 11)
  have hBr10 := (positiveBoundaryAccepted% reverse_frame) B V 10
    history.admissible_B hwidth
  simp only [Nat.reduceAdd] at hBr10
  have hBr9 := (positiveBoundaryAccepted% reverse_frame) B V 9
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr9
  rw [hb9] at hBr9
  have hbr9 : DecimalDigits.carry B (V-9)=0 := by
    unfold SevenColumn.carry at hBr9
    omega
  have hBr8 := (positiveBoundaryAccepted% reverse_frame) B V 8
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr8
  rw [hb8,hbr9] at hBr8
  have hbr8 : DecimalDigits.carry B (V-8)=1 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hBr8.symm
  have hBD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B (by omega) history.mode_B
  have hBD8 := (positiveBoundaryAccepted% nongrowing_emission) B V 8
    history.admissible_B (by omega) history.mode_B
  have hBD9 := (positiveBoundaryAccepted% nongrowing_emission) B V 9
    history.admissible_B (by omega) history.mode_B
  have hBD10 := (positiveBoundaryAccepted% nongrowing_emission) B V 10
    history.admissible_B hwidth history.mode_B
  simp only [Nat.reduceAdd] at hBD7 hBD8 hBD9 hBD10
  rw [history.map_BD 7 (by omega),hb7,hbl7,hbr8] at hBD7
  rw [history.map_BD 8 (by omega),hb8,hbl8,hbr9] at hBD8
  rw [history.map_BD 9 (by omega),hb9,hbl9] at hBD9
  rw [history.map_BD 10 hwidth,hbl10] at hBD10
  have hd7 : D 7=0 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hBD7
  have hd8 : D 8=11 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hBD8
  have hd9 : D 9=11+DecimalDigits.carry B (V-10) := by
    unfold SevenColumn.lowDigit at hBD9
    omega
  have hdl8 : DecimalDigits.carry D 8=0 := by
    have hb := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 7 (by omega)
    change (D 7+DecimalDigits.carry D 7)/10=0
    rw [hd7]
    omega
  have hdl9 : DecimalDigits.carry D 9=1 := by
    change (D 8+DecimalDigits.carry D 8)/10=1
    rw [hd8,hdl8]
  have hdr10 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hdr11 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-11) (Nat.sub_le V 11)
  have hDrev10 := (positiveBoundaryAccepted% reverse_frame) D V 10
    history.admissible_D hwidth
  simp only [Nat.reduceAdd] at hDrev10
  have reverseSum := small_tenth_reverse_sum
    (C 10) (DecimalDigits.carry C (V-11))
    (B 10) (DecimalDigits.carry B (V-10)) (DecimalDigits.carry B (V-11))
    (D 10) (DecimalDigits.carry D (V-10)) (DecimalDigits.carry D (V-11))
    hc10 (by omega) (by omega) (by omega) hCB10 hBr10 hBD10 hDrev10
  have hDR9 := (positiveBoundaryAccepted% nongrowing_emission) D V 9
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hDR9
  rw [history.map_DR 9 (by omega),hd9,hdl9] at hDR9
  have hr9 : R 9=3+2*DecimalDigits.carry B (V-10)+DecimalDigits.carry D (V-10) := by
    unfold SevenColumn.lowDigit at hDR9
    omega
  have hrl9 : DecimalDigits.carry R 9=0 := by
    have hb := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 8 (by omega)
    change (R 8+DecimalDigits.carry R 8)/10=0
    rw [hr8]
    omega
  have hrr10 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hRrev9 := (positiveBoundaryAccepted% reverse_frame) R V 9
    history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRrev9
  have hrr9 : DecimalDigits.carry R (V-9)=0 := by
    unfold SevenColumn.carry at hRrev9
    omega
  have hRS9 := (positiveBoundaryAccepted% growing_emission) R V 9
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hRS9
  rw [history.map_RS 9 (by have hw := history.width_RS; omega),hrl9,hr8,hrr9] at hRS9
  have hrmod : R 9%10=R 9 := Nat.mod_eq_of_lt (by omega)
  have hs9 : S 9=R 9+3 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod,hrmod] using hRS9
  refine ⟨history,hr8,by omega,by omega,by omega,by omega,?_⟩
  intro hc5
  obtain ⟨hb1,hd0⟩ := reverseSum.2.2 hc5
  omega


theorem actual_ten_eighteen_low_four_nine_tenth_terminal
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=4 ∨ columnSum i L 10=9) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=0 ∧ columnSum h L 10=9 ∧
    DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
    DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
    (columnSum e L 10=1 ∨ columnSum e L 10=2) ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    (columnSum c V 10=4 ∨ columnSum c V 10=5) := by
  have saved := history
  obtain ⟨_old,_hs6,alternatives⟩ := actual_ten_eighteen_original_next_tenth
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9
  rcases alternatives with high | low
  · omega
  · obtain ⟨_hc7,hc8,_hc9,_hs7,_hs8,hhr10,hgr10,hf9,hfr10,_icases⟩ := low
    obtain ⟨_oldHigh,_hi8,_hir9,_hh8,_hhr9,hg8,hgr9,_tail⟩ :=
      actual_ten_terminal_eight_next t tI L N M V K0 W0 v i h g f e a p c s
        history hi7 hs5
    have incomingHistory := (refine_ten_terminal_eight_incoming_actual
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
      _hgrowj,_hgrowq,_frame,_extension,_ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
      _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
    have boundary := ten_eighteen_boundary_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9
    have hh9 : columnSum h L 9=17 := boundary.2.2.2.2.2.2.2.1
    have hg9 : columnSum g L 9=14 := by
      simpa only [hhr10,Nat.add_zero] using boundary.2.2.2.2.2.2.2.2
    have result := low_four_nine_terminal_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth
      hi7 hi9 hi10 hh9 hg9 hg8 hhr10 hgr10 hgr9 hf9 hfr10 hc8
    exact ⟨saved,result⟩

theorem actual_ten_eighteen_low_four_nine_tenth_original_ninth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=4 ∨ columnSum i L 10=9) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=0 ∧ columnSum h L 10=9 ∧
    DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
    DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
    (columnSum e L 10=1 ∨ columnSum e L 10=2) ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    (columnSum c V 10=4 ∨ columnSum c V 10=5) ∧
    7≤columnSum s W0 9 ∧ columnSum s W0 9≤9 ∧
    (columnSum c V 10=5 → columnSum s W0 9=8) := by
  have saved := history
  obtain ⟨_saved,hir0,hh10,hhr0,hg10,hgr1,hf10,heCases,hc10value,hc10cases⟩ :=
    actual_ten_eighteen_low_four_nine_tenth_terminal
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10
  obtain ⟨_old,_hs6,alternatives⟩ := actual_ten_eighteen_original_next
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9
  rcases alternatives with high | low
  · omega
  · obtain ⟨_oldc7,hc8,hc9,_hs7,_hs8⟩ := low
    obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
      _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
      _hgrowr,_head,_guard,ninth⟩ := history.2
    have base := ports.previous_remaining.previous.previous.1
    have h10L : 10<L := by
      have hR := ninth.ancestor_width
      have hRK := ninth.previous_head.previous_ancestor.width_step
      have hKS := ports.previous_incoming.width_qj
      have hSL := ports.previous_incoming.width_ji
      omega
    have h10V : 10<V := by
      have hLN := base.width_EA
      have hNM := base.width_AP
      have hMV := base.width_PC
      omega
    have hc6 : columnSum c V 6=9 := by
      simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
    obtain ⟨_hKV,_hSactual,terminal,bb,dd,rr,_hCactual,_hBactual,_hDactual,
      _hRactual,hcolumns,successors⟩ :=
      original_fifth_same_c_successor_frame t L N M V K0 W0 v e a p c s
        saved.1.1 saved.1.2.1 ports.previous_remaining.previous.sixth.original_v_zero
    have hc6' : columnSum terminal V 6=9 := by
      rw [hcolumns 6 (by omega)]
      exact hc6
    have hc7' : columnSum terminal V 7=14 := by
      rw [hcolumns 7 (by omega)]
      exact hc7
    have hc8' : columnSum terminal V 8=17 := by
      rw [hcolumns 8 (by omega)]
      exact hc8
    have hc9' : columnSum terminal V 9=2 := by
      rw [hcolumns 9 (by omega)]
      exact hc9
    have hc10' : columnSum terminal V 10=4 ∨ columnSum terminal V 10=5 := by
      rw [hcolumns 10 h10V]
      exact hc10cases
    obtain ⟨_same,_hr8,_hr9lo,_hr9hi,hs9lo,hs9hi,hs9case⟩ :=
      original_fourteen_seventeen_small_tenth V W0
        (columnSum terminal V) (columnSum bb V) (columnSum dd V)
        (columnSum rr V) (columnSum s W0) successors
        h10V hc6' hc7' hc8' hc9' hc10' hs5
    have hs9case' : columnSum c V 10=5 → columnSum s W0 9=8 := by
      intro hc5
      apply hs9case
      rw [hcolumns 10 h10V]
      exact hc5
    exact ⟨saved,hir0,hh10,hhr0,hg10,hgr1,hf10,heCases,hc10value,hc10cases,
      hs9lo,hs9hi,hs9case'⟩

#print axioms original_fourteen_seventeen_small_tenth
#print axioms actual_ten_eighteen_low_four_nine_tenth_terminal
#print axioms actual_ten_eighteen_low_four_nine_tenth_original_ninth

end Actual196FirstGrowingFifteenEThreeTenEighteenLowFourNineTenth
