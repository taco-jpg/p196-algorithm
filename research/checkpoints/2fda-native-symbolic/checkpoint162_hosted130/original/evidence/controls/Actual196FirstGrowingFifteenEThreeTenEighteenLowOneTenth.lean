import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

/-!
Continue only the retained low I18 tenth alternative I10=1.
All earlier actual histories and independent next reverse ports remain.
The same growing terminal chain and original successor give new fields;
no whole-arm or global impossibility is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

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

macro "lowOneReuse%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth
    (`Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth ++ n.getId)))



private theorem one_three_nongrowing_fields
    (h g f e u v w z : Nat)
    (hu : u≤1) (hv : v≤1) (hw : w≤1) (hz : z≤1)
    (hGcarry : SevenColumn.carry g w=1)
    (hIH : h=SevenColumn.lowDigit 1 1+SevenColumn.lowDigit 1 u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w)
    (hFE : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f z) :
    u=1 ∧ h=4 ∧
    ((v=0 ∧ g=9 ∧ w=1 ∧ f=0 ∧ e=1+z) ∨
     (v=1 ∧ g=10 ∧ f=1+w ∧ e=3+2*w+z)) ∧
    1≤e ∧ e≤6 := by
  have hum : (1+u)%10=1+u := Nat.mod_eq_of_lt (by omega)
  have hh : h=3+u := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hum] at hIH
    omega
  have hm1 : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
  have hmv : (h+v)%10=h+v := Nat.mod_eq_of_lt (by omega)
  have hg : g=2*h+1+v := by
    simp only [SevenColumn.lowDigit,hm1,hmv] at hHG
    omega
  have hu1 : u=1 := by
    unfold SevenColumn.carry at hGcarry
    omega
  have hh4 : h=4 := by omega
  have hgvalue : g=9+v := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  rcases hvCases with hv0 | hv1
  · have hg9 : g=9 := by omega
    have hw1 : w=1 := by
      rw [hg9] at hGcarry
      unfold SevenColumn.carry at hGcarry
      omega
    have hf0 : f=0 := by
      simpa only [hg9,hw1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
    have hzm : z%10=z := Nat.mod_eq_of_lt (by omega)
    have he : e=1+z := by
      simpa only [hf0,SevenColumn.lowDigit,Nat.zero_add,Nat.reduceMod,hzm] using hFE
    exact ⟨hu1,hh4,Or.inl ⟨hv0,hg9,hw1,hf0,he⟩,by omega,by omega⟩
  · have hg10 : g=10 := by omega
    have hwm : (10+w)%10=w := by omega
    have hf : f=1+w := by
      simpa only [hg10,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hwm] using hGF
    have hfm1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    have hfmz : (f+z)%10=f+z := Nat.mod_eq_of_lt (by omega)
    have he : e=3+2*w+z := by
      simp only [SevenColumn.lowDigit,hfm1,hfmz] at hFE
      omega
    exact ⟨hu1,hh4,Or.inr ⟨hv1,hg10,hf,he⟩,by omega,by omega⟩

def LowOneOriginalNinthCases (c r s : Nat) : Prop :=
  (c=4 ∧ 4≤r ∧ r≤6 ∧ s=r+3) ∨
  ((c=5 ∨ c=6) ∧ r=5 ∧ s=8) ∨
  (c=7 ∧ (r=5 ∨ r=6) ∧ s=r+3) ∨
  (c=8 ∧ r=6 ∧ s=9) ∨
  (c=9 ∧ ((r=6 ∧ s=9) ∨ (r=8 ∧ s=11) ∨
    (r=9 ∧ (s=12 ∨ s=13)) ∨ (r=10 ∧ s=4)))

private theorem small_tenth_original_cases
    (c cr cb b br bn d dr dn r rr rn s : Nat)
    (hcLo : 4≤c) (hcHi : c≤9)
    (hcr : cr≤1) (hbn : bn≤1) (hdn : dn≤1) (hrn : rn≤1)
    (hcb : cb=SevenColumn.carry c cr)
    (hB : b=SevenColumn.lowDigit c 0+SevenColumn.lowDigit c cr)
    (hbr : br=SevenColumn.carry b bn)
    (hD : d=SevenColumn.lowDigit b 0+SevenColumn.lowDigit b bn)
    (hdr : dr=SevenColumn.carry d dn)
    (hR : r=3+4*cb+2*br+dr)
    (hrr : rr=SevenColumn.carry r rn)
    (hS : s=SevenColumn.lowDigit r 0+SevenColumn.lowDigit 3 rr) :
    LowOneOriginalNinthCases c r s := by
  have hcCases : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  have hcrCases : cr=0 ∨ cr=1 := by omega
  have hbnCases : bn=0 ∨ bn=1 := by omega
  have hdnCases : dn=0 ∨ dn=1 := by omega
  have hrnCases : rn=0 ∨ rn=1 := by omega
  subst cb
  subst b
  subst br
  subst d
  subst dr
  subst r
  subst rr
  subst s
  rcases hcCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcrCases with rfl | rfl <;>
    rcases hbnCases with rfl | rfl <;>
    rcases hdnCases with rfl | rfl <;>
    rcases hrnCases with rfl | rfl
  all_goals simp_all [LowOneOriginalNinthCases,SevenColumn.carry,SevenColumn.lowDigit]



private theorem low_one_terminal_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi9 : I 9=18) (hi10 : I 10=1)
    (hh9 : H 9=17) (hg9 : G 9=14) (hg8 : G 8=9)
    (hgr10 : DecimalDigits.carry G (L-10)=1)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (hf9 : F 9=9) (hfr10 : DecimalDigits.carry F (L-10)=0)
    (hc8 : C 8=17) :
    DecimalDigits.carry I (L-11)=1 ∧ H 10=4 ∧
    ((DecimalDigits.carry H (L-11)=0 ∧ G 10=9 ∧
       DecimalDigits.carry G (L-11)=1 ∧ F 10=0 ∧
       E 10=1+DecimalDigits.carry F (L-11)) ∨
     (DecimalDigits.carry H (L-11)=1 ∧ G 10=10 ∧
       F 10=1+DecimalDigits.carry G (L-11) ∧
       E 10=3+2*DecimalDigits.carry G (L-11)+DecimalDigits.carry F (L-11))) ∧
    1≤E 10 ∧ E 10≤6 ∧ C 10=E 10+3 ∧ 4≤C 10 ∧ C 10≤9 := by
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
    (lowOneReuse% low_selected_ninth_fields) R K S L N M V v r q j I H G F E A P C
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
  have hGrev := (eThreeNinthFolded% reverse_frame) G L 10 base.admissible_G h10L
  simp only [Nat.reduceAdd] at hGrev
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
  rw [hi10] at hIH
  obtain ⟨hir1,hh10,nextCases,he10lo,he10hi⟩ := one_three_nongrowing_fields
    (H 10) (G 10) (F 10) (E 10)
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    (by omega) (by omega) (by omega) (by omega) hGrev hIH hHG hGF hFE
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
  exact ⟨hir1,hh10,nextCases,he10lo,he10hi,hc10,by omega,by omega⟩

theorem original_fourteen_seventeen_small_ninth_cases
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 10<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2)
    (hc10lo : 4≤C 10) (hc10hi : C 10≤9) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 8=3 ∧ LowOneOriginalNinthCases (C 10) (R 9) (S 9) := by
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
  have hcr10bit := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hCr9 := (positiveBoundaryAccepted% reverse_frame) C V 9
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr9
  rw [hc9] at hCr9
  have hcr9 : DecimalDigits.carry C (V-9)=0 := by
    unfold SevenColumn.carry at hCr9
    omega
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
  rw [history.map_CB 9 (by omega),hc9,hcl9] at hCB9
  rw [history.map_CB 10 hwidth,hcl10] at hCB10
  have hb7 : B 7=9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hCB7
  have hb8 : B 8=15 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hCB8
  have hb9 : B 9=5+DecimalDigits.carry C (V-10) := by
    unfold SevenColumn.lowDigit at hCB9
    omega
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hbl9 : DecimalDigits.carry B 9=1 := by
    change (B 8+DecimalDigits.carry B 8)/10=1
    rw [hb8,hbl8]
  have hbl10 : DecimalDigits.carry B 10=0 := by
    change (B 9+DecimalDigits.carry B 9)/10=0
    rw [hb9,hbl9]
    omega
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
  have hd9 : D 9=11+2*DecimalDigits.carry C (V-10)+DecimalDigits.carry B (V-10) := by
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
  have hDR9 := (positiveBoundaryAccepted% nongrowing_emission) D V 9
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hDR9
  rw [history.map_DR 9 (by omega),hd9,hdl9] at hDR9
  have hr9 : R 9=3+4*DecimalDigits.carry C (V-10)+
      2*DecimalDigits.carry B (V-10)+DecimalDigits.carry D (V-10) := by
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
  have hRS9 := (positiveBoundaryAccepted% growing_emission) R V 9
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hRS9
  rw [history.map_RS 9 (by have hw := history.width_RS; omega),hrl9,hr8] at hRS9
  have result := small_tenth_original_cases
    (C 10) (DecimalDigits.carry C (V-11)) (DecimalDigits.carry C (V-10))
    (B 10) (DecimalDigits.carry B (V-10)) (DecimalDigits.carry B (V-11))
    (D 10) (DecimalDigits.carry D (V-10)) (DecimalDigits.carry D (V-11))
    (R 9) (DecimalDigits.carry R (V-9)) (DecimalDigits.carry R (V-10)) (S 9)
    hc10lo hc10hi (by omega) (by omega) (by omega) (by omega)
    hCr10.symm hCB10 hBr10.symm hBD10 hDrev10.symm hr9 hRrev9.symm hRS9
  exact ⟨history,hr8,result⟩

theorem actual_ten_eighteen_low_one_tenth_terminal
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=1 ∧ columnSum h L 10=4 ∧
    ((DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
       DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
       columnSum e L 10=1+DecimalDigits.carry (columnSum f L) (L-11)) ∨
     (DecimalDigits.carry (columnSum h L) (L-11)=1 ∧ columnSum g L 10=10 ∧
       columnSum f L 10=1+DecimalDigits.carry (columnSum g L) (L-11) ∧
       columnSum e L 10=3+2*DecimalDigits.carry (columnSum g L) (L-11)+
         DecimalDigits.carry (columnSum f L) (L-11))) ∧
    1≤columnSum e L 10 ∧ columnSum e L 10≤6 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    4≤columnSum c V 10 ∧ columnSum c V 10≤9 := by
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
    have result := low_one_terminal_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth
      hi7 hi9 hi10 hh9 hg9 hg8 hgr10 hgr9 hf9 hfr10 hc8
    exact ⟨saved,result⟩

theorem actual_ten_eighteen_low_one_tenth_original_ninth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=1 ∧ columnSum h L 10=4 ∧
    ((DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
       DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
       columnSum e L 10=1+DecimalDigits.carry (columnSum f L) (L-11)) ∨
     (DecimalDigits.carry (columnSum h L) (L-11)=1 ∧ columnSum g L 10=10 ∧
       columnSum f L 10=1+DecimalDigits.carry (columnSum g L) (L-11) ∧
       columnSum e L 10=3+2*DecimalDigits.carry (columnSum g L) (L-11)+
         DecimalDigits.carry (columnSum f L) (L-11))) ∧
    1≤columnSum e L 10 ∧ columnSum e L 10≤6 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    4≤columnSum c V 10 ∧ columnSum c V 10≤9 ∧
    K0=V ∧ Canonical (orbit 196 (t+7)) s W0 ∧
    ∃ terminal bb dd rr : Nat → Nat,
      Canonical (orbit 196 (t+3)) terminal V ∧
      Canonical (orbit 196 (t+4)) bb V ∧
      Canonical (orbit 196 (t+5)) dd V ∧
      Canonical (orbit 196 (t+6)) rr V ∧
      (∀ k, k<V → columnSum terminal V k=columnSum c V k) ∧
      OriginalJZeroSuccessorFrame V W0
        (columnSum terminal V) (columnSum bb V) (columnSum dd V)
        (columnSum rr V) (columnSum s W0) ∧
      columnSum rr V 8=3 ∧
      LowOneOriginalNinthCases (columnSum c V 10)
        (columnSum rr V 9) (columnSum s W0 9) := by
  have saved := history
  obtain ⟨_saved,hir1,hh10,nextCases,he10lo,he10hi,hc10value,hc10lo,hc10hi⟩ :=
    actual_ten_eighteen_low_one_tenth_terminal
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
    obtain ⟨hKV,hSactual,terminal,bb,dd,rr,hCactual,hBactual,hDactual,
      hRactual,hcolumns,successors⟩ :=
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
    have hc10lo' : 4≤columnSum terminal V 10 := by
      rw [hcolumns 10 h10V]
      exact hc10lo
    have hc10hi' : columnSum terminal V 10≤9 := by
      rw [hcolumns 10 h10V]
      exact hc10hi
    obtain ⟨_same,hr8,ninthCases⟩ :=
      original_fourteen_seventeen_small_ninth_cases V W0
        (columnSum terminal V) (columnSum bb V) (columnSum dd V)
        (columnSum rr V) (columnSum s W0) successors
        h10V hc6' hc7' hc8' hc9' hc10lo' hc10hi' hs5
    have ninthCases' : LowOneOriginalNinthCases (columnSum c V 10)
        (columnSum rr V 9) (columnSum s W0 9) := by
      simpa only [hcolumns 10 h10V] using ninthCases
    exact ⟨saved,hir1,hh10,nextCases,he10lo,he10hi,hc10value,hc10lo,hc10hi,
      hKV,hSactual,terminal,bb,dd,rr,hCactual,hBactual,hDactual,hRactual,
      hcolumns,successors,hr8,ninthCases'⟩

#print axioms original_fourteen_seventeen_small_ninth_cases
#print axioms actual_ten_eighteen_low_one_tenth_terminal
#print axioms actual_ten_eighteen_low_one_tenth_original_ninth
end Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth
