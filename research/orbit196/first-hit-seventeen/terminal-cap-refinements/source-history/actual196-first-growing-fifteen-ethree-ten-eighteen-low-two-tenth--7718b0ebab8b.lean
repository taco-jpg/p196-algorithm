import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth

/-!
Continue only the low SAME I18 arm with C7=14. Its selected I10=2
case forces C10 in 10..12 and the original successor S9 in {10,11}.
The other three I10 alternatives and the high C7=15 arm remain untouched.
The earlier lower/reverse frame extraction is attributed to the existing
downstream method; only the new tenth-to-original-ninth restriction is new.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowTwoOriginal%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
    (`Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext ++ n.getId)))

private theorem two_tenth_four_nongrowing_bounds
    (h g f e u v w z k : Nat)
    (hu : u≤1) (hv : v≤1) (hw : w≤1) (hz : z≤1)
    (hFcarry : SevenColumn.carry f z=0)
    (hEcarry : SevenColumn.carry e k=0)
    (hIH : h=SevenColumn.lowDigit 2 1+SevenColumn.lowDigit 2 u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w)
    (hFE : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f z) :
    7≤e ∧ e≤9 := by
  have h2u : (2+u)%10=2+u := Nat.mod_eq_of_lt (by omega)
  have hh : h=5+u := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,h2u] at hIH
    omega
  have hh1 : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
  have hhv : (h+v)%10=h+v := Nat.mod_eq_of_lt (by omega)
  have hg : g=11+2*u+v := by
    simp only [SevenColumn.lowDigit,hh1,hhv] at hHG
    omega
  have hg1 : (g+1)%10=g+1-10 := by omega
  have hgw : (g+w)%10=g+w-10 := by omega
  have hf : f=3+4*u+2*v+w := by
    simp only [SevenColumn.lowDigit,hg1,hgw] at hGF
    omega
  have hf9 : f≤9 := by
    unfold SevenColumn.carry at hFcarry
    omega
  have he9 : e≤9 := by
    unfold SevenColumn.carry at hEcarry
    omega
  by_cases hfnine : f=9
  · have hz0 : z=0 := by
      rw [hfnine] at hFcarry
      unfold SevenColumn.carry at hFcarry
      omega
    have he : e=9 := by
      simpa only [hfnine,hz0,SevenColumn.lowDigit,Nat.reduceAdd,
        Nat.add_zero,Nat.reduceMod] using hFE
    exact ⟨by omega,he9⟩
  · have hf8 : f≤8 := by omega
    have hfm1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    have hfmz : (f+z)%10=f+z := Nat.mod_eq_of_lt (by omega)
    have he : e=2*f+1+z := by
      simp only [SevenColumn.lowDigit,hfm1,hfmz] at hFE
      omega
    exact ⟨by omega,he9⟩

private theorem low_selected_ninth_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (hf9 : F 9=9) (hfr10 : DecimalDigits.carry F (L-10)=0)
    (hc8 : C 8=17) :
    DecimalDigits.carry F 10=1 ∧
    E 8=9 ∧ E 9=9 ∧ DecimalDigits.carry E 10=0 ∧
    DecimalDigits.carry E (L-10)=0 ∧
    A 8=12 ∧ A 9=18 ∧ DecimalDigits.carry A 10=1 ∧
    P 8=9 ∧ P 9=12 ∧ DecimalDigits.carry P 10=1 := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h10L : 10<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have h10N : 10<N := by have hLN := base.width_EA; omega
  have h10M : 10<M := by have hNM := base.width_AP; omega
  have h10V : 10<V := by have hMV := base.width_PC; omega
  obtain ⟨_hh7,hg7,hf7,he7,ha7,hp7,_hc7⟩ := ports.ten_tail hi7
  have hGr8 := (eThreeNinthFolded% reverse_frame) G L 8
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgr9] at hGr8
  have hgr8 : DecimalDigits.carry G (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  have hfSeven : F 7=11 := by
    simpa only [hgr8,Nat.reduceAdd] using hf7
  have hgl8 : DecimalDigits.carry G 8=0 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 7 (by omega)
    change (G 7+DecimalDigits.carry G 7)/10=0
    rw [hg7]
    omega
  have hfl8 : DecimalDigits.carry F 8=1 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 7 (by omega)
    change (F 7+DecimalDigits.carry F 7)/10=1
    rw [hfSeven]
    omega
  have hGF8 := (eThreeNinthFolded% nongrowing_emission) G L 8
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 (by omega),hg8,hgl8,hgr9] at hGF8
  have hf8 : F 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF8
  have hfl9 : DecimalDigits.carry F 9=1 := by
    change (F 8+DecimalDigits.carry F 8)/10=1
    rw [hf8,hfl8]
  have hfl10 : DecimalDigits.carry F 10=1 := by
    change (F 9+DecimalDigits.carry F 9)/10=1
    rw [hf9,hfl9]
  have hFr9 := (eThreeNinthFolded% reverse_frame) F L 9
    base.admissible_F (by omega)
  have hFr8 := (eThreeNinthFolded% reverse_frame) F L 8
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr9 hFr8
  rw [hf9,hfr10] at hFr9
  have hfr9 : DecimalDigits.carry F (L-9)=0 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hFr9.symm
  rw [hf8,hfr9] at hFr8
  have hfr8 : DecimalDigits.carry F (L-8)=0 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hFr8.symm
  have heSeven : E 7=3 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using he7
  have haSeven : A 7=6 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using ha7
  have hpSeven : P 7=7 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hp7
  have hFE8 := (eThreeNinthFolded% nongrowing_emission) F L 8
    base.admissible_F (by omega) base.mode_F
  have hFE9 := (eThreeNinthFolded% nongrowing_emission) F L 9
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hFE8 hFE9
  rw [base.map_FE 8 (by omega),hf8,hfl8,hfr9] at hFE8
  rw [base.map_FE 9 (by omega),hf9,hfl9,hfr10] at hFE9
  have he8 : E 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE8
  have he9 : E 9=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE9
  have hel8 : DecimalDigits.carry E 8=0 := by
    have hb := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 7 (by omega)
    change (E 7+DecimalDigits.carry E 7)/10=0
    rw [heSeven]
    omega
  have hel9 : DecimalDigits.carry E 9=0 := by
    change (E 8+DecimalDigits.carry E 8)/10=0
    rw [he8,hel8]
  have hel10 : DecimalDigits.carry E 10=0 := by
    change (E 9+DecimalDigits.carry E 9)/10=0
    rw [he9,hel9]
  have hal8 : DecimalDigits.carry A 8=0 := by
    have hb := DecimalDigits.carry_bounded A N base.admissible_A.2.2.1 7 (by omega)
    change (A 7+DecimalDigits.carry A 7)/10=0
    rw [haSeven]
    omega
  have hpl8 : DecimalDigits.carry P 8=0 := by
    have hb := DecimalDigits.carry_bounded P M base.admissible_P.2.2.1 7 (by omega)
    change (P 7+DecimalDigits.carry P 7)/10=0
    rw [hpSeven]
    omega
  have her9bit := (eThreeNinthFolded% port_bit) E L 9 base.admissible_E
  have her10bit := (eThreeNinthFolded% port_bit) E L 10 base.admissible_E
  have har9bit := (eThreeNinthFolded% port_bit) A N 9 base.admissible_A
  have har10bit := (eThreeNinthFolded% port_bit) A N 10 base.admissible_A
  have hpr9bit := (eThreeNinthFolded% port_bit) P M 9 base.admissible_P
  have hEr8 := (eThreeNinthFolded% reverse_frame) E L 8 base.admissible_E (by omega)
  have hEr9 := (eThreeNinthFolded% reverse_frame) E L 9 base.admissible_E (by omega)
  have hAr8 := (eThreeNinthFolded% reverse_frame) A N 8 base.admissible_A (by omega)
  have hAr9 := (eThreeNinthFolded% reverse_frame) A N 9 base.admissible_A (by omega)
  have hPr8 := (eThreeNinthFolded% reverse_frame) P M 8 base.admissible_P (by omega)
  simp only [Nat.reduceAdd] at hEr8 hEr9 hAr8 hAr9 hPr8
  have hEA8 := (eThreeNinthFolded% growing_emission) E L 8
    base.admissible_E (by omega) (by decide) base.mode_E
  have hEA9 := (eThreeNinthFolded% growing_emission) E L 9
    base.admissible_E (by omega) (by decide) base.mode_E
  have hAP8 := (eThreeNinthFolded% growing_emission) A N 8
    base.admissible_A (by omega) (by decide) base.mode_A
  have hAP9 := (eThreeNinthFolded% growing_emission) A N 9
    base.admissible_A (by omega) (by decide) base.mode_A
  have hPC8 := (eThreeNinthFolded% growing_emission) P M 8
    base.admissible_P (by omega) (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA8 hEA9 hAP8 hAP9 hPC8
  rw [base.map_EA 8 (by omega)] at hEA8
  rw [base.map_EA 9 (by omega)] at hEA9
  rw [base.map_AP 8 (by omega)] at hAP8
  rw [base.map_AP 9 (by omega)] at hAP9
  rw [base.map_PC 8 (by omega)] at hPC8
  have her9 : DecimalDigits.carry E (L-9)=0 := by
    by_cases hzero : DecimalDigits.carry E (L-9)=0
    · exact hzero
    · have hone : DecimalDigits.carry E (L-9)=1 := by omega
      have her8 : DecimalDigits.carry E (L-8)=1 := by
        rw [he8,hone] at hEr8
        simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hEr8.symm
      have ha8 : A 8=13 := by
        simpa only [he8,hel8,heSeven,her8,SevenColumn.lowDigit,
          Nat.reduceAdd,Nat.reduceMod] using hEA8
      have har8 : DecimalDigits.carry A (N-8)=1 := by
        rw [ha8] at hAr8
        unfold SevenColumn.carry at hAr8
        omega
      have hp8 : P 8=10 := by
        simpa only [ha8,hal8,haSeven,har8,SevenColumn.lowDigit,
          Nat.reduceAdd,Nat.reduceMod] using hAP8
      have hpr8 : DecimalDigits.carry P (M-8)=1 := by
        rw [hp8] at hPr8
        unfold SevenColumn.carry at hPr8
        omega
      have hbad : C 8=8 := by
        simpa only [hp8,hpl8,hpSeven,hpr8,SevenColumn.lowDigit,
          Nat.reduceAdd,Nat.reduceMod] using hPC8
      omega
  have her10 : DecimalDigits.carry E (L-10)=0 := by
    rw [he9,her9] at hEr9
    unfold SevenColumn.carry at hEr9
    omega
  have her8 : DecimalDigits.carry E (L-8)=0 := by
    rw [he8,her9] at hEr8
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hEr8.symm
  have ha8 : A 8=12 := by
    simpa only [he8,hel8,heSeven,her8,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using hEA8
  have ha9 : A 9=18 := by
    simpa only [he9,hel9,he8,her9,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using hEA9
  have har8 : DecimalDigits.carry A (N-8)=1 := by
    rw [ha8] at hAr8
    unfold SevenColumn.carry at hAr8
    omega
  have har9 : DecimalDigits.carry A (N-9)=1 := by
    rw [ha9] at hAr9
    unfold SevenColumn.carry at hAr9
    omega
  have hal9 : DecimalDigits.carry A 9=1 := by
    change (A 8+DecimalDigits.carry A 8)/10=1
    rw [ha8,hal8]
  have hal10 : DecimalDigits.carry A 10=1 := by
    change (A 9+DecimalDigits.carry A 9)/10=1
    rw [ha9,hal9]
  have hp8 : P 8=9 := by
    simpa only [ha8,hal8,haSeven,har8,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using hAP8
  have hp9 : P 9=12 := by
    simpa only [ha9,hal9,ha8,har9,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using hAP9
  have hpl9 : DecimalDigits.carry P 9=0 := by
    change (P 8+DecimalDigits.carry P 8)/10=0
    rw [hp8,hpl8]
  have hpl10 : DecimalDigits.carry P 10=1 := by
    change (P 9+DecimalDigits.carry P 9)/10=1
    rw [hp9,hpl9]
  exact ⟨hfl10,he8,he9,hel10,her10,ha8,ha9,hal10,hp8,hp9,hpl10⟩

private theorem low_two_tenth_terminal_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi9 : I 9=18) (hi10 : I 10=2)
    (hh9 : H 9=17) (hg9 : G 9=14) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (hf9 : F 9=9) (hfr10 : DecimalDigits.carry F (L-10)=0)
    (hc8 : C 8=17) :
    7≤E 10 ∧ E 10≤9 ∧ C 10=E 10+3 ∧ 10≤C 10 ∧ C 10≤12 := by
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
    low_selected_ninth_fields R K S L N M V v r q j I H G F E A P C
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
  have hFrev := (eThreeNinthFolded% reverse_frame) F L 10 base.admissible_F h10L
  have hErev := (eThreeNinthFolded% reverse_frame) E L 10 base.admissible_E h10L
  simp only [Nat.reduceAdd] at hFrev hErev
  rw [hfr10] at hFrev
  rw [her10] at hErev
  have hIH := (eThreeNinthFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  have hHG := (eThreeNinthFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  have hGF := (eThreeNinthFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE := (eThreeNinthFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [base.map_IH 10 h10L,hi10,hil10] at hIH
  rw [base.map_HG 10 h10L,hhl10] at hHG
  rw [base.map_GF 10 h10L,hgl10] at hGF
  rw [base.map_FE 10 h10L,hfl10] at hFE
  obtain ⟨he10lo,he10hi⟩ := two_tenth_four_nongrowing_bounds
    (H 10) (G 10) (F 10) (E 10)
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    (DecimalDigits.carry E (L-11))
    (by omega) (by omega) (by omega) (by omega)
    hFrev hErev hIH hHG hGF hFE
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
  exact ⟨he10lo,he10hi,hc10,by omega,by omega⟩

theorem original_fourteen_seventeen_large_tenth
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 10<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2)
    (hc10lo : 10≤C 10) (hc10hi : C 10≤12) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 8=3 ∧ (R 9=7 ∨ R 9=8) ∧ (S 9=10 ∨ S 9=11) := by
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
  have hcr10 : DecimalDigits.carry C (V-10)=1 := by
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
  have hb9 : B 9=6 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hCB9
  have hb10small : B 10≤5 := by
    unfold SevenColumn.lowDigit at hCB10
    omega
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hbl9 : DecimalDigits.carry B 9=1 := by
    change (B 8+DecimalDigits.carry B 8)/10=1
    rw [hb8,hbl8]
  have hbr11 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-11) (Nat.sub_le V 11)
  have hBr10 := (positiveBoundaryAccepted% reverse_frame) B V 10
    history.admissible_B hwidth
  simp only [Nat.reduceAdd] at hBr10
  have hbr10 : DecimalDigits.carry B (V-10)=0 := by
    unfold SevenColumn.carry at hBr10
    omega
  have hBr9 := (positiveBoundaryAccepted% reverse_frame) B V 9
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr9
  rw [hb9,hbr10] at hBr9
  have hbr9 : DecimalDigits.carry B (V-9)=0 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hBr9.symm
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
  simp only [Nat.reduceAdd] at hBD7 hBD8 hBD9
  rw [history.map_BD 7 (by omega),hb7,hbl7,hbr8] at hBD7
  rw [history.map_BD 8 (by omega),hb8,hbl8,hbr9] at hBD8
  rw [history.map_BD 9 (by omega),hb9,hbl9,hbr10] at hBD9
  have hd7 : D 7=0 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hBD7
  have hd8 : D 8=11 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hBD8
  have hd9 : D 9=13 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hBD9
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
  have hDR9 := (positiveBoundaryAccepted% nongrowing_emission) D V 9
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hDR9
  rw [history.map_DR 9 (by omega),hd9,hdl9] at hDR9
  have hr9 : R 9=7+DecimalDigits.carry D (V-10) := by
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
  exact ⟨history,hr8,by omega,by omega⟩

theorem actual_ten_eighteen_low_two_tenth_terminal
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=2) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    7≤columnSum e L 10 ∧ columnSum e L 10≤9 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    10≤columnSum c V 10 ∧ columnSum c V 10≤12 := by
  have saved := history
  obtain ⟨_old,_hs6,alternatives⟩ := actual_ten_eighteen_original_next_tenth
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9
  rcases alternatives with high | low
  · omega
  · obtain ⟨_hc7,hc8,_hc9,_hs7,_hs8,hhr10,_hgr10,hf9,hfr10,_icases⟩ := low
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
    have result := low_two_tenth_terminal_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth
      hi7 hi9 hi10 hh9 hg9 hg8 hgr9 hf9 hfr10 hc8
    exact ⟨saved,result⟩

theorem actual_ten_eighteen_low_two_tenth_original_ninth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=2) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    7≤columnSum e L 10 ∧ columnSum e L 10≤9 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    10≤columnSum c V 10 ∧ columnSum c V 10≤12 ∧
    (columnSum s W0 9=10 ∨ columnSum s W0 9=11) := by
  have saved := history
  obtain ⟨_saved,he10lo,he10hi,hc10value,hc10lo,hc10hi⟩ :=
    actual_ten_eighteen_low_two_tenth_terminal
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
    have hc10lo' : 10≤columnSum terminal V 10 := by
      rw [hcolumns 10 h10V]
      exact hc10lo
    have hc10hi' : columnSum terminal V 10≤12 := by
      rw [hcolumns 10 h10V]
      exact hc10hi
    have last := original_fourteen_seventeen_large_tenth V W0
      (columnSum terminal V) (columnSum bb V) (columnSum dd V)
      (columnSum rr V) (columnSum s W0) successors
      h10V hc6' hc7' hc8' hc9' hc10lo' hc10hi' hs5
    exact ⟨saved,he10lo,he10hi,hc10value,hc10lo,hc10hi,last.2.2.2⟩

#print axioms original_fourteen_seventeen_large_tenth
#print axioms actual_ten_eighteen_low_two_tenth_terminal
#print axioms actual_ten_eighteen_low_two_tenth_original_ninth
end Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth
