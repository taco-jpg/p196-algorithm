import P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling
import P196.Actual196C2BOneJZeroFirstGrowingNinePortScalar
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Only the v=0 / I-sixth=16 / I-seventh=9 arm is refined.
The SAME growing A-to-P map and the accepted opposite-nine theorem exclude
G-reverse-seven zero. All eight original words and their full maps stay fixed.
The three private folded-column utilities are exact accepted925d copies.
-/
namespace Actual196C2BOneJZeroFirstGrowingNinePort

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingNinePortScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

theorem first_growing_sixteen_nine_reverse_seven_one
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (h : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hv : v=0) (hiSix : I 6=16) (hiSeven : I 7=9) :
    DecimalDigits.carry G (L-7)=1 := by
  subst v
  have hL := h.width
  have hLN := h.width_EA
  have hNM := h.width_AP
  have hMV := h.width_PC
  by_cases hOne : DecimalDigits.carry G (L-7)=1
  · exact hOne
  · exfalso
    have hGzero : DecimalDigits.carry G (L-7)=0 := by
      have hb := DecimalDigits.carry_bounded G L h.admissible_G.2.2.1
        (L-7) (Nat.sub_le L 7)
      omega
    have hHr : SevenColumn.carry (H 6) (DecimalDigits.carry H (L-7))=1 := by
      simpa only [Nat.reduceAdd,h.back_H_six] using
        reverse_frame H L 6 h.admissible_H (by omega)
    have hGr : SevenColumn.carry (G 6) 0=0 := by
      simpa only [Nat.reduceAdd,h.back_G_six,hGzero] using
        reverse_frame G L 6 h.admissible_G (by omega)
    have hFr : SevenColumn.carry (F 6) (DecimalDigits.carry F (L-7))=1 := by
      have hr := reverse_frame F L 6 h.admissible_F (by omega)
      simp only [Nat.reduceAdd] at hr
      rw [hr]
      simpa only [Nat.add_zero] using h.back_F_six
    have hEr := reverse_frame E L 6 h.admissible_E (by omega)
    have hAr := reverse_frame A N 6 h.admissible_A (by omega)
    have hPr := reverse_frame P M 6 h.admissible_P (by omega)
    simp only [Nat.reduceAdd] at hEr hAr hPr
    have hCr : SevenColumn.carry (C 6) (DecimalDigits.carry C (V-7))=1 := by
      simpa only [Nat.reduceAdd,h.back_C_six] using
        reverse_frame C V 6 h.admissible_C (by omega)
    have hIH := nongrowing_emission I L 6 h.admissible_I (by omega) h.mode_I
    simp only [Nat.reduceAdd] at hIH
    rw [h.map_IH 6 (by omega),h.low_I_six,hiSix] at hIH
    have hHG := nongrowing_emission H L 6 h.admissible_H (by omega) h.mode_H
    simp only [Nat.reduceAdd] at hHG
    rw [h.map_HG 6 (by omega),h.low_H_six] at hHG
    have hGF := nongrowing_emission G L 6 h.admissible_G (by omega) h.mode_G
    simp only [Nat.reduceAdd] at hGF
    rw [h.map_GF 6 (by omega),h.low_G_six,hGzero] at hGF
    have hFE := nongrowing_emission F L 6 h.admissible_F (by omega) h.mode_F
    simp only [Nat.reduceAdd] at hFE
    rw [h.map_FE 6 (by omega),h.low_F_six] at hFE
    have hEA := growing_emission E L 6 h.admissible_E (by omega) (by decide) h.mode_E
    simp only [Nat.reduceSub] at hEA
    rw [h.map_EA 6 (by omega),h.low_E_six,h.previous_E,← hEr] at hEA
    simp only [Nat.add_zero] at hEA
    have hAP := growing_emission A N 6 h.admissible_A (by omega) (by decide) h.mode_A
    simp only [Nat.reduceSub] at hAP
    rw [h.map_AP 6 (by omega),h.low_A_six,h.previous_A,← hAr] at hAP
    simp only [Nat.add_zero] at hAP
    have hPC := growing_emission P M 6 h.admissible_P (by omega) (by decide) h.mode_P
    simp only [Nat.reduceSub] at hPC
    rw [h.map_PC 6 (by omega),h.low_P_six,h.previous_P,← hPr] at hPC
    simp only [Nat.add_zero] at hPC
    obtain ⟨hiBack7,hhBack7,hH6,hG6,hF6,_hfBack7,hE6,hA6,haBack7,hP6,_hC6,hcBack7⟩ :=
      first_growing_sixteen_zero_port_shapes
        (H 6) (G 6) (F 6) (E 6) (A 6) (P 6) (C 6)
        (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
        (DecimalDigits.carry F (L-7)) (DecimalDigits.carry E (L-7))
        (DecimalDigits.carry A (N-7)) (DecimalDigits.carry P (M-7))
        (DecimalDigits.carry C (V-7))
        (by have hb := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1 (L-7) (Nat.sub_le L 7); omega)
        (by have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1 (L-7) (Nat.sub_le L 7); omega)
        (by have hb := DecimalDigits.carry_bounded F L h.admissible_F.2.2.1 (L-7) (Nat.sub_le L 7); omega)
        (by have hb := DecimalDigits.carry_bounded E L h.admissible_E.2.2.1 (L-7) (Nat.sub_le L 7); omega)
        (by have hb := DecimalDigits.carry_bounded A N h.admissible_A.2.2.1 (N-7) (Nat.sub_le N 7); omega)
        (by have hb := DecimalDigits.carry_bounded P M h.admissible_P.2.2.1 (M-7) (Nat.sub_le M 7); omega)
        (by have hb := DecimalDigits.carry_bounded C V h.admissible_C.2.2.1 (V-7) (Nat.sub_le V 7); omega)
        hIH hHr hHG hGr hGF hFr hFE hEA hAP hPC hCr
    have hiLow7 : DecimalDigits.carry I 7=1 := by
      change (I 6+DecimalDigits.carry I 6)/10=1
      rw [hiSix,h.low_I_six]
    have hhLow7 : DecimalDigits.carry H 7=1 := by
      change (H 6+DecimalDigits.carry H 6)/10=1
      rw [hH6,h.low_H_six]
    have hgLow7 : DecimalDigits.carry G 7=0 := by
      change (G 6+DecimalDigits.carry G 6)/10=0
      rw [hG6,h.low_G_six]
    have hfLow7 : DecimalDigits.carry F 7=1 := by
      change (F 6+DecimalDigits.carry F 6)/10=1
      rw [hF6,h.low_F_six]
    have heLow7 : DecimalDigits.carry E 7=1 := by
      change (E 6+DecimalDigits.carry E 6)/10=1
      rw [hE6,h.low_E_six]
    have haLow7 : DecimalDigits.carry A 7=0 := by
      change (A 6+DecimalDigits.carry A 6)/10=0
      rw [hA6,h.low_A_six]
    have hpLow7 : DecimalDigits.carry P 7=1 := by
      change (P 6+DecimalDigits.carry P 6)/10=1
      rw [hP6,h.low_P_six]
    have hiBack8 : DecimalDigits.carry I (L-8)=0 := by
      have hr := reverse_frame I L 7 h.admissible_I (by omega)
      simp only [Nat.reduceAdd,hiSeven,hiBack7,SevenColumn.carry] at hr
      omega
    have hH7 : H 7=9 := by
      have he := nongrowing_emission I L 7 h.admissible_I (by omega) h.mode_I
      simp only [Nat.reduceAdd] at he
      rw [h.map_IH 7 (by omega),hiSeven,hiLow7,hiBack8] at he
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    have hhBack8 : DecimalDigits.carry H (L-8)=0 := by
      have hr := reverse_frame H L 7 h.admissible_H (by omega)
      simp only [Nat.reduceAdd,hH7,hhBack7,SevenColumn.carry] at hr
      omega
    have hG7 : G 7=9 := by
      have he := nongrowing_emission H L 7 h.admissible_H (by omega) h.mode_H
      simp only [Nat.reduceAdd] at he
      rw [h.map_HG 7 (by omega),hH7,hhLow7,hhBack8] at he
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    have hgBack8 : DecimalDigits.carry G (L-8)=0 := by
      have hr := reverse_frame G L 7 h.admissible_G (by omega)
      simp only [Nat.reduceAdd,hG7,hGzero,SevenColumn.carry] at hr
      omega
    have hF7 : F 7=18 := by
      have he := nongrowing_emission G L 7 h.admissible_G (by omega) h.mode_G
      simp only [Nat.reduceAdd] at he
      rw [h.map_GF 7 (by omega),hG7,hgLow7,hgBack8] at he
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    have hfEight := DecimalDigits.carry_bounded F L h.admissible_F.2.2.1
      (L-8) (Nat.sub_le L 8)
    have hE7 : E 7=17+DecimalDigits.carry F (L-8) := by
      have he := nongrowing_emission F L 7 h.admissible_F (by omega) h.mode_F
      simp only [Nat.reduceAdd] at he
      rw [h.map_FE 7 (by omega),hF7,hfLow7] at he
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    have heBack7 : DecimalDigits.carry E (L-7)=1 := by
      have hb := DecimalDigits.carry_bounded E L h.admissible_E.2.2.1
        (L-8) (Nat.sub_le L 8)
      have hr := reverse_frame E L 7 h.admissible_E (by omega)
      simp only [Nat.reduceAdd,SevenColumn.carry] at hr
      rw [hE7] at hr
      omega
    have hA7 : A 7=10+DecimalDigits.carry F (L-8) := by
      have he := growing_emission E L 7 h.admissible_E (by omega) (by decide) h.mode_E
      simp only [Nat.reduceSub] at he
      rw [h.map_EA 7 (by omega),hE7,heLow7,hE6,heBack7] at he
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    have hpBack7 : DecimalDigits.carry P (M-7)=0 := by
      have hz :=
        P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
          A P N M 6 h.admissible_A h.admissible_P h.width_AP.symm
          (by omega) h.mode_A h.map_AP hA6
          (by simpa only [Nat.reduceAdd] using haLow7)
          (by simpa only [Nat.reduceAdd] using haBack7)
      simpa only [Nat.reduceAdd] using hz
    have hP7 : P 7=DecimalDigits.carry F (L-8) := by
      have he := growing_emission A N 7 h.admissible_A (by omega) (by decide) h.mode_A
      simp only [Nat.reduceSub] at he
      rw [h.map_AP 7 (by omega),hA7,haLow7,hA6,haBack7] at he
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    have hC7 : C 7=7+DecimalDigits.carry F (L-8) := by
      have he := growing_emission P M 7 h.admissible_P (by omega) (by decide) h.mode_P
      simp only [Nat.reduceSub] at he
      rw [h.map_PC 7 (by omega),hP7,hpLow7,hP6,hpBack7] at he
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    have hcEight := DecimalDigits.carry_bounded C V h.admissible_C.2.2.1
      (V-8) (Nat.sub_le V 8)
    have hlast := reverse_frame C V 7 h.admissible_C (by omega)
    simp only [Nat.reduceAdd,SevenColumn.carry] at hlast
    rw [hC7,hcBack7] at hlast
    omega

#print axioms first_growing_sixteen_nine_reverse_seven_one

end Actual196C2BOneJZeroFirstGrowingNinePort
