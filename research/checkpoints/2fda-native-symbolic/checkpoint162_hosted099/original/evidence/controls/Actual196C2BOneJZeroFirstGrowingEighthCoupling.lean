import P196.Foundations.LychrelDigitSums
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

/-!
A SAME-word attachment of the new first-growing eighth-column scalar.
All eight admissible words, exact widths, modes and seven complete maps remain
in the input and in the returned restriction. The earlier actual-history
record supplies the I/H/G/F ports; the following original growing chain
supplies E/A/P/C. This theorem does not assert that entrance by itself.
The three private folded-column utilities are exact accepted925d copies,
with zero independent helper credit.
-/
namespace Actual196C2BOneJZeroFirstGrowingEighthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthScalar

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

structure FirstGrowingEighthFrame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  width : 8≤L
  width_EA : L+1=N
  width_AP : N+1=M
  width_PC : M+1=V
  bit : v<2
  admissible_I : Admissible L I
  admissible_H : Admissible L H
  admissible_G : Admissible L G
  admissible_F : Admissible L F
  admissible_E : Admissible L E
  admissible_A : Admissible N A
  admissible_P : Admissible M P
  admissible_C : Admissible V C
  mode_I : DecimalDigits.carry I L=0
  mode_H : DecimalDigits.carry H L=0
  mode_G : DecimalDigits.carry G L=0
  mode_F : DecimalDigits.carry F L=0
  mode_E : DecimalDigits.carry E L=1
  mode_A : DecimalDigits.carry A N=1
  mode_P : DecimalDigits.carry P M=1
  map_IH : ∀ i, i<L → nextColumns I L i=H i
  map_HG : ∀ i, i<L → nextColumns H L i=G i
  map_GF : ∀ i, i<L → nextColumns G L i=F i
  map_FE : ∀ i, i<L → nextColumns F L i=E i
  map_EA : ∀ i, i<N → nextColumns E L i=A i
  map_AP : ∀ i, i<M → nextColumns A N i=P i
  map_PC : ∀ i, i<V → nextColumns P M i=C i
  low_I_six : DecimalDigits.carry I 6=1
  low_H_six : DecimalDigits.carry H 6=1
  low_G_six : DecimalDigits.carry G 6=1
  low_F_six : DecimalDigits.carry F 6=0
  low_E_six : DecimalDigits.carry E 6=1
  low_A_six : DecimalDigits.carry A 6=0
  low_P_six : DecimalDigits.carry P 6=1
  back_I_six : DecimalDigits.carry I (L-6)=1
  back_H_six : DecimalDigits.carry H (L-6)=1
  back_G_six : DecimalDigits.carry G (L-6)=v
  back_F_six : DecimalDigits.carry F (L-6)+v=1
  back_C_six : DecimalDigits.carry C (V-6)=1
  previous_E : E 5=16+v
  previous_A : A 5=6+v
  previous_P : P 5=11+v
  i_six_lower : 15≤I 6
  i_six_upper : I 6≤17

def FirstGrowingEighthRestriction
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop :=
  FirstGrowingEighthFrame L N M V v I H G F E A P C ∧
  ((v=0 ∧ I 6=15 ∧ 9≤I 7 ∧ I 7≤14) ∨
   (v=0 ∧ I 6=16 ∧ (I 7≤4 ∨ I 7=9)) ∨
   (v=1 ∧ I 6=16 ∧ 9≤I 7) ∨
   (v=1 ∧ I 6=17 ∧ (I 7≤9 ∨ 14≤I 7)))

theorem first_growing_eighth_from_same_maps
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (h : FirstGrowingEighthFrame L N M V v I H G F E A P C) :
    FirstGrowingEighthRestriction L N M V v I H G F E A P C := by
  have hL := h.width
  have hLN := h.width_EA
  have hNM := h.width_AP
  have hMV := h.width_PC
  have hi6lo := h.i_six_lower
  have hi6hi := h.i_six_upper
  have hIr : SevenColumn.carry (I 6) (DecimalDigits.carry I (L-7))=1 := by
    simpa only [Nat.reduceAdd,h.back_I_six] using
      reverse_frame I L 6 h.admissible_I (by omega)
  have hHr : SevenColumn.carry (H 6) (DecimalDigits.carry H (L-7))=1 := by
    simpa only [Nat.reduceAdd,h.back_H_six] using
      reverse_frame H L 6 h.admissible_H (by omega)
  have hGr : SevenColumn.carry (G 6) (DecimalDigits.carry G (L-7))=v := by
    simpa only [Nat.reduceAdd,h.back_G_six] using
      reverse_frame G L 6 h.admissible_G (by omega)
  have hFr : SevenColumn.carry (F 6) (DecimalDigits.carry F (L-7))+v=1 := by
    have hr := reverse_frame F L 6 h.admissible_F (by omega)
    simp only [Nat.reduceAdd] at hr
    rw [hr]
    exact h.back_F_six
  have hEr : SevenColumn.carry (E 6) (DecimalDigits.carry E (L-7))=
      DecimalDigits.carry E (L-6) := by
    simpa only [Nat.reduceAdd] using
      reverse_frame E L 6 h.admissible_E (by omega)
  have hAr : SevenColumn.carry (A 6) (DecimalDigits.carry A (N-7))=
      DecimalDigits.carry A (N-6) := by
    simpa only [Nat.reduceAdd] using
      reverse_frame A N 6 h.admissible_A (by omega)
  have hPr : SevenColumn.carry (P 6) (DecimalDigits.carry P (M-7))=
      DecimalDigits.carry P (M-6) := by
    simpa only [Nat.reduceAdd] using
      reverse_frame P M 6 h.admissible_P (by omega)
  have hCr : SevenColumn.carry (C 6) (DecimalDigits.carry C (V-7))=1 := by
    simpa only [Nat.reduceAdd,h.back_C_six] using
      reverse_frame C V 6 h.admissible_C (by omega)
  have hIH := nongrowing_emission I L 6 h.admissible_I (by omega) h.mode_I
  simp only [Nat.reduceAdd] at hIH
  rw [h.map_IH 6 (by omega),h.low_I_six] at hIH
  have hHG := nongrowing_emission H L 6 h.admissible_H (by omega) h.mode_H
  simp only [Nat.reduceAdd] at hHG
  rw [h.map_HG 6 (by omega),h.low_H_six] at hHG
  have hGF := nongrowing_emission G L 6 h.admissible_G (by omega) h.mode_G
  simp only [Nat.reduceAdd] at hGF
  rw [h.map_GF 6 (by omega),h.low_G_six] at hGF
  have hFE := nongrowing_emission F L 6 h.admissible_F (by omega) h.mode_F
  simp only [Nat.reduceAdd] at hFE
  rw [h.map_FE 6 (by omega),h.low_F_six] at hFE
  have hEA := growing_emission E L 6 h.admissible_E (by omega) (by decide) h.mode_E
  simp only [Nat.reduceSub] at hEA
  rw [h.map_EA 6 (by omega),h.low_E_six,h.previous_E,← hEr] at hEA
  have hAP := growing_emission A N 6 h.admissible_A (by omega) (by decide) h.mode_A
  simp only [Nat.reduceSub] at hAP
  rw [h.map_AP 6 (by omega),h.low_A_six,h.previous_A,← hAr] at hAP
  have hPC := growing_emission P M 6 h.admissible_P (by omega) (by decide) h.mode_P
  simp only [Nat.reduceSub] at hPC
  rw [h.map_PC 6 (by omega),h.low_P_six,h.previous_P,← hPr] at hPC
  have hIl7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    rw [h.low_I_six]
    omega
  have hIback7 : SevenColumn.carry (I 7) (DecimalDigits.carry I (L-8))=
      DecimalDigits.carry I (L-7) := by
    simpa only [Nat.reduceAdd] using
      reverse_frame I L 7 h.admissible_I (by omega)
  have hHback7 : SevenColumn.carry (H 7) (DecimalDigits.carry H (L-8))=
      DecimalDigits.carry H (L-7) := by
    simpa only [Nat.reduceAdd] using
      reverse_frame H L 7 h.admissible_H (by omega)
  have hIH7 := nongrowing_emission I L 7 h.admissible_I (by omega) h.mode_I
  simp only [Nat.reduceAdd] at hIH7
  rw [h.map_IH 7 (by omega),hIl7] at hIH7
  refine ⟨h,?_⟩
  apply case_one_eighth_coupled_cases
    (I 6) (H 6) (G 6) (F 6) (E 6) (A 6) (P 6) (C 6) (I 7) (H 7)
    v (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
    (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
    (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
    (DecimalDigits.carry P (M-7)) (DecimalDigits.carry C (V-7))
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    h.bit hi6lo hi6hi
    (h.admissible_E.2.2.1 6 (by omega))
    (h.admissible_A.2.2.1 6 (by omega))
    (h.admissible_P.2.2.1 6 (by omega))
    (h.admissible_C.2.2.1 6 (by omega))
    (h.admissible_I.2.2.1 7 (by omega))
    (h.admissible_H.2.2.1 7 (by omega))
    (by have hb := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1 (L-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1 (L-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded G L h.admissible_G.2.2.1 (L-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded F L h.admissible_F.2.2.1 (L-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded E L h.admissible_E.2.2.1 (L-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded A N h.admissible_A.2.2.1 (N-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded P M h.admissible_P.2.2.1 (M-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded C V h.admissible_C.2.2.1 (V-7) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1 (L-8) (by omega); omega)
    (by have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1 (L-8) (by omega); omega)
    hIr hIH hHr hHG hGr hGF hFr hFE hEA hAP hPC hCr hIback7 hIH7 hHback7

#print axioms first_growing_eighth_from_same_maps

end Actual196C2BOneJZeroFirstGrowingEighthCoupling
