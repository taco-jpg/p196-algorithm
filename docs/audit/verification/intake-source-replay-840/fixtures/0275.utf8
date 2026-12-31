import Lean
import P196.Actual196FirstGrowingFifteenRemainingScalar
import P196.Actual196FirstGrowingFifteenETwoCoupling

/-!
Retain all eight SAME words while refining the selected I15 branch.
The E2 alternative remains in the sixth-column frame. Its separate exclusion
is an explicit input only to the remaining eighth-column refinement.
All folded-map utilities reference the exact accepted E2 parent.
-/
namespace Actual196FirstGrowingFifteenRemainingCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenRemainingScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "remainingFolded%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

private theorem remaining_column_indices (L N M V : Nat)
    (hL : 8≤L) (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    (6<L ∧ 7<L) ∧ (6<N ∧ 7<N) ∧
      (6<M ∧ 7<M) ∧ (6<V ∧ 7<V) := by
  omega

structure FifteenSixthAlternativesFrame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  previous : FirstGrowingEighthFrame L N M V v I H G F E A P C
  original_fifteen : I 6=15
  original_v_zero : v=0
  h_six : H 6=12
  g_six : G 6=5
  f_six : F 6=11+DecimalDigits.carry G (L-7)
  e_six : E 6=2+2*DecimalDigits.carry G (L-7)+DecimalDigits.carry F (L-7)
  i_reverse_seven : DecimalDigits.carry I (L-7)=1
  h_reverse_seven : DecimalDigits.carry H (L-7)=0
  i_lower_seven : DecimalDigits.carry I 7=1
  h_lower_seven : DecimalDigits.carry H 7=1
  g_lower_seven : DecimalDigits.carry G 7=0
  sixth_cases :
    (E 6=2 ∧ DecimalDigits.carry G (L-7)=0 ∧ DecimalDigits.carry F (L-7)=0) ∨
    (E 6=3 ∧ DecimalDigits.carry G (L-7)=0 ∧ DecimalDigits.carry F (L-7)=1) ∨
    (E 6=4 ∧ DecimalDigits.carry G (L-7)=1 ∧ DecimalDigits.carry F (L-7)=0)

theorem refine_fifteen_sixth_alternatives
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hi15 : I 6=15) :
    FifteenSixthAlternativesFrame L N M V v I H G F E A P C := by
  obtain ⟨⟨hL6,_hL7⟩,⟨hN6,_hN7⟩,⟨hM6,_hM7⟩,⟨hV6,_hV7⟩⟩ :=
    remaining_column_indices L N M V hs.width hs.width_EA hs.width_AP hs.width_PC
  have hGr := (remainingFolded% reverse_frame) G L 6 hs.admissible_G hL6
  have hFr := (remainingFolded% reverse_frame) F L 6 hs.admissible_F hL6
  change SevenColumn.carry (G 6) (DecimalDigits.carry G (L-7))=
    DecimalDigits.carry G (L-6) at hGr
  change SevenColumn.carry (F 6) (DecimalDigits.carry F (L-7))=
    DecimalDigits.carry F (L-6) at hFr
  rw [hs.back_G_six] at hGr
  have hFrsum : SevenColumn.carry (F 6) (DecimalDigits.carry F (L-7))+v=1 := by
    rw [hFr]
    exact hs.back_F_six
  have hEr := (remainingFolded% reverse_frame) E L 6 hs.admissible_E hL6
  have hAr := (remainingFolded% reverse_frame) A N 6 hs.admissible_A hN6
  have hPr := (remainingFolded% reverse_frame) P M 6 hs.admissible_P hM6
  have hCr := (remainingFolded% reverse_frame) C V 6 hs.admissible_C hV6
  change SevenColumn.carry (E 6) (DecimalDigits.carry E (L-7))=
    DecimalDigits.carry E (L-6) at hEr
  change SevenColumn.carry (A 6) (DecimalDigits.carry A (N-7))=
    DecimalDigits.carry A (N-6) at hAr
  change SevenColumn.carry (P 6) (DecimalDigits.carry P (M-7))=
    DecimalDigits.carry P (M-6) at hPr
  change SevenColumn.carry (C 6) (DecimalDigits.carry C (V-7))=
    DecimalDigits.carry C (V-6) at hCr
  rw [hs.back_C_six] at hCr
  have hIH := (remainingFolded% nongrowing_emission) I L 6 hs.admissible_I hL6 hs.mode_I
  have hHG := (remainingFolded% nongrowing_emission) H L 6 hs.admissible_H hL6 hs.mode_H
  have hGF := (remainingFolded% nongrowing_emission) G L 6 hs.admissible_G hL6 hs.mode_G
  have hFE := (remainingFolded% nongrowing_emission) F L 6 hs.admissible_F hL6 hs.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [hs.map_IH 6 hL6,hi15,hs.low_I_six] at hIH
  rw [hs.map_HG 6 hL6,hs.low_H_six] at hHG
  rw [hs.map_GF 6 hL6,hs.low_G_six] at hGF
  rw [hs.map_FE 6 hL6,hs.low_F_six] at hFE
  have hEA := (remainingFolded% growing_emission) E L 6 hs.admissible_E hL6 (by decide) hs.mode_E
  have hAP := (remainingFolded% growing_emission) A N 6 hs.admissible_A hN6 (by decide) hs.mode_A
  have hPC := (remainingFolded% growing_emission) P M 6 hs.admissible_P hM6 (by decide) hs.mode_P
  simp only [Nat.reduceSub] at hEA hAP hPC
  rw [hs.map_EA 6 hN6,hs.low_E_six,hs.previous_E,←hEr] at hEA
  rw [hs.map_AP 6 hM6,hs.low_A_six,hs.previous_A,←hAr] at hAP
  rw [hs.map_PC 6 hV6,hs.low_P_six,hs.previous_P,←hPr] at hPC
  obtain ⟨hv0,hir1,hhr0,hh6,hg6,hf6,he6,hcases⟩ :=
    fifteen_sixth_same_emission_cases
      (H 6) (G 6) (F 6) (E 6) (A 6) (P 6) (C 6) v
      (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
      (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
      (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
      (DecimalDigits.carry P (M-7)) (DecimalDigits.carry C (V-7))
      (hs.admissible_E.2.2.1 6 hL6) (hs.admissible_P.2.2.1 6 hM6) hs.bit
      ((remainingFolded% port_bit) I L 7 hs.admissible_I)
      ((remainingFolded% port_bit) H L 7 hs.admissible_H)
      ((remainingFolded% port_bit) G L 7 hs.admissible_G)
      ((remainingFolded% port_bit) F L 7 hs.admissible_F)
      ((remainingFolded% port_bit) E L 7 hs.admissible_E)
      ((remainingFolded% port_bit) A N 7 hs.admissible_A)
      ((remainingFolded% port_bit) P M 7 hs.admissible_P)
      ((remainingFolded% port_bit) C V 7 hs.admissible_C)
      hIH hHG hGr hGF hFrsum hFE hEA hAP hPC hCr
  have hil7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    rw [hi15,hs.low_I_six]
  have hhl7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    rw [hh6,hs.low_H_six]
  have hgl7 : DecimalDigits.carry G 7=0 := by
    change (G 6+DecimalDigits.carry G 6)/10=0
    rw [hg6,hs.low_G_six]
  exact {
    previous := hs
    original_fifteen := hi15
    original_v_zero := hv0
    h_six := hh6
    g_six := hg6
    f_six := hf6
    e_six := he6
    i_reverse_seven := hir1
    h_reverse_seven := hhr0
    i_lower_seven := hil7
    h_lower_seven := hhl7
    g_lower_seven := hgl7
    sixth_cases := hcases }

structure FifteenRemainingFrame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  previous : FirstGrowingEighthRestriction L N M V v I H G F E A P C
  sixth : FifteenSixthAlternativesFrame L N M V v I H G F E A P C
  e_not_two : E 6≠2
  remaining_cases :
    (E 6=3 ∧ (I 7=10 ∨ I 7=11 ∨ I 7=14)) ∨
    (E 6=4 ∧ (I 7=11 ∨ I 7=12 ∨ I 7=14))

theorem refine_fifteen_remaining_frame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthRestriction L N M V v I H G F E A P C)
    (hi15 : I 6=15) (hne : E 6≠2) :
    FifteenRemainingFrame L N M V v I H G F E A P C := by
  have h := hs.1
  have sf := refine_fifteen_sixth_alternatives L N M V v I H G F E A P C h hi15
  have hibounds : 9≤I 7 ∧ I 7≤14 := by
    rcases hs.2 with hcase | hcase | hcase | hcase
    · exact hcase.2.2
    · have hbad : 15=16 := hi15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=16 := hi15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=17 := hi15.symm.trans hcase.2.1
      cases hbad
  have hresidual :
      (E 6=3 ∧ DecimalDigits.carry G (L-7)=0 ∧ DecimalDigits.carry F (L-7)=1) ∨
      (E 6=4 ∧ DecimalDigits.carry G (L-7)=1 ∧ DecimalDigits.carry F (L-7)=0) := by
    rcases sf.sixth_cases with hcase | hcase | hcase
    · exact False.elim (hne hcase.1)
    · exact Or.inl hcase
    · exact Or.inr hcase
  have hL7 : 7<L := Nat.lt_of_lt_of_le (by decide : 7<8) h.width
  have hIr := (remainingFolded% reverse_frame) I L 7 h.admissible_I hL7
  have hHr := (remainingFolded% reverse_frame) H L 7 h.admissible_H hL7
  have hGr := (remainingFolded% reverse_frame) G L 7 h.admissible_G hL7
  have hFr := (remainingFolded% reverse_frame) F L 7 h.admissible_F hL7
  simp only [Nat.reduceAdd] at hIr hHr hGr hFr
  rw [sf.i_reverse_seven] at hIr
  rw [sf.h_reverse_seven] at hHr
  have hIH := (remainingFolded% nongrowing_emission) I L 7 h.admissible_I hL7 h.mode_I
  have hHG := (remainingFolded% nongrowing_emission) H L 7 h.admissible_H hL7 h.mode_H
  have hGF := (remainingFolded% nongrowing_emission) G L 7 h.admissible_G hL7 h.mode_G
  simp only [Nat.reduceAdd] at hIH hHG hGF
  rw [h.map_IH 7 hL7,sf.i_lower_seven] at hIH
  rw [h.map_HG 7 hL7,sf.h_lower_seven] at hHG
  rw [h.map_GF 7 hL7,sf.g_lower_seven] at hGF
  have hcases := fifteen_remaining_eighth_cases
    (E 6) (I 7) (H 7) (G 7) (F 7)
    (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    hibounds.1 hibounds.2 (h.admissible_G.2.2.1 7 hL7)
    ((remainingFolded% port_bit) I L 8 h.admissible_I)
    ((remainingFolded% port_bit) H L 8 h.admissible_H)
    ((remainingFolded% port_bit) G L 8 h.admissible_G)
    ((remainingFolded% port_bit) F L 8 h.admissible_F)
    hIr hHr hGr hFr hIH hHG hGF hresidual
  exact ⟨hs,sf,hne,hcases⟩

theorem fifteen_remaining_frame_preserves
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingFrame L N M V v I H G F E A P C) :
    FirstGrowingEighthRestriction L N M V v I H G F E A P C :=
  hs.previous


private theorem remaining_sixth_tail
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingFrame L N M V v I H G F E A P C) :
    A 6=E 6+7 ∧ P 6=E 6+4 ∧ C 6=E 6+6 := by
  have h := hs.previous.1
  have hv0 := hs.sixth.original_v_zero
  have he : E 6=3 ∨ E 6=4 := by
    rcases hs.remaining_cases with hcase | hcase
    · exact Or.inl hcase.1
    · exact Or.inr hcase.1
  obtain ⟨⟨hL6,_hL7⟩,⟨hN6,_hN7⟩,⟨hM6,_hM7⟩,⟨hV6,_hV7⟩⟩ :=
    remaining_column_indices L N M V h.width h.width_EA h.width_AP h.width_PC
  have hEr := (remainingFolded% reverse_frame) E L 6 h.admissible_E hL6
  have hAr := (remainingFolded% reverse_frame) A N 6 h.admissible_A hN6
  have hPr := (remainingFolded% reverse_frame) P M 6 h.admissible_P hM6
  simp only [Nat.reduceAdd] at hEr hAr hPr
  have hEA := (remainingFolded% growing_emission) E L 6 h.admissible_E hL6 (by decide) h.mode_E
  have hAP := (remainingFolded% growing_emission) A N 6 h.admissible_A hN6 (by decide) h.mode_A
  have hPC := (remainingFolded% growing_emission) P M 6 h.admissible_P hM6 (by decide) h.mode_P
  simp only [Nat.reduceSub] at hEA hAP hPC
  rw [h.map_EA 6 hN6,h.low_E_six,h.previous_E,hv0,Nat.add_zero,←hEr] at hEA
  rw [h.map_AP 6 hM6,h.low_A_six,h.previous_A,hv0,Nat.add_zero,←hAr] at hAP
  rw [h.map_PC 6 hV6,h.low_P_six,h.previous_P,hv0,Nat.add_zero,←hPr] at hPC
  exact fifteen_remaining_sixth_terminal_fields
    (E 6) (A 6) (P 6) (C 6)
    (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
    (DecimalDigits.carry P (M-7)) he
    ((remainingFolded% port_bit) E L 7 h.admissible_E)
    ((remainingFolded% port_bit) A N 7 h.admissible_A)
    ((remainingFolded% port_bit) P M 7 h.admissible_P)
    hEA hAP hPC

private theorem remaining_three_fourteen
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingFrame L N M V v I H G F E A P C)
    (ha6 : A 6=E 6+7) (hp6 : P 6=E 6+4)
    (he3 : E 6=3) (hi14 : I 7=14) : C 7=10 ∨ C 7=11 := by
  have h := hs.previous.1
  have sf := hs.sixth
  have hback : DecimalDigits.carry G (L-7)=0 ∧
      DecimalDigits.carry F (L-7)=1 := by
    rcases sf.sixth_cases with hcase | hcase | hcase
    · have hbad : 3=2 := he3.symm.trans hcase.1
      cases hbad
    · exact hcase.2
    · have hbad : 3=4 := he3.symm.trans hcase.1
      cases hbad
  have hf6 : F 6=11 := by
    simpa only [hback.1,Nat.add_zero] using sf.f_six
  have ha10 : A 6=10 := by
    simpa only [he3,Nat.reduceAdd] using ha6
  have hp7 : P 6=7 := by
    simpa only [he3,Nat.reduceAdd] using hp6
  have hfl7 : DecimalDigits.carry F 7=1 := by
    change (F 6+DecimalDigits.carry F 6)/10=1
    rw [hf6,h.low_F_six]
  have hel7 : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    rw [he3,h.low_E_six]
  have hal7 : DecimalDigits.carry A 7=1 := by
    change (A 6+DecimalDigits.carry A 6)/10=1
    rw [ha10,h.low_A_six]
  have hpl7 : DecimalDigits.carry P 7=0 := by
    change (P 6+DecimalDigits.carry P 6)/10=0
    rw [hp7,h.low_P_six]
  obtain ⟨⟨_hL6,hL7⟩,⟨_hN6,hN7⟩,⟨_hM6,hM7⟩,⟨_hV6,hV7⟩⟩ :=
    remaining_column_indices L N M V h.width h.width_EA h.width_AP h.width_PC
  have hHr := (remainingFolded% reverse_frame) H L 7 h.admissible_H hL7
  have hGr := (remainingFolded% reverse_frame) G L 7 h.admissible_G hL7
  have hEr := (remainingFolded% reverse_frame) E L 7 h.admissible_E hL7
  have hAr := (remainingFolded% reverse_frame) A N 7 h.admissible_A hN7
  have hPr := (remainingFolded% reverse_frame) P M 7 h.admissible_P hM7
  simp only [Nat.reduceAdd] at hHr hGr hEr hAr hPr
  rw [sf.h_reverse_seven] at hHr
  rw [hback.1] at hGr
  have hIH := (remainingFolded% nongrowing_emission) I L 7 h.admissible_I hL7 h.mode_I
  have hHG := (remainingFolded% nongrowing_emission) H L 7 h.admissible_H hL7 h.mode_H
  have hGF := (remainingFolded% nongrowing_emission) G L 7 h.admissible_G hL7 h.mode_G
  have hFE := (remainingFolded% nongrowing_emission) F L 7 h.admissible_F hL7 h.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [h.map_IH 7 hL7,hi14,sf.i_lower_seven] at hIH
  rw [h.map_HG 7 hL7,sf.h_lower_seven] at hHG
  rw [h.map_GF 7 hL7,sf.g_lower_seven] at hGF
  rw [h.map_FE 7 hL7,hfl7] at hFE
  have hEA := (remainingFolded% growing_emission) E L 7 h.admissible_E hL7 (by decide) h.mode_E
  have hAP := (remainingFolded% growing_emission) A N 7 h.admissible_A hN7 (by decide) h.mode_A
  have hPC := (remainingFolded% growing_emission) P M 7 h.admissible_P hM7 (by decide) h.mode_P
  simp only [Nat.reduceSub] at hEA hAP hPC
  rw [h.map_EA 7 hN7,hel7,he3,←hEr] at hEA
  rw [h.map_AP 7 hM7,hal7,ha10,←hAr] at hAP
  rw [h.map_PC 7 hV7,hpl7,hp7,←hPr] at hPC
  obtain ⟨_hh,_hg,_hf,_he,_ha,_hp,_hc,hcases⟩ :=
    fifteen_e_three_fourteen_terminal_fields
      (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7)
      (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
      (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
      (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
      (DecimalDigits.carry P (M-8))
      ((remainingFolded% port_bit) I L 8 h.admissible_I)
      ((remainingFolded% port_bit) H L 8 h.admissible_H)
      ((remainingFolded% port_bit) G L 8 h.admissible_G)
      ((remainingFolded% port_bit) F L 8 h.admissible_F)
      ((remainingFolded% port_bit) E L 8 h.admissible_E)
      ((remainingFolded% port_bit) A N 8 h.admissible_A)
      ((remainingFolded% port_bit) P M 8 h.admissible_P)
      hHr hGr hIH hHG hGF hFE hEA hAP hPC
  exact hcases

structure FifteenRemainingTerminalFrame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  previous : FifteenRemainingFrame L N M V v I H G F E A P C
  a_six : A 6=E 6+7
  p_six : P 6=E 6+4
  c_six : C 6=E 6+6
  e_three_fourteen : E 6=3 → I 7=14 → C 7=10 ∨ C 7=11

theorem refine_fifteen_remaining_terminal_frame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingFrame L N M V v I H G F E A P C) :
    FifteenRemainingTerminalFrame L N M V v I H G F E A P C := by
  obtain ⟨ha,hp,hc⟩ := remaining_sixth_tail L N M V v I H G F E A P C hs
  exact ⟨hs,ha,hp,hc,remaining_three_fourteen L N M V v I H G F E A P C hs ha hp⟩

theorem fifteen_remaining_selected_terminal_cases
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (hselected : E 6=4 ∨ (E 6=3 ∧ I 7=14)) :
    (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10 := by
  rcases hselected with he4 | ⟨he3,hi14⟩
  · exact Or.inr (by simpa only [he4,Nat.reduceAdd] using hs.c_six)
  · exact Or.inl ⟨by simpa only [he3,Nat.reduceAdd] using hs.c_six,
      hs.e_three_fourteen he3 hi14⟩

theorem fifteen_remaining_terminal_frame_preserves
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C) :
    FifteenRemainingFrame L N M V v I H G F E A P C :=
  hs.previous

#print axioms refine_fifteen_sixth_alternatives
#print axioms refine_fifteen_remaining_frame
#print axioms fifteen_remaining_frame_preserves
#print axioms refine_fifteen_remaining_terminal_frame
#print axioms fifteen_remaining_selected_terminal_cases
#print axioms fifteen_remaining_terminal_frame_preserves

end Actual196FirstGrowingFifteenRemainingCoupling
