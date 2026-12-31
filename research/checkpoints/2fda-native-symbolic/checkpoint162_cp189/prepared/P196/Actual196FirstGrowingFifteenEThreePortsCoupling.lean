import Lean
import P196.Actual196FirstGrowingFifteenEThreePortsScalar
import P196.Actual196FirstGrowingFifteenRemainingCoupling
import P196.Actual196FirstGrowingFifteenTwoMapCoupling

/-!
Refine the SAME retained E3 words and incoming q/J/I maps.
The two reverse-port alternatives are explicit inputs to the word record;
the actual companion derives them from the original successor history.
No incoming witness is replaced and no new actual entrance is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreePortsCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenEThreePortsScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeFolded%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

private theorem seventh_indices (L N M V : Nat)
    (hL : 8≤L) (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    7<L ∧ 7<N ∧ 7<M ∧ 7<V := by
  omega

private theorem selected_incoming_indices (K S L : Nat)
    (hK : 8≤K) (hKS : K+1=S) (hSL : S+1=L) :
    7<K ∧ 8<S ∧ 8<L := by
  omega

private structure EThreeSixthFields
    (L : Nat) (G F E A P C : Nat → Nat) : Prop where
  g_reverse : DecimalDigits.carry G (L-7)=0
  f_reverse : DecimalDigits.carry F (L-7)=1
  f_six : F 6=11
  a_six : A 6=10
  p_six : P 6=7
  c_six : C 6=9
  f_lower : DecimalDigits.carry F 7=1
  e_lower : DecimalDigits.carry E 7=0
  a_lower : DecimalDigits.carry A 7=1
  p_lower : DecimalDigits.carry P 7=0

private theorem e_three_sixth_fields
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (he3 : E 6=3) : EThreeSixthFields L G F E A P C := by
  have sf := hs.previous.sixth
  have h := hs.previous.previous.1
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
  have ha6 : A 6=10 := by
    simpa only [he3,Nat.reduceAdd] using hs.a_six
  have hp6 : P 6=7 := by
    simpa only [he3,Nat.reduceAdd] using hs.p_six
  have hc6 : C 6=9 := by
    simpa only [he3,Nat.reduceAdd] using hs.c_six
  have hfl : DecimalDigits.carry F 7=1 := by
    change (F 6+DecimalDigits.carry F 6)/10=1
    rw [hf6,h.low_F_six]
  have hel : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    rw [he3,h.low_E_six]
  have hal : DecimalDigits.carry A 7=1 := by
    change (A 6+DecimalDigits.carry A 6)/10=1
    rw [ha6,h.low_A_six]
  have hpl : DecimalDigits.carry P 7=0 := by
    change (P 6+DecimalDigits.carry P 6)/10=0
    rw [hp6,h.low_P_six]
  exact ⟨hback.1,hback.2,hf6,ha6,hp6,hc6,hfl,hel,hal,hpl⟩

private structure EThreeSeventhEmissions
    (L N M : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  g_reverse : SevenColumn.carry (G 7) (DecimalDigits.carry G (L-8))=0
  f_reverse : SevenColumn.carry (F 7) (DecimalDigits.carry F (L-8))=1
  ih : H 7=SevenColumn.lowDigit (I 7) 1+
    SevenColumn.lowDigit (I 7) (DecimalDigits.carry I (L-8))
  hg : G 7=SevenColumn.lowDigit (H 7) 1+
    SevenColumn.lowDigit (H 7) (DecimalDigits.carry H (L-8))
  gf : F 7=SevenColumn.lowDigit (G 7) 0+
    SevenColumn.lowDigit (G 7) (DecimalDigits.carry G (L-8))
  fe : E 7=SevenColumn.lowDigit (F 7) 1+
    SevenColumn.lowDigit (F 7) (DecimalDigits.carry F (L-8))
  ea : A 7=SevenColumn.lowDigit (E 7) 0+
    SevenColumn.lowDigit 3 (SevenColumn.carry (E 7) (DecimalDigits.carry E (L-8)))
  ap : P 7=SevenColumn.lowDigit (A 7) 1+
    SevenColumn.lowDigit 10 (SevenColumn.carry (A 7) (DecimalDigits.carry A (N-8)))
  pc : C 7=SevenColumn.lowDigit (P 7) 0+
    SevenColumn.lowDigit 7 (SevenColumn.carry (P 7) (DecimalDigits.carry P (M-8)))

private theorem e_three_seventh_emissions
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (he3 : E 6=3) : EThreeSeventhEmissions L N M I H G F E A P C := by
  have h := hs.previous.previous.1
  have sf := hs.previous.sixth
  have f6 := e_three_sixth_fields L N M V v I H G F E A P C hs he3
  obtain ⟨hL7,hN7,hM7,hV7⟩ :=
    seventh_indices L N M V h.width h.width_EA h.width_AP h.width_PC
  have hGr := (eThreeFolded% reverse_frame) G L 7 h.admissible_G hL7
  have hFr := (eThreeFolded% reverse_frame) F L 7 h.admissible_F hL7
  have hEr := (eThreeFolded% reverse_frame) E L 7 h.admissible_E hL7
  have hAr := (eThreeFolded% reverse_frame) A N 7 h.admissible_A hN7
  have hPr := (eThreeFolded% reverse_frame) P M 7 h.admissible_P hM7
  simp only [Nat.reduceAdd] at hGr hFr hEr hAr hPr
  rw [f6.g_reverse] at hGr
  rw [f6.f_reverse] at hFr
  have hIH := (eThreeFolded% nongrowing_emission) I L 7 h.admissible_I hL7 h.mode_I
  have hHG := (eThreeFolded% nongrowing_emission) H L 7 h.admissible_H hL7 h.mode_H
  have hGF := (eThreeFolded% nongrowing_emission) G L 7 h.admissible_G hL7 h.mode_G
  have hFE := (eThreeFolded% nongrowing_emission) F L 7 h.admissible_F hL7 h.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [h.map_IH 7 hL7,sf.i_lower_seven] at hIH
  rw [h.map_HG 7 hL7,sf.h_lower_seven] at hHG
  rw [h.map_GF 7 hL7,sf.g_lower_seven] at hGF
  rw [h.map_FE 7 hL7,f6.f_lower] at hFE
  have hEA := (eThreeFolded% growing_emission) E L 7 h.admissible_E hL7 (by decide) h.mode_E
  have hAP := (eThreeFolded% growing_emission) A N 7 h.admissible_A hN7 (by decide) h.mode_A
  have hPC := (eThreeFolded% growing_emission) P M 7 h.admissible_P hM7 (by decide) h.mode_P
  simp only [Nat.reduceSub] at hEA hAP hPC
  rw [h.map_EA 7 hN7,f6.e_lower,he3,←hEr] at hEA
  rw [h.map_AP 7 hM7,f6.a_lower,f6.a_six,←hAr] at hAP
  rw [h.map_PC 7 hV7,f6.p_lower,f6.p_six,←hPr] at hPC
  exact ⟨hGr,hFr,hIH,hHG,hGF,hFE,hEA,hAP,hPC⟩

theorem fifteen_e_three_selected_reverse_terminal
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (he3 : E 6=3)
    (hselected : (I 7=10 ∧ DecimalDigits.carry I (L-8)=0) ∨
      (I 7=11 ∧ DecimalDigits.carry I (L-8)=1)) :
    C 6=9 ∧ (C 7=10 ∨ C 7=11) := by
  have h := hs.previous.previous.1
  have f6 := e_three_sixth_fields L N M V v I H G F E A P C hs he3
  have em := e_three_seventh_emissions L N M V v I H G F E A P C hs he3
  have hc := fifteen_e_three_reverse_terminal_fields
    (I 7) (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7)
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
    (DecimalDigits.carry P (M-8))
    ((eThreeFolded% port_bit) H L 8 h.admissible_H)
    ((eThreeFolded% port_bit) G L 8 h.admissible_G)
    ((eThreeFolded% port_bit) F L 8 h.admissible_F)
    ((eThreeFolded% port_bit) E L 8 h.admissible_E)
    ((eThreeFolded% port_bit) A N 8 h.admissible_A)
    ((eThreeFolded% port_bit) P M 8 h.admissible_P)
    hselected em.g_reverse em.f_reverse em.ih em.hg em.gf em.fe em.ea em.ap em.pc
  exact ⟨f6.c_six,hc⟩

private theorem incoming_seventh_fields
    (K S L : Nat) (q j I : Nat → Nat) (a b c d e f g h : Nat)
    (hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (he : e=0) (hq : q 7≤15) (hcases : I 7=10 ∨ I 7=11) :
    f=0 ∧ g=1 ∧ q 7=I 7-3 ∧ j 7=I 7+2 ∧
      DecimalDigits.carry q 8=0 ∧ DecimalDigits.carry j 8=1 := by
  obtain ⟨hk7,_hs8,_hl8⟩ :=
    selected_incoming_indices K S L hi.source_width hi.width_qj hi.width_ji
  have hr := (eThreeFolded% reverse_frame) q K 7 hi.q_admissible hk7
  simp only [Nat.reduceAdd] at hr
  rw [hi.source_reverse_seven] at hr
  have hem := hi.source_eighth_emission
  rw [he] at hem
  simp only [Nat.mul_zero,Nat.add_zero] at hem
  obtain ⟨hf,hg,hq7,hj7,hq8,hj8⟩ := fifteen_e_three_two_growing_ports
    (I 7) (j 7) (q 7) f g (DecimalDigits.carry q (K-8))
    hcases hi.f_bit ((eThreeFolded% port_bit) q K 8 hi.q_admissible)
    hq hem hr hi.middle_eighth_cases
  have hlq : DecimalDigits.carry q 8=0 := by
    change SevenColumn.carry (q 7) (DecimalDigits.carry q 7)=0
    rw [hi.source_lower_seven,he]
    exact hq8
  have hlj : DecimalDigits.carry j 8=1 := by
    change SevenColumn.carry (j 7) (DecimalDigits.carry j 7)=1
    rw [hi.middle_lower_seven]
    exact hj8
  exact ⟨hf,hg,hq7,hj7,hlq,hlj⟩

private theorem ten_following_fields
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (hi10 : I 7=10) (hir8 : DecimalDigits.carry I (L-8)=1)
    (hj7 : j 7=12) (hjl8 : DecimalDigits.carry j 8=1) :
    I 8≤12 ∧ H 8≤6 ∧ DecimalDigits.carry H (L-8)=0 := by
  have base := hs.previous.previous.1
  obtain ⟨_hk7,hs8,hl8⟩ :=
    selected_incoming_indices K S L hi.source_width hi.width_qj hi.width_ji
  have hil8 : DecimalDigits.carry I 8=1 := by
    change (I 7+DecimalDigits.carry I 7)/10=1
    rw [hi10,hs.previous.sixth.i_lower_seven]
  have hJI := (eThreeFolded% growing_emission) j S 8 hi.j_admissible hs8 (by decide) hi.grow_j
  change nextColumns j S 8=SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (S-8)) at hJI
  rw [hi.map_ji 8 hl8,hj7,hjl8] at hJI
  have hIr := (eThreeFolded% reverse_frame) I L 8 base.admissible_I hl8
  have hHr := (eThreeFolded% reverse_frame) H L 8 base.admissible_H hl8
  simp only [Nat.reduceAdd] at hIr hHr
  rw [hir8] at hIr
  have hIH := (eThreeFolded% nongrowing_emission) I L 8 base.admissible_I hl8 base.mode_I
  simp only [Nat.reduceAdd] at hIH
  rw [base.map_IH 8 hl8,hil8] at hIH
  exact fifteen_e_three_ten_following_fields
    (j 8) (I 8) (H 8) (DecimalDigits.carry j (S-8))
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry H (L-8))
    ((eThreeFolded% port_bit) j S 8 hi.j_admissible)
    ((eThreeFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeFolded% port_bit) H L 9 base.admissible_H)
    hJI hIr hIH hHr

private theorem ten_tail_fields
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (he3 : E 6=3) (hi10 : I 7=10)
    (hir8 : DecimalDigits.carry I (L-8)=1)
    (hhr8 : DecimalDigits.carry H (L-8)=0) :
    H 7=2 ∧ G 7=5 ∧ F 7=10+DecimalDigits.carry G (L-8) ∧
    E 7=1+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    A 7=4+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    P 7=5+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    C 7=12+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) := by
  have base := hs.previous.previous.1
  have em := e_three_seventh_emissions L N M V v I H G F E A P C hs he3
  have hIH := em.ih
  have hHG := em.hg
  rw [hi10,hir8] at hIH
  rw [hhr8] at hHG
  exact fifteen_e_three_ten_tail_fields
    (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7)
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
    (DecimalDigits.carry P (M-8))
    ((eThreeFolded% port_bit) G L 8 base.admissible_G)
    ((eThreeFolded% port_bit) F L 8 base.admissible_F)
    ((eThreeFolded% port_bit) E L 8 base.admissible_E)
    ((eThreeFolded% port_bit) A N 8 base.admissible_A)
    ((eThreeFolded% port_bit) P M 8 base.admissible_P)
    hIH hHG em.gf em.fe em.ea em.ap em.pc

structure FifteenEThreePortsFrame
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat) : Prop where
  previous_remaining : FifteenRemainingTerminalFrame L N M V v I H G F E A P C
  previous_incoming : FifteenTwoGrowingFrame K S L q j I a b c d e f g h
  original_three : E 6=3
  original_e_zero : e=0
  source_seven_upper : q 7≤15
  target_reverse_cases :
    (I 7=10 ∧ DecimalDigits.carry I (L-8)=1) ∨
    (I 7=11 ∧ DecimalDigits.carry I (L-8)=0)
  original_f_zero : f=0
  original_g_one : g=1
  source_seven : q 7=I 7-3
  middle_seven : j 7=I 7+2
  source_lower_eight : DecimalDigits.carry q 8=0
  middle_lower_eight : DecimalDigits.carry j 8=1
  ten_following : I 7=10 →
    I 8≤12 ∧ H 8≤6 ∧ DecimalDigits.carry H (L-8)=0
  ten_tail : I 7=10 →
    H 7=2 ∧ G 7=5 ∧ F 7=10+DecimalDigits.carry G (L-8) ∧
    E 7=1+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    A 7=4+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    P 7=5+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
    C 7=12+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8)
  eleven_next_upper : I 7=11 → I 8≤9

theorem refine_fifteen_e_three_ports
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (he3 : E 6=3) (he : e=0) (hq : q 7≤15)
    (hcases : (I 7=10 ∧ DecimalDigits.carry I (L-8)=1) ∨
      (I 7=11 ∧ DecimalDigits.carry I (L-8)=0)) :
    FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h := by
  have hivalues : I 7=10 ∨ I 7=11 := by
    rcases hcases with hc | hc
    · exact Or.inl hc.1
    · exact Or.inr hc.1
  obtain ⟨hf,hg,hq7,hj7,hql8,hjl8⟩ :=
    incoming_seventh_fields K S L q j I a b c d e f g h hi he hq hivalues
  have hten : I 7=10 → I 8≤12 ∧ H 8≤6 ∧ DecimalDigits.carry H (L-8)=0 := by
    intro hi10
    have hir8 : DecimalDigits.carry I (L-8)=1 := by
      rcases hcases with hc | hc
      · exact hc.2
      · have hbad : 10=11 := hi10.symm.trans hc.1
        cases hbad
    have hj12 : j 7=12 := by
      simpa only [hi10,Nat.reduceAdd] using hj7
    exact ten_following_fields K S L N M V v q j I H G F E A P C
      a b c d e f g h hi hs hi10 hir8 hj12 hjl8
  have htail : I 7=10 →
      H 7=2 ∧ G 7=5 ∧ F 7=10+DecimalDigits.carry G (L-8) ∧
      E 7=1+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
      A 7=4+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
      P 7=5+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) ∧
      C 7=12+2*DecimalDigits.carry G (L-8)+DecimalDigits.carry F (L-8) := by
    intro hi10
    have hir8 : DecimalDigits.carry I (L-8)=1 := by
      rcases hcases with hc | hc
      · exact hc.2
      · have hbad : 10=11 := hi10.symm.trans hc.1
        cases hbad
    exact ten_tail_fields L N M V v I H G F E A P C hs he3 hi10 hir8 (hten hi10).2.2
  have heleven : I 7=11 → I 8≤9 := by
    intro hi11
    have hir8 : DecimalDigits.carry I (L-8)=0 := by
      rcases hcases with hc | hc
      · have hbad : 11=10 := hi11.symm.trans hc.1
        cases hbad
      · exact hc.2
    obtain ⟨_hk7,_hs8,hl8⟩ :=
      selected_incoming_indices K S L hi.source_width hi.width_qj hi.width_ji
    have hir := (eThreeFolded% reverse_frame) I L 8 hs.previous.previous.1.admissible_I hl8
    simp only [Nat.reduceAdd] at hir
    rw [hir8] at hir
    exact (eThreeAccepted% reverse_zero_upper) (I 8) (DecimalDigits.carry I (L-9)) hir
  exact {
    previous_remaining := hs
    previous_incoming := hi
    original_three := he3
    original_e_zero := he
    source_seven_upper := hq
    target_reverse_cases := hcases
    original_f_zero := hf
    original_g_one := hg
    source_seven := hq7
    middle_seven := hj7
    source_lower_eight := hql8
    middle_lower_eight := hjl8
    ten_following := hten
    ten_tail := htail
    eleven_next_upper := heleven }

theorem fifteen_e_three_ports_preserves
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (history : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h) :
    FifteenRemainingTerminalFrame L N M V v I H G F E A P C ∧
      FifteenTwoGrowingFrame K S L q j I a b c d e f g h :=
  ⟨history.previous_remaining,history.previous_incoming⟩

#print axioms fifteen_e_three_selected_reverse_terminal
#print axioms refine_fifteen_e_three_ports
#print axioms fifteen_e_three_ports_preserves

end Actual196FirstGrowingFifteenEThreePortsCoupling
