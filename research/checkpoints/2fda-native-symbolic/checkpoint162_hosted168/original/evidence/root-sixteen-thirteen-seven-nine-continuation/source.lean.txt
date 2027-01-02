import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound

/-!
Same-history continuation of the actual I17=7 branch. The complete prior upper-bound
result remains the first conjunct. E17=9 forces the retained saturated ports and
I18=7. Under the additional SAME E18=9 guard the entire next row and reverse ports
are fixed, and the next original I cell is thirteen. No occurrence, first-hit,
width, or alternate-witness hypothesis is added. All other branches remain.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_nine_successor_ports
    (h g f bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry 9 be=0)
    (ih : h=SevenColumn.lowDigit 7 0+SevenColumn.lowDigit 7 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 9=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    h=15 ∧ g=11 ∧ f=4 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1 ∧ be=0 := by
  have hh : h=14+bi := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hgEq : g+19=2*h+bh := by
    unfold SevenColumn.lowDigit at hg
    omega
  have hg9 : 9≤g := by omega
  have hgNe : g≠9 := by
    intro hgNine
    have hbgOne : bg=1 := by unfold SevenColumn.carry at rg; omega
    have hfZero : f=0 := by
      simpa only [hgNine,hbgOne,SevenColumn.lowDigit] using gf
    have hbf10 : bf<10 := by omega
    have hbad : 9=bf := by
      simpa only [hfZero,SevenColumn.lowDigit,Nat.zero_add,Nat.reduceAdd,
        Nat.reduceMod,Nat.mod_eq_of_lt hbf10] using fe
    omega
  have hg10 : 10≤g := by omega
  have hfEq : f+19=2*g+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hfb : f+bf<10 := by unfold SevenColumn.carry at rf; omega
  have hf10 : f<10 := by omega
  have heEq : 9=2*f+bf := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hf10,Nat.mod_eq_of_lt hfb] at fe
    omega
  have hbeZero : be=0 := by unfold SevenColumn.carry at re; omega
  omega

private theorem next_high_reverse_successor_thirteen
    (i h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    i=13 := by
  have hh10 : h<10 := by unfold SevenColumn.carry at rh; omega
  have hhNe : h≠9 := by
    intro hhNine
    have hbhZero : bh=0 := by unfold SevenColumn.carry at rh; omega
    have hgNine : g=9 := by
      simpa only [hhNine,hbhZero,SevenColumn.lowDigit] using hg
    have hbgOne : bg=1 := by unfold SevenColumn.carry at rg; omega
    have hfZero : f=0 := by
      simpa only [hgNine,hbgOne,SevenColumn.lowDigit] using gf
    unfold SevenColumn.carry at rf
    omega
  have hh8 : h≤8 := by omega
  have hi9 : 9≤i := by unfold SevenColumn.carry at ri; omega
  have hiNe : i≠9 := by
    intro hiNine
    have hbiOne : bi=1 := by unfold SevenColumn.carry at ri; omega
    have hhNine : h=9 := by
      simpa only [hiNine,hbiOne,SevenColumn.lowDigit] using ih
    omega
  have hi10 : 10≤i := by omega
  have hib : i+bi<20 := by unfold SevenColumn.carry at ri; omega
  have hiEq : h+20=2*i+bi := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hgEq : g=2*h+1+bh := by
    unfold SevenColumn.lowDigit at hg
    omega
  have hg9 : 9≤g := by unfold SevenColumn.carry at rg; omega
  have hgNe : g≠9 := by
    intro hgNine
    have hbgOne : bg=1 := by unfold SevenColumn.carry at rg; omega
    have hfZero : f=0 := by
      simpa only [hgNine,hbgOne,SevenColumn.lowDigit] using gf
    unfold SevenColumn.carry at rf
    omega
  have hg10 : 10≤g := by omega
  have hg18 : g≤18 := by omega
  have hfEq : f+19=2*g+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hf9 : 9≤f := by unfold SevenColumn.carry at rf; omega
  have he10 : e<10 := by unfold SevenColumn.carry at re; omega
  have hf14 : f≤14 := by
    by_cases hfNine : f=9
    · omega
    have hf10 : 10≤f := by omega
    have hfb : f+bf<20 := by unfold SevenColumn.carry at rf; omega
    have heEq : e+20=2*f+bf := by
      unfold SevenColumn.lowDigit at fe
      omega
    omega
  omega

theorem refine_sixteen_thirteen_seven_nine_continuation
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    ((
   (
(
FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    (I 17=7 ∨ I 17=8 ∨ I 17=9) ∧
    (I 17=8 →
      H 17=17 ∧ G 17=14 ∧ F 17=9 ∧ E 17=9 ∧
      DecimalDigits.carry I (L-18)=0 ∧ DecimalDigits.carry H (L-18)=0 ∧
      DecimalDigits.carry G (L-18)=0 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      I 18=4 ∧ H 18=9 ∧ G 18=9 ∧ F 18=9 ∧ E 18=9 ∧
      DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
      DecimalDigits.carry G (L-19)=0 ∧ DecimalDigits.carry F (L-19)=0 ∧
      DecimalDigits.carry E (L-19)=0)
    ) ∧
    (I 17=7 →
      H 17=15 ∧ G 17=10+DecimalDigits.carry H (L-18) ∧
      F 17=1+2*DecimalDigits.carry H (L-18)+DecimalDigits.carry G (L-18) ∧
      E 17=3+4*DecimalDigits.carry H (L-18)+2*DecimalDigits.carry G (L-18)+
        DecimalDigits.carry F (L-18) ∧
      DecimalDigits.carry I (L-18)=0 ∧ I 18≤9 ∧
      (DecimalDigits.carry H (L-18)=1 → DecimalDigits.carry G (L-18)=1 →
        DecimalDigits.carry F (L-18)=0 ∧ DecimalDigits.carry E (L-18)=0))
    ) ∧
    (I 17=7 → DecimalDigits.carry H (L-18)=1 →
      DecimalDigits.carry G (L-18)=1 → I 18=7)
    ) ∧
    (I 17=7 → I 18≤7)) ∧
    (I 17=7 → E 17=9 →
      I 18=7 ∧ DecimalDigits.carry H (L-18)=1 ∧
      DecimalDigits.carry G (L-18)=1 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      (E 18=9 →
        H 18=15 ∧ G 18=11 ∧ F 18=4 ∧
        DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
        DecimalDigits.carry G (L-19)=1 ∧ DecimalDigits.carry F (L-19)=1 ∧
        DecimalDigits.carry E (L-19)=0 ∧ I 19=13)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound.refine_sixteen_thirteen_seven_upper_bound
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17
  obtain ⟨hh17,hg17,hf17,heEq17,_hiR18,_hi18,last⟩ := old.1.1.2 hi17
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,
    _hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_tail⟩ := first
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h18L : 18<L := by omega
  have h19L : 19<L := by omega
  have hbH := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  have hbF := (eThreeSevenFolded% port_bit) F L 18 base.admissible_F
  have hHR18 : DecimalDigits.carry H (L-18)=1 := by omega
  have hGR18 : DecimalDigits.carry G (L-18)=1 := by omega
  obtain ⟨hFR18,hER18⟩ := last hHR18 hGR18
  have hi18 := old.1.2 hi17 hHR18 hGR18
  refine ⟨hi18,hHR18,hGR18,hFR18,hER18,?_⟩
  intro he18
  have hgEleven : G 17=11 := by omega
  have hfFour : F 17=4 := by omega
  have hIl18 : DecimalDigits.carry I 18=0 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 17 (by omega)
    change SevenColumn.carry (I 17) (DecimalDigits.carry I 17)=0
    rw [hi17]
    unfold SevenColumn.carry
    omega
  have hHl18 : DecimalDigits.carry H 18=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 17 (by omega)
    change SevenColumn.carry (H 17) (DecimalDigits.carry H 17)=1
    rw [hh17]
    unfold SevenColumn.carry
    omega
  have hGl18 : DecimalDigits.carry G 18=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 17 (by omega)
    change SevenColumn.carry (G 17) (DecimalDigits.carry G 17)=1
    rw [hgEleven]
    unfold SevenColumn.carry
    omega
  have hFl18 : DecimalDigits.carry F 18=0 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 17 (by omega)
    change SevenColumn.carry (F 17) (DecimalDigits.carry F 17)=0
    rw [hfFour]
    unfold SevenColumn.carry
    omega
  have hGr18 := (eThreeSevenFolded% reverse_frame) G L 18 base.admissible_G h18L
  simp only [Nat.reduceAdd] at hGr18
  rw [hGR18] at hGr18
  have hFr18 := (eThreeSevenFolded% reverse_frame) F L 18 base.admissible_F h18L
  simp only [Nat.reduceAdd] at hFr18
  rw [hFR18] at hFr18
  have hEr18 := (eThreeSevenFolded% reverse_frame) E L 18 base.admissible_E h18L
  simp only [Nat.reduceAdd] at hEr18
  rw [hER18] at hEr18
  have hIH18 := (eThreeSevenFolded% nongrowing_emission) I L 18
    base.admissible_I h18L base.mode_I
  simp only [Nat.reduceAdd] at hIH18
  rw [base.map_IH 18 h18L,hIl18] at hIH18
  have hHG18 := (eThreeSevenFolded% nongrowing_emission) H L 18
    base.admissible_H h18L base.mode_H
  simp only [Nat.reduceAdd] at hHG18
  rw [base.map_HG 18 h18L,hHl18] at hHG18
  have hGF18 := (eThreeSevenFolded% nongrowing_emission) G L 18
    base.admissible_G h18L base.mode_G
  simp only [Nat.reduceAdd] at hGF18
  rw [base.map_GF 18 h18L,hGl18] at hGF18
  have hFE18 := (eThreeSevenFolded% nongrowing_emission) F L 18
    base.admissible_F h18L base.mode_F
  simp only [Nat.reduceAdd] at hFE18
  rw [base.map_FE 18 h18L,hFl18] at hFE18
  rw [hi18] at hIH18
  rw [he18] at hFE18 hEr18
  obtain ⟨hh18,hg18,hf18,hIR19,hHR19,hGR19,hFR19,hER19⟩ :=
    seven_nine_successor_ports (H 18) (G 18) (F 18)
      (DecimalDigits.carry I (L-19)) (DecimalDigits.carry H (L-19))
      (DecimalDigits.carry G (L-19)) (DecimalDigits.carry F (L-19))
      (DecimalDigits.carry E (L-19))
      ((eThreeSevenFolded% port_bit) I L 19 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 19 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 19 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 19 base.admissible_F)
      hGr18 hFr18 hEr18 hIH18 hHG18 hGF18 hFE18
  refine ⟨hh18,hg18,hf18,hIR19,hHR19,hGR19,hFR19,hER19,?_⟩
  have hIl19 : DecimalDigits.carry I 19=0 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 18 (by omega)
    change SevenColumn.carry (I 18) (DecimalDigits.carry I 18)=0
    rw [hi18]
    unfold SevenColumn.carry
    omega
  have hHl19 : DecimalDigits.carry H 19=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 18 (by omega)
    change SevenColumn.carry (H 18) (DecimalDigits.carry H 18)=1
    rw [hh18]
    unfold SevenColumn.carry
    omega
  have hGl19 : DecimalDigits.carry G 19=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 18 (by omega)
    change SevenColumn.carry (G 18) (DecimalDigits.carry G 18)=1
    rw [hg18]
    unfold SevenColumn.carry
    omega
  have hFl19 : DecimalDigits.carry F 19=0 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 18 (by omega)
    change SevenColumn.carry (F 18) (DecimalDigits.carry F 18)=0
    rw [hf18]
    unfold SevenColumn.carry
    omega
  have hIr19 := (eThreeSevenFolded% reverse_frame) I L 19 base.admissible_I h19L
  simp only [Nat.reduceAdd] at hIr19
  rw [hIR19] at hIr19
  have hHr19 := (eThreeSevenFolded% reverse_frame) H L 19 base.admissible_H h19L
  simp only [Nat.reduceAdd] at hHr19
  rw [hHR19] at hHr19
  have hGr19 := (eThreeSevenFolded% reverse_frame) G L 19 base.admissible_G h19L
  simp only [Nat.reduceAdd] at hGr19
  rw [hGR19] at hGr19
  have hFr19 := (eThreeSevenFolded% reverse_frame) F L 19 base.admissible_F h19L
  simp only [Nat.reduceAdd] at hFr19
  rw [hFR19] at hFr19
  have hEr19 := (eThreeSevenFolded% reverse_frame) E L 19 base.admissible_E h19L
  simp only [Nat.reduceAdd] at hEr19
  rw [hER19] at hEr19
  have hIH19 := (eThreeSevenFolded% nongrowing_emission) I L 19
    base.admissible_I h19L base.mode_I
  simp only [Nat.reduceAdd] at hIH19
  rw [base.map_IH 19 h19L,hIl19] at hIH19
  have hHG19 := (eThreeSevenFolded% nongrowing_emission) H L 19
    base.admissible_H h19L base.mode_H
  simp only [Nat.reduceAdd] at hHG19
  rw [base.map_HG 19 h19L,hHl19] at hHG19
  have hGF19 := (eThreeSevenFolded% nongrowing_emission) G L 19
    base.admissible_G h19L base.mode_G
  simp only [Nat.reduceAdd] at hGF19
  rw [base.map_GF 19 h19L,hGl19] at hGF19
  have hFE19 := (eThreeSevenFolded% nongrowing_emission) F L 19
    base.admissible_F h19L base.mode_F
  simp only [Nat.reduceAdd] at hFE19
  rw [base.map_FE 19 h19L,hFl19] at hFE19
  exact next_high_reverse_successor_thirteen (I 19) (H 19) (G 19) (F 19) (E 19)
    (DecimalDigits.carry I (L-20)) (DecimalDigits.carry H (L-20))
    (DecimalDigits.carry G (L-20)) (DecimalDigits.carry F (L-20))
    (DecimalDigits.carry E (L-20))
    ((eThreeSevenFolded% port_bit) I L 20 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 20 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 20 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 20 base.admissible_F)
    hIr19 hHr19 hGr19 hFr19 hEr19 hIH19 hHG19 hGF19 hFE19

theorem actual_sixteen_thirteen_seven_nine_continuation
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    ((
   (
(
FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound.actual_sixteen_thirteen_seven_upper_bound
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  exact (refine_sixteen_thirteen_seven_nine_continuation R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.refine_sixteen_thirteen_seven_nine_continuation
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.actual_sixteen_thirteen_seven_nine_continuation
