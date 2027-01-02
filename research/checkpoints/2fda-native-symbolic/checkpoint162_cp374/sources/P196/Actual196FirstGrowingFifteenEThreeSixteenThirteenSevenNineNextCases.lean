import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry

/-!
Continuation of the SAME original seven/nine history after its all-nine entry.
Both complete prior results remain first conjuncts. No E21 condition is needed
for the four possible I21 values. With the SAME E21=9 guard, five complete row
and reverse-port alternatives remain, including every source-nine alias.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases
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

private theorem next_i_choices
    (i h g bi bh bg : Nat)
    (hbi : bi<2) (hbh : bh<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh) :
    i=4 ∨ i=5 ∨ i=6 ∨ i=9 := by
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hh9 : 9≤h := by unfold SevenColumn.carry at rh; omega
  by_cases hi9 : i=9
  · exact Or.inr (Or.inr (Or.inr hi9))
  have hi8 : i≤8 := by omega
  have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
  have hi4 : 4≤i := by omega
  have hi6 : i≤6 := by
    by_cases hgood : i≤6
    · exact hgood
    · have hh15 : 15≤h := by omega
      have hh18 : h≤18 := by omega
      have hgEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
      have hg10 : g<10 := by unfold SevenColumn.carry at rg; omega
      omega
  omega

private theorem next_nine_full_cases
    (i h g f bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry 9 be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 9=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=4 ∧ h=9 ∧ g=9 ∧ f=9 ∧ bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) ∨
    (i=5 ∧ h=12 ∧ g=4 ∧ f=9 ∧ bi=1 ∧ bh=0 ∧ bg=0 ∧ bf=1 ∧ be=0) ∨
    (i=6 ∧ h=13 ∧ g=6 ∧ f=14 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=1 ∧ be=0) ∨
    (i=6 ∧ h=14 ∧ g=9 ∧ f=9 ∧ bi=1 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) ∨
    (i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) := by
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hh9 : 9≤h := by unfold SevenColumn.carry at rh; omega
  have hhb : h+bh<20 := by unfold SevenColumn.carry at rh; omega
  have hgb : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have hf9 : 9≤f := by unfold SevenColumn.carry at rf; omega
  have hfb : f+bf<20 := by unfold SevenColumn.carry at rf; omega
  have hbe : be=0 := by unfold SevenColumn.carry at re; omega
  by_cases hfNine : f=9
  · have hbfOne : bf=1 := by unfold SevenColumn.carry at rf; omega
    by_cases hgNine : g=9
    · have hbgZero : bg=0 := by omega
      by_cases hhNine : h=9
      · have hbhOne : bh=1 := by unfold SevenColumn.carry at rh; omega
        by_cases hiNine : i=9
        · right; right; right; right
          refine ⟨hiNine,hhNine,hgNine,hfNine,?_,hbhOne,hbgZero,hbfOne,hbe⟩
          omega
        · have hi8 : i≤8 := by omega
          have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
          left
          refine ⟨?_,hhNine,hgNine,hfNine,?_,hbhOne,hbgZero,hbfOne,hbe⟩ <;> omega
      · have hh10 : 10≤h := by omega
        have hgEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
        have hh14 : h=14 := by omega
        have hbhOne : bh=1 := by omega
        have hiNe : i≠9 := by
          intro hiNine
          have hb0 : bi=0 := by omega
          have hbad : h=9 := by simpa only [hiNine,hb0,SevenColumn.lowDigit] using ih
          omega
        have hi8 : i≤8 := by omega
        have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
        right; right; right; left
        refine ⟨?_,hh14,hgNine,hfNine,?_,hbhOne,hbgZero,hbfOne,hbe⟩ <;> omega
    · have hg8 : g≤8 := by omega
      have hfEq : f=2*g+1+bg := by unfold SevenColumn.lowDigit at gf; omega
      have hg4 : g=4 := by omega
      have hbgZero : bg=0 := by omega
      have hhNe : h≠9 := by
        intro hhNine
        have hb1 : bh=1 := by unfold SevenColumn.carry at rh; omega
        have hbad : g=9 := by simpa only [hhNine,hb1,SevenColumn.lowDigit] using hg
        omega
      have hh10 : 10≤h := by omega
      have hgEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
      have hh12 : h=12 := by omega
      have hbhZero : bh=0 := by omega
      have hiNe : i≠9 := by
        intro hiNine
        have hb0 : bi=0 := by omega
        have hbad : h=9 := by simpa only [hiNine,hb0,SevenColumn.lowDigit] using ih
        omega
      have hi8 : i≤8 := by omega
      have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
      right; left
      refine ⟨?_,hh12,hg4,hfNine,?_,hbhZero,hbgZero,hbfOne,hbe⟩ <;> omega
  · have hf10 : 10≤f := by omega
    have heEq : 29=2*f+bf := by unfold SevenColumn.lowDigit at fe; omega
    have hf14 : f=14 := by omega
    have hbfOne : bf=1 := by omega
    have hgNe : g≠9 := by
      intro hgNine
      have hb0 : bg=0 := by omega
      have hbad : f=9 := by simpa only [hgNine,hb0,SevenColumn.lowDigit] using gf
      omega
    have hg8 : g≤8 := by omega
    have hfEq : f=2*g+1+bg := by unfold SevenColumn.lowDigit at gf; omega
    have hg6 : g=6 := by omega
    have hbgOne : bg=1 := by omega
    have hhNe : h≠9 := by
      intro hhNine
      have hb1 : bh=1 := by unfold SevenColumn.carry at rh; omega
      have hbad : g=9 := by simpa only [hhNine,hb1,SevenColumn.lowDigit] using hg
      omega
    have hh10 : 10≤h := by omega
    have hgEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
    have hh13 : h=13 := by omega
    have hbhZero : bh=0 := by omega
    have hiNe : i≠9 := by
      intro hiNine
      have hb0 : bi=0 := by omega
      have hbad : h=9 := by simpa only [hiNine,hb0,SevenColumn.lowDigit] using ih
      omega
    have hi8 : i≤8 := by omega
    have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
    right; right; left
    refine ⟨?_,hh13,hg6,hf14,?_,hbhZero,hbgOne,hbfOne,hbe⟩ <;> omega

theorem refine_sixteen_thirteen_seven_nine_next_cases
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    ((((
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
        DecimalDigits.carry E (L-19)=0 ∧ I 19=13))) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      21<L ∧ I 20=9 ∧ H 20=9 ∧ G 20=9 ∧ F 20=9 ∧
      DecimalDigits.carry I (L-21)=0 ∧ DecimalDigits.carry H (L-21)=1 ∧
      DecimalDigits.carry G (L-21)=0 ∧ DecimalDigits.carry F (L-21)=1 ∧
      DecimalDigits.carry E (L-21)=0)) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      (I 21=4 ∨ I 21=5 ∨ I 21=6 ∨ I 21=9) ∧
      (E 21=9 →
        (I 21=4 ∧ H 21=9 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=5 ∧ H 21=12 ∧ G 21=4 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=1 ∧ DecimalDigits.carry H (L-22)=0 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=6 ∧ H 21=13 ∧ G 21=6 ∧ F 21=14 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=0 ∧ DecimalDigits.carry G (L-22)=1 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=6 ∧ H 21=14 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=1 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=9 ∧ H 21=9 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨h21L,hi20,hh20,hg20,hf20,hIR21,hHR21,hGR21,hFR21,hER21⟩ :=
    old.2 hi17 he17 he18 he19 he20
  have h20L : 20<L := by omega
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
    base.admissible_I h20L base.mode_I
  simp only [Nat.reduceAdd] at hIH20
  rw [base.map_IH 20 h20L,hh20,hi20,hIR21] at hIH20
  have hIl20 : DecimalDigits.carry I 20=1 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hIH20
    omega
  have hIl21 : DecimalDigits.carry I 21=1 := by
    change SevenColumn.carry (I 20) (DecimalDigits.carry I 20)=1
    rw [hi20,hIl20]
    decide +kernel
  have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
    base.admissible_H h20L base.mode_H
  simp only [Nat.reduceAdd] at hHG20
  rw [base.map_HG 20 h20L,hg20,hh20,hHR21] at hHG20
  have hHl20 : DecimalDigits.carry H 20=0 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hHG20
    omega
  have hHl21 : DecimalDigits.carry H 21=0 := by
    change SevenColumn.carry (H 20) (DecimalDigits.carry H 20)=0
    rw [hh20,hHl20]
    decide +kernel
  have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
    base.admissible_G h20L base.mode_G
  simp only [Nat.reduceAdd] at hGF20
  rw [base.map_GF 20 h20L,hf20,hg20,hGR21] at hGF20
  have hGl20 : DecimalDigits.carry G 20=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hGF20
    omega
  have hGl21 : DecimalDigits.carry G 21=1 := by
    change SevenColumn.carry (G 20) (DecimalDigits.carry G 20)=1
    rw [hg20,hGl20]
    decide +kernel
  have hFE20 := (eThreeSevenFolded% nongrowing_emission) F L 20
    base.admissible_F h20L base.mode_F
  simp only [Nat.reduceAdd] at hFE20
  rw [base.map_FE 20 h20L,he20,hf20,hFR21] at hFE20
  have hFl20 : DecimalDigits.carry F 20=0 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hFE20
    omega
  have hFl21 : DecimalDigits.carry F 21=0 := by
    change SevenColumn.carry (F 20) (DecimalDigits.carry F 20)=0
    rw [hf20,hFl20]
    decide +kernel
  have hIr21 := (eThreeSevenFolded% reverse_frame) I L 21 base.admissible_I h21L
  simp only [Nat.reduceAdd] at hIr21
  rw [hIR21] at hIr21
  have hHr21 := (eThreeSevenFolded% reverse_frame) H L 21 base.admissible_H h21L
  simp only [Nat.reduceAdd] at hHr21
  rw [hHR21] at hHr21
  have hGr21 := (eThreeSevenFolded% reverse_frame) G L 21 base.admissible_G h21L
  simp only [Nat.reduceAdd] at hGr21
  rw [hGR21] at hGr21
  have hFr21 := (eThreeSevenFolded% reverse_frame) F L 21 base.admissible_F h21L
  simp only [Nat.reduceAdd] at hFr21
  rw [hFR21] at hFr21
  have hEr21 := (eThreeSevenFolded% reverse_frame) E L 21 base.admissible_E h21L
  simp only [Nat.reduceAdd] at hEr21
  rw [hER21] at hEr21
  have hIH21 := (eThreeSevenFolded% nongrowing_emission) I L 21
    base.admissible_I h21L base.mode_I
  simp only [Nat.reduceAdd] at hIH21
  rw [base.map_IH 21 h21L,hIl21] at hIH21
  have hHG21 := (eThreeSevenFolded% nongrowing_emission) H L 21
    base.admissible_H h21L base.mode_H
  simp only [Nat.reduceAdd] at hHG21
  rw [base.map_HG 21 h21L,hHl21] at hHG21
  have hGF21 := (eThreeSevenFolded% nongrowing_emission) G L 21
    base.admissible_G h21L base.mode_G
  simp only [Nat.reduceAdd] at hGF21
  rw [base.map_GF 21 h21L,hGl21] at hGF21
  have hFE21 := (eThreeSevenFolded% nongrowing_emission) F L 21
    base.admissible_F h21L base.mode_F
  simp only [Nat.reduceAdd] at hFE21
  rw [base.map_FE 21 h21L,hFl21] at hFE21
  have hiBit := (eThreeSevenFolded% port_bit) I L 22 base.admissible_I
  have hhBit := (eThreeSevenFolded% port_bit) H L 22 base.admissible_H
  have hgBit := (eThreeSevenFolded% port_bit) G L 22 base.admissible_G
  have hfBit := (eThreeSevenFolded% port_bit) F L 22 base.admissible_F
  have choices := next_i_choices (I 21) (H 21) (G 21)
    (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
    (DecimalDigits.carry G (L-22))
    hiBit hhBit hIr21 hHr21 hGr21 hIH21 hHG21
  refine ⟨choices,?_⟩
  intro he21
  rw [he21] at hEr21 hFE21
  exact next_nine_full_cases (I 21) (H 21) (G 21) (F 21)
    (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
    (DecimalDigits.carry G (L-22)) (DecimalDigits.carry F (L-22))
    (DecimalDigits.carry E (L-22))
    hiBit hhBit hgBit hfBit hIr21 hHr21 hGr21 hFr21 hEr21
    hIH21 hHG21 hGF21 hFE21

theorem actual_sixteen_thirteen_seven_nine_next_cases
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    ((((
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
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      (columnSum i L 21=4 ∨ columnSum i L 21=5 ∨ columnSum i L 21=6 ∨ columnSum i L 21=9) ∧
      (columnSum e L 21=9 →
        (columnSum i L 21=4 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=5 ∧ columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=1 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=9 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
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
  exact (refine_sixteen_thirteen_seven_nine_next_cases R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17 he18 he19 he20

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases.refine_sixteen_thirteen_seven_nine_next_cases
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases.actual_sixteen_thirteen_seven_nine_next_cases
