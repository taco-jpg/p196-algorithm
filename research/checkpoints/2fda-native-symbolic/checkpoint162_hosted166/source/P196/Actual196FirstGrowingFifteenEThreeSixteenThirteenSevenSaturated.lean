import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts

/-!
Connected refinement of the SAME I17=7 history. If both retained reverse
H/G ports at18 are one, the SAME next I cell is seven.
Every earlier field and every other case remains in the complete old result.
This draft has no native admission and claims no whole-branch closure.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated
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

private theorem saturated_successor_seven
    (i h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    i=7 := by
  have hi10 : i<10 := by unfold SevenColumn.carry at ri; omega
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hih : h=2*i+bi := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hi10,Nat.mod_eq_of_lt hib] at ih
    omega
  have hh18 : h≤18 := by omega
  have hhb : 10≤h+bh := by unfold SevenColumn.carry at rh; omega
  have hgg : 10≤g+bg := by unfold SevenColumn.carry at rg; omega
  by_cases hh9 : h=9
  · have hbh1 : bh=1 := by omega
    have hg0 : g=0 := by
      simpa only [hh9,hbh1,SevenColumn.lowDigit] using hg
    omega
  have hh10 : 10≤h := by omega
  have hgEq : g+19=2*h+bh := by
    unfold SevenColumn.lowDigit at hg
    omega
  have hg18 : g≤18 := by omega
  by_cases hg9 : g=9
  · omega
  have hg10 : 10≤g := by omega
  have hfEq : f+19=2*g+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hfb : f+bf<10 := by unfold SevenColumn.carry at rf; omega
  have hf10 : f<10 := by omega
  have heEq : e=2*f+bf := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hf10,Nat.mod_eq_of_lt hfb] at fe
    omega
  have he10 : e<10 := by unfold SevenColumn.carry at re; omega
  omega

theorem refine_sixteen_thirteen_seven_saturated
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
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
      DecimalDigits.carry G (L-18)=1 → I 18=7) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts.refine_sixteen_thirteen_seven_ports
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 hbH hbG
  obtain ⟨hh17,hg17,hf17,_he17,hiR18,_hi18,last⟩ := old.2 hi17
  obtain ⟨hfR18,heR18⟩ := last hbH hbG
  have hgEleven : G 17=11 := by rw [hbH] at hg17; omega
  have hfFour : F 17=4 := by rw [hbH,hbG] at hf17; omega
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
  have hIr18 := (eThreeSevenFolded% reverse_frame) I L 18 base.admissible_I h18L
  simp only [Nat.reduceAdd] at hIr18
  rw [hiR18] at hIr18
  have hHr18 := (eThreeSevenFolded% reverse_frame) H L 18 base.admissible_H h18L
  simp only [Nat.reduceAdd] at hHr18
  rw [hbH] at hHr18
  have hGr18 := (eThreeSevenFolded% reverse_frame) G L 18 base.admissible_G h18L
  simp only [Nat.reduceAdd] at hGr18
  rw [hbG] at hGr18
  have hFr18 := (eThreeSevenFolded% reverse_frame) F L 18 base.admissible_F h18L
  simp only [Nat.reduceAdd] at hFr18
  rw [hfR18] at hFr18
  have hEr18 := (eThreeSevenFolded% reverse_frame) E L 18 base.admissible_E h18L
  simp only [Nat.reduceAdd] at hEr18
  rw [heR18] at hEr18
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
  exact saturated_successor_seven (I 18) (H 18) (G 18) (F 18) (E 18)
    (DecimalDigits.carry I (L-19)) (DecimalDigits.carry H (L-19))
    (DecimalDigits.carry G (L-19)) (DecimalDigits.carry F (L-19))
    (DecimalDigits.carry E (L-19))
    ((eThreeSevenFolded% port_bit) I L 19 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 19 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 19 base.admissible_G)
    hIr18 hHr18 hGr18 hFr18 hEr18 hIH18 hHG18 hGF18 hFE18

theorem actual_sixteen_thirteen_seven_saturated
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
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
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts.actual_sixteen_thirteen_seven_ports
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 hbH hbG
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
  exact (refine_sixteen_thirteen_seven_saturated R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 hbH hbG

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated.refine_sixteen_thirteen_seven_saturated
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated.actual_sixteen_thirteen_seven_saturated
