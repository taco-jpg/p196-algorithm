import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated

/-!
Connected refinement of the SAME I17=7 history.
The complete prior saturated folded and actual results remain first conjuncts.
The next I cell is at most seven, for every retained H/G reverse-port choice.
All other I17 branches, all actual witnesses and all original maps remain.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound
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

theorem refine_sixteen_thirteen_seven_upper_bound
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    (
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
    (I 17=7 → I 18≤7) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated.refine_sixteen_thirteen_seven_saturated
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17
  obtain ⟨hh17,_hg17,_hf17,_he17,hiR18,_hi18,_last⟩ := old.1.2 hi17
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
  have hIr18 := (eThreeSevenFolded% reverse_frame) I L 18 base.admissible_I h18L
  simp only [Nat.reduceAdd] at hIr18
  rw [hiR18] at hIr18
  have hHr18 := (eThreeSevenFolded% reverse_frame) H L 18 base.admissible_H h18L
  simp only [Nat.reduceAdd] at hHr18
  have hGr18 := (eThreeSevenFolded% reverse_frame) G L 18 base.admissible_G h18L
  simp only [Nat.reduceAdd] at hGr18
  have hIH18 := (eThreeSevenFolded% nongrowing_emission) I L 18
    base.admissible_I h18L base.mode_I
  simp only [Nat.reduceAdd] at hIH18
  rw [base.map_IH 18 h18L,hIl18] at hIH18
  have hHG18 := (eThreeSevenFolded% nongrowing_emission) H L 18
    base.admissible_H h18L base.mode_H
  simp only [Nat.reduceAdd] at hHG18
  rw [base.map_HG 18 h18L,hHl18] at hHG18
  have hbi := (eThreeSevenFolded% port_bit) I L 19 base.admissible_I
  have hbh := (eThreeSevenFolded% port_bit) H L 19 base.admissible_H
  have hbH := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  have hi10 : I 18<10 := by unfold SevenColumn.carry at hIr18; omega
  have hib : I 18+DecimalDigits.carry I (L-19)<10 := by
    unfold SevenColumn.carry at hIr18
    omega
  have hih : H 18=2*I 18+DecimalDigits.carry I (L-19) := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hi10,Nat.mod_eq_of_lt hib] at hIH18
    omega
  have hh18 : H 18≤18 := by omega
  by_cases hh0 : DecimalDigits.carry H (L-18)=0
  · rw [hh0] at hHr18
    have hh10 : H 18<10 := by unfold SevenColumn.carry at hHr18; omega
    omega
  have hh1 : DecimalDigits.carry H (L-18)=1 := by omega
  by_cases hg0 : DecimalDigits.carry G (L-18)=0
  · rw [hg0] at hGr18
    have hg10 : G 18<10 := by unfold SevenColumn.carry at hGr18; omega
    by_cases hi7 : I 18≤7
    · exact hi7
    have hh16 : 16≤H 18 := by omega
    have hgeq : G 18+19=2*H 18+DecimalDigits.carry H (L-19) := by
      unfold SevenColumn.lowDigit at hHG18
      omega
    omega
  have hg1 : DecimalDigits.carry G (L-18)=1 := by omega
  have heq := old.2 hi17 hh1 hg1
  omega

theorem actual_sixteen_thirteen_seven_upper_bound
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    (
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
    (columnSum i L 17=7 → columnSum i L 18≤7) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSaturated.actual_sixteen_thirteen_seven_saturated
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17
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
  exact (refine_sixteen_thirteen_seven_upper_bound R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound.refine_sixteen_thirteen_seven_upper_bound
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenUpperBound.actual_sixteen_thirteen_seven_upper_bound
