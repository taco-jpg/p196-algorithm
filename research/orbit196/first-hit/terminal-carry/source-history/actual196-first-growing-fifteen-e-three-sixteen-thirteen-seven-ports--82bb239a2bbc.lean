import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction

/-!
Refine only the SAME I17=7 continuation. The exact downstream reverse-zero
ports remove its high reverse-I alternative and bound I18 by9. The complete
accepted next-restriction result, including I17=8 and9 alternatives, is retained.
This is an uncompiled connected refinement, not a whole-branch obstruction.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts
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

private theorem seven_ports
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 7 1+SevenColumn.lowDigit 7 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    bi=0 ∧ h=15 ∧ g=10+bh ∧ f=1+2*bh+bg ∧ e=3+4*bh+2*bg+bf ∧
      (bh=1 → bg=1 → bf=0 ∧ be=0) := by
  unfold SevenColumn.lowDigit at ih hg gf fe
  have hh : h=15+bi := by omega
  have hgg : g=10+2*bi+bh := by omega
  have hff : f=1+4*bi+2*bh+bg := by omega
  have hee : e=3+8*bi+4*bh+2*bg+bf := by omega
  unfold SevenColumn.carry at re
  have hbi0 : bi=0 := by omega
  refine ⟨hbi0,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro hbh1 hbg1
    constructor <;> omega

theorem refine_sixteen_thirteen_seven_ports
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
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
        DecimalDigits.carry F (L-18)=0 ∧ DecimalDigits.carry E (L-18)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction.refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have result := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,
    _hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_hcases,k,hk16,hkL,_hkcases,hilk,hhlk,hglk,hflk,
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,contact13,_contact14,_contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  obtain ⟨hh16,hg16,hf16,_he16,_hiR17,_hhR17,_hgR17,_hfR17,heR17⟩ :=
    contact13 hi16
  simp only [Nat.reduceAdd] at heR17
  have h17L : 17<L := hkL
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hhl17 : DecimalDigits.carry H 17=0 := by
    change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
    rw [hh16,hhlk]
    all_goals decide +kernel
  have hgl17 : DecimalDigits.carry G 17=1 := by
    change SevenColumn.carry (G 16) (DecimalDigits.carry G 16)=1
    rw [hg16,hglk]
    all_goals decide +kernel
  have hfl17 : DecimalDigits.carry F 17=1 := by
    change SevenColumn.carry (F 16) (DecimalDigits.carry F 16)=1
    rw [hf16,hflk]
    all_goals decide +kernel
  have hEr17 := (eThreeSevenFolded% reverse_frame) E L 17
    base.admissible_E h17L
  simp only [Nat.reduceAdd] at hEr17
  rw [heR17] at hEr17
  have hIH17 := (eThreeSevenFolded% nongrowing_emission) I L 17
    base.admissible_I h17L base.mode_I
  simp only [Nat.reduceAdd] at hIH17
  rw [base.map_IH 17 h17L,hil17] at hIH17
  have hHG17 := (eThreeSevenFolded% nongrowing_emission) H L 17
    base.admissible_H h17L base.mode_H
  simp only [Nat.reduceAdd] at hHG17
  rw [base.map_HG 17 h17L,hhl17] at hHG17
  have hGF17 := (eThreeSevenFolded% nongrowing_emission) G L 17
    base.admissible_G h17L base.mode_G
  simp only [Nat.reduceAdd] at hGF17
  rw [base.map_GF 17 h17L,hgl17] at hGF17
  have hFE17 := (eThreeSevenFolded% nongrowing_emission) F L 17
    base.admissible_F h17L base.mode_F
  simp only [Nat.reduceAdd] at hFE17
  rw [base.map_FE 17 h17L,hfl17] at hFE17
  have hbI18 := (eThreeSevenFolded% port_bit) I L 18 base.admissible_I
  have hbH18 := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG18 := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  have hbF18 := (eThreeSevenFolded% port_bit) F L 18 base.admissible_F
  rw [hi17] at hIH17
  obtain ⟨hiR18,hh17,hg17,hf17,he17,last⟩ :=
    seven_ports (H 17) (G 17) (F 17) (E 17)
      (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
      (DecimalDigits.carry G (L-18)) (DecimalDigits.carry F (L-18))
      (DecimalDigits.carry E (L-18)) hbI18 hbH18 hbG18 hbF18
      hEr17 hIH17 hHG17 hGF17 hFE17
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h18L : 18<L := by omega
  have hIr18 := (eThreeSevenFolded% reverse_frame) I L 18
    base.admissible_I h18L
  simp only [Nat.reduceAdd] at hIr18
  rw [hiR18] at hIr18
  have hi18 : I 18≤9 := by
    unfold SevenColumn.carry at hIr18
    omega
  exact ⟨hh17,hg17,hf17,he17,hiR18,hi18,last⟩

theorem actual_sixteen_thirteen_seven_ports
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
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
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction.actual_sixteen_thirteen_next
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
  exact (refine_sixteen_thirteen_seven_ports R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts.refine_sixteen_thirteen_seven_ports
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenPorts.actual_sixteen_thirteen_seven_ports
