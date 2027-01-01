import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSixExclusion

/-!
Exclude the SAME I17=9,I18=6 continuation of the selected k16/contact13
history. The actual incoming J map gives I19<=12; the same outgoing
I/H/G maps require I19>12. All original histories and maps are retained.

The accepted contact13 theorem, width reflection, growing balances,
six-value ports and <=11 obstruction are reused exactly.
No general k16 or actual196 resolution is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion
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

macro "thirteenNineSixPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSixExclusion
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSixExclusion ++ n.getId)))

private theorem nine_ports
    (h g bi bh bg : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry 9 bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (ih : h=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh) :
    h=9 ∧ g=9 ∧ bi=0 ∧ bh=1 ∧ bg=1 := by
  have hbi0 : bi=0 := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : h=9 := by
    rw [hbi0] at ih
    exact ih
  have hbh1 : bh=1 := by
    rw [hh9] at rh
    unfold SevenColumn.carry at rh
    omega
  have hg9 : g=9 := by
    rw [hh9,hbh1] at hg
    exact hg
  have hbg1 : bg=1 := by
    rw [hg9] at rg
    unfold SevenColumn.carry at rg
    omega
  exact ⟨hh9,hg9,hbi0,hbh1,hbg1⟩

private theorem reverse_one_twelve_impossible
    (i h g bi bh bg : Nat)
    (hi : i≤12) (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh) : False := by
  by_cases hi11 : i≤11
  · exact (thirteenNineSixPrior% reverse_one_small_next_impossible)
      i h g bi bh bg hi11 hbi hbh hbg ri rh rg ih hg
  have hi12 : i=12 := by omega
  have hh : h=4+bi := by
    rw [hi12] at ih
    unfold SevenColumn.lowDigit at ih
    omega
  unfold SevenColumn.carry at rh
  omega

theorem sixteen_thirteen_nine_six_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10)
    (hi16 : I 16=13) (hi17 : I 17=9) (hi18 : I 18=6) : False := by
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
    hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_hcases,k,hk16,hkL,_hkcases,hilk,hhlk,_hglk,_hflk,
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,contact13,_contact14,_contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  obtain ⟨hh16,_hg16,_hf16,_he16,hiR17,hhR17,hgR17,_hfR17,_heR17⟩ :=
    contact13 hi16
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h17S : 17<S := by omega
  have h17L : 17<L := hkL
  have h16S : 16<S := by omega
  have h15S : 15<S := by omega
  have h15L : 15<L := by omega
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    unfold SevenColumn.carry
    omega
  have hJI15 := (eThreeSevenFolded% growing_emission) j S 15
    incoming.j_admissible h15S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI15
  rw [incoming.map_ji 15 h15L,hjl15,hj14,hi15] at hJI15
  have hJr15 := (eThreeSevenFolded% reverse_frame) j S 15
    incoming.j_admissible h15S
  simp only [Nat.reduceAdd] at hJr15
  have hbJ15 := (eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible
  have hbJ16 := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
  have hbJ17 := (eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible
  have hbJ18 := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
  have hj15bound : j 15<19 := by
    have hb := incoming.j_admissible.2.2.1 15 h15S
    omega
  have hten : SevenColumn.carry (1+9*1) (DecimalDigits.carry j (S-15))=1 := by
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hj15carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 8 1 (j 15) (DecimalDigits.carry j (S-15)) (DecimalDigits.carry j (S-16))
      (by decide) (by decide) (by decide) hj15bound hbJ15 hbJ16
      hten hJI15 hJr15
  have hjl16 : DecimalDigits.carry j 16=DecimalDigits.carry j (S-15) := by
    change SevenColumn.carry (j 15) (DecimalDigits.carry j 15)=_
    rw [hjl15]
    exact hj15carry
  have hJI16 := (eThreeSevenFolded% growing_emission) j S 16
    incoming.j_admissible h16S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI16
  rw [incoming.map_ji 16 h16L,hjl16,hj15,hi16] at hJI16
  have hJr16 := (eThreeSevenFolded% reverse_frame) j S 16
    incoming.j_admissible h16S
  simp only [Nat.reduceAdd] at hJr16
  have hj16bound : j 16<19 := by
    have hb := incoming.j_admissible.2.2.1 16 h16S
    omega
  have hprevreverse : SevenColumn.carry (8+9*DecimalDigits.carry j (S-15))
      (DecimalDigits.carry j (S-16))=DecimalDigits.carry j (S-15) := by
    simpa only [hj15] using hJr15
  obtain ⟨hj16,hj16carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 5 (DecimalDigits.carry j (S-15)) (j 16)
      (DecimalDigits.carry j (S-16)) (DecimalDigits.carry j (S-17))
      (by decide) (by decide) hbJ15 hj16bound hbJ16 hbJ17
      hprevreverse hJI16 hJr16
  have hjl17 : DecimalDigits.carry j 17=DecimalDigits.carry j (S-16) := by
    change SevenColumn.carry (j 16) (DecimalDigits.carry j 16)=_
    rw [hjl16]
    exact hj16carry
  have hJI17 := (eThreeSevenFolded% growing_emission) j S 17
    incoming.j_admissible h17S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI17
  rw [incoming.map_ji 17 h17L,hjl17,hj16,hi17] at hJI17
  have hJr17 := (eThreeSevenFolded% reverse_frame) j S 17
    incoming.j_admissible h17S
  simp only [Nat.reduceAdd] at hJr17
  have hj17bound : j 17<19 := by
    have hb := incoming.j_admissible.2.2.1 17 h17S
    omega
  have hprevreverse17 :
      SevenColumn.carry (5+9*DecimalDigits.carry j (S-16))
        (DecimalDigits.carry j (S-17))=DecimalDigits.carry j (S-16) := by
    simpa only [hj16] using hJr16
  obtain ⟨hj17,hj17carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 4 (DecimalDigits.carry j (S-16)) (j 17)
      (DecimalDigits.carry j (S-17)) (DecimalDigits.carry j (S-18))
      (by decide) (by decide) hbJ16 hj17bound hbJ17 hbJ18
      hprevreverse17 hJI17 hJr17
  have hjl18 : DecimalDigits.carry j 18=DecimalDigits.carry j (S-17) := by
    change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=_
    rw [hjl17]
    exact hj17carry
  have h18L : 18<L := by omega
  have hJI18 := (eThreeSevenFolded% growing_emission) j S 18
    incoming.j_admissible h18S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI18
  rw [incoming.map_ji 18 h18L,hjl18,hj17,hi18] at hJI18
  have hJr18 := (eThreeSevenFolded% reverse_frame) j S 18
    incoming.j_admissible h18S
  simp only [Nat.reduceAdd] at hJr18
  have hbJ19 := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
  have hj18bound : j 18<19 := by
    have hb := incoming.j_admissible.2.2.1 18 h18S
    omega
  have hprevreverse18 :
      SevenColumn.carry (4+9*DecimalDigits.carry j (S-17))
        (DecimalDigits.carry j (S-18))=DecimalDigits.carry j (S-17) := by
    simpa only [hj17] using hJr17
  obtain ⟨hj18,hj18carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      4 2 (DecimalDigits.carry j (S-17)) (j 18)
      (DecimalDigits.carry j (S-18)) (DecimalDigits.carry j (S-19))
      (by decide) (by decide) hbJ17 hj18bound hbJ18 hbJ19
      hprevreverse18 hJI18 hJr18
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have h19S : 19<S := by
    have hne : S≠19 := by
      intro hs
      have hm := incoming.j_admissible.2.2.2.1 18 h18S
      simp only [hs,Nat.reduceSub] at hm
      omega
    omega
  have h19L : 19<L := by omega
  have hjl19 : DecimalDigits.carry j 19=DecimalDigits.carry j (S-18) := by
    change SevenColumn.carry (j 18) (DecimalDigits.carry j 18)=_
    rw [hjl18]
    exact hj18carry
  have hJI19 := (eThreeSevenFolded% growing_emission) j S 19
    incoming.j_admissible h19S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI19
  rw [incoming.map_ji 19 h19L,hjl19,hj18] at hJI19
  have hprevreverse19 :
      SevenColumn.carry (2+9*DecimalDigits.carry j (S-18))
        (DecimalDigits.carry j (S-19))=DecimalDigits.carry j (S-18) := by
    simpa only [hj18] using hJr18
  have hi19bound : I 19≤12 :=
    (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 (DecimalDigits.carry j (S-18)) (I 19) (j 19)
      (DecimalDigits.carry j (S-19)) hbJ18 hbJ19 hprevreverse19 hJI19).2
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hhl17 : DecimalDigits.carry H 17=0 := by
    change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
    rw [hh16,hhlk]
    all_goals decide +kernel
  have hIH17 := (eThreeSevenFolded% nongrowing_emission) I L 17
    base.admissible_I h17L base.mode_I
  simp only [Nat.reduceAdd] at hIH17
  rw [base.map_IH 17 h17L,hil17,hi17] at hIH17
  have hHG17 := (eThreeSevenFolded% nongrowing_emission) H L 17
    base.admissible_H h17L base.mode_H
  simp only [Nat.reduceAdd] at hHG17
  rw [base.map_HG 17 h17L,hhl17] at hHG17
  have hIr17 := (eThreeSevenFolded% reverse_frame) I L 17
    base.admissible_I h17L
  have hHr17 := (eThreeSevenFolded% reverse_frame) H L 17
    base.admissible_H h17L
  have hGr17 := (eThreeSevenFolded% reverse_frame) G L 17
    base.admissible_G h17L
  simp only [Nat.reduceAdd] at hIr17 hHr17 hGr17 hiR17 hhR17 hgR17
  rw [hiR17,hi17] at hIr17
  rw [hhR17] at hHr17
  rw [hgR17] at hGr17
  have hbI18 := (eThreeSevenFolded% port_bit) I L 18 base.admissible_I
  have hbH18 := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG18 := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  obtain ⟨hh17,_hg17,_hiR18,_hhR18,hgR18⟩ :=
    nine_ports (H 17) (G 17)
      (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
      (DecimalDigits.carry G (L-18)) hbI18 hbH18 hbG18
      hIr17 hHr17 hGr17 hIH17 hHG17
  have hil18 : DecimalDigits.carry I 18=1 := by
    change SevenColumn.carry (I 17) (DecimalDigits.carry I 17)=1
    rw [hi17,hil17]
    all_goals decide +kernel
  have hhl18 : DecimalDigits.carry H 18=0 := by
    change SevenColumn.carry (H 17) (DecimalDigits.carry H 17)=0
    rw [hh17,hhl17]
    all_goals decide +kernel
  have hIH18 := (eThreeSevenFolded% nongrowing_emission) I L 18
    base.admissible_I h18L base.mode_I
  simp only [Nat.reduceAdd] at hIH18
  rw [base.map_IH 18 h18L,hil18,hi18] at hIH18
  have hHG18 := (eThreeSevenFolded% nongrowing_emission) H L 18
    base.admissible_H h18L base.mode_H
  simp only [Nat.reduceAdd] at hHG18
  rw [base.map_HG 18 h18L,hhl18] at hHG18
  have hGr18 := (eThreeSevenFolded% reverse_frame) G L 18
    base.admissible_G h18L
  simp only [Nat.reduceAdd] at hGr18
  rw [hgR18] at hGr18
  have hbI19 := (eThreeSevenFolded% port_bit) I L 19 base.admissible_I
  have hbH19 := (eThreeSevenFolded% port_bit) H L 19 base.admissible_H
  have hbG19 := (eThreeSevenFolded% port_bit) G L 19 base.admissible_G
  obtain ⟨hh18,_hg18,hiR19,hhR19,hgR19⟩ :=
    (thirteenNineSixPrior% thirteen_six_next_ports) (H 18) (G 18)
      (DecimalDigits.carry I (L-19)) (DecimalDigits.carry H (L-19))
      (DecimalDigits.carry G (L-19)) hbI19 hbH19 hbG19 hIH18 hHG18 hGr18
  have hil19 : DecimalDigits.carry I 19=0 := by
    change SevenColumn.carry (I 18) (DecimalDigits.carry I 18)=0
    rw [hi18,hil18]
    all_goals decide +kernel
  have hhl19 : DecimalDigits.carry H 19=1 := by
    change SevenColumn.carry (H 18) (DecimalDigits.carry H 18)=1
    rw [hh18,hhl18]
    all_goals decide +kernel
  have hIH19 := (eThreeSevenFolded% nongrowing_emission) I L 19
    base.admissible_I h19L base.mode_I
  simp only [Nat.reduceAdd] at hIH19
  rw [base.map_IH 19 h19L,hil19] at hIH19
  have hHG19 := (eThreeSevenFolded% nongrowing_emission) H L 19
    base.admissible_H h19L base.mode_H
  simp only [Nat.reduceAdd] at hHG19
  rw [base.map_HG 19 h19L,hhl19] at hHG19
  have hIr19 := (eThreeSevenFolded% reverse_frame) I L 19
    base.admissible_I h19L
  have hHr19 := (eThreeSevenFolded% reverse_frame) H L 19
    base.admissible_H h19L
  have hGr19 := (eThreeSevenFolded% reverse_frame) G L 19
    base.admissible_G h19L
  simp only [Nat.reduceAdd] at hIr19 hHr19 hGr19
  rw [hiR19] at hIr19
  rw [hhR19] at hHr19
  rw [hgR19] at hGr19
  exact reverse_one_twelve_impossible (I 19) (H 19) (G 19)
    (DecimalDigits.carry I (L-20)) (DecimalDigits.carry H (L-20))
    (DecimalDigits.carry G (L-20)) hi19bound
    ((eThreeSevenFolded% port_bit) I L 20 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 20 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 20 base.admissible_G)
    hIr19 hHr19 hGr19 hIH19 hHG19

theorem actual_sixteen_thirteen_nine_six_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10)
    (hi16 : columnSum i L 16=13) (hi17 : columnSum i L 17=9) (hi18 : columnSum i L 18=6) : False := by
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
  exact sixteen_thirteen_nine_six_impossible R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 hi17 hi18


end Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.sixteen_thirteen_nine_six_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.actual_sixteen_thirteen_nine_six_impossible
