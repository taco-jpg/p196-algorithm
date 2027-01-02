import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenLow

/-!
Retain the complete original SAME I20=14/I21=11 history and selected exit.
At E22=7, its four outgoing maps force I23=14 and reverse I24=1.
On the SAME growing J to I map, the retained tracking gives J22=4+9p.
The already supplied source-nine scalar identifies J23=9, its forward
carry at24=0 and its reverse carry at24=1. The accepted finite neutral-nine
tail theorem gives reverse I24=0. Hence E22=7 is excluded and E22<=6.
The I21=9 arm and all remaining E22 values are retained.

Prior tracking, actual-frame setup, source-nine scalar and finite-tail
proofs keep their original credit. No new inverse search or execution is
asserted. The original FirstHit segment, all maps and widths are unchanged.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenSevenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen

open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact

macro "elevenSevenIncoming%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine ++ n.getId)))

private theorem seven_contact_reverse_one
    (i h g f b c d a x y w : Nat)
    (hi : i≤14) (hc : c<2) (hd : d<2)
    (ha : a<2) (hx : x<2)
    (hsum : 7=3+4*b+2*c+d)
    (ri : SevenColumn.carry i a=1)
    (rh : SevenColumn.carry h x=b)
    (rg : SevenColumn.carry g y=c)
    (rf : SevenColumn.carry f w=d)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h x)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g y) :
    i=14 ∧ a=1 := by
  have hb1 : b=1 := by omega
  have hc0 : c=0 := by omega
  have hd0 : d=0 := by omega
  have hlarge : 10≤h+x := by
    rw [hb1] at rh
    unfold SevenColumn.carry at rh
    omega
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hne9 : i≠9 := by
    intro heq
    have ha1 : a=1 := by
      rw [heq] at ri
      unfold SevenColumn.carry at ri
      omega
    rw [heq,ha1] at ih
    have hh0 : h=0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
    omega
  have hi10 : 10≤i := by omega
  have il1 : SevenColumn.lowDigit i 1=i+1-10 := by
    unfold SevenColumn.lowDigit
    omega
  have ila : SevenColumn.lowDigit i a=i+a-10 := by
    unfold SevenColumn.lowDigit
    omega
  rw [il1,ila] at ih
  have hi14 : i=14 := by omega
  have hcandidates : a=0 ∨ a=1 := by omega
  rcases hcandidates with ha0 | ha1
  · have hh9 : h=9 := by omega
    have hx1 : x=1 := by omega
    have hg9 : g=9 := by
      rw [hh9,hx1] at hg
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
    have hy0 : y=0 := by
      rw [hg9,hc0] at rg
      unfold SevenColumn.carry at rg
      omega
    have hf18 : f=18 := by
      rw [hg9,hy0] at gf
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using gf
    rw [hf18,hd0] at rf
    unfold SevenColumn.carry at rf
    omega
  · exact ⟨hi14,ha1⟩

private theorem same_incoming_fourteen_reverse_zero
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 24<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi19 : I 19=9) (hi20 : I 20=14)
    (hi21 : I 21=11) (hi22 : I 22=9) (hi23 : I 23=14) :
    DecimalDigits.carry I (L-24)=0 := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have hSL := incoming.width_ji
  have h23S : 23<S := by omega
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_tail⟩ := first
  have next := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨_hh17,_hg17,_hf17,_he17,_hir18,_hhr18,_hgr18,_hfr18,_her18,
    hi18,_following⟩ := next.2.2 hi17
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := (postTenIncoming% tracked_growing_step) S L 15 1 8
    1 j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := (postTenIncoming% tracked_growing_step) S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := (postTenIncoming% tracked_growing_step) S L 17 5 3
    (DecimalDigits.carry j (S-16)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := (postTenIncoming% tracked_growing_step) S L 18 3 1
    (DecimalDigits.carry j (S-17)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  obtain ⟨hj19,hjl20⟩ := (postTenIncoming% tracked_growing_step) S L 19 1 8
    (DecimalDigits.carry j (S-18)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
    hj18 hjl19 hi19

  obtain ⟨hj20,hjl21⟩ := (postTenIncoming% tracked_growing_step) S L 20 8 6
    (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (postTenIncoming% tracked_growing_step) S L 21 6 5
    (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 hi21
  obtain ⟨hj22,hjl23⟩ := (postTenIncoming% tracked_growing_step) S L 22 5 4
    (DecimalDigits.carry j (S-21)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible)
    hj21 hjl22 hi22
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible h23S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 (by omega),hjl23,hj22,hi23] at hJI23
  have hJr23 := (eThreeSevenFolded% reverse_frame) j S 23
    incoming.j_admissible h23S
  simp only [Nat.reduceAdd] at hJr23
  have hp := (eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible
  have hz := (eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible
  have hr := (eThreeSevenFolded% port_bit) j S 24 incoming.j_admissible
  have hq23 : j 23<19 := by
    have bound := incoming.j_admissible.2.2.1 23 h23S
    omega
  have residue_shift (p z : Nat) (hp0 : p<2) (hz0 : z<2) :
      SevenColumn.lowDigit (5+9*p) z=
        SevenColumn.lowDigit (4+9*p) z+1 := by
    have hpbits : p=0 ∨ p=1 := by omega
    have hzbits : z=0 ∨ z=1 := by omega
    rcases hpbits with rfl | rfl <;>
      rcases hzbits with rfl | rfl <;> decide +kernel
  have h15 :
      15=SevenColumn.lowDigit (j 23) (DecimalDigits.carry j (S-22))+
        SevenColumn.lowDigit (5+9*DecimalDigits.carry j (S-22))
          (DecimalDigits.carry j (S-23)) := by
    rw [residue_shift (DecimalDigits.carry j (S-22))
      (DecimalDigits.carry j (S-23)) hp hz]
    omega
  obtain ⟨hj23,hp0,_hback23,hback24⟩ :=
    (elevenSevenIncoming% fifteen_after_five_source_nine)
      (DecimalDigits.carry j (S-22)) (j 23)
      (DecimalDigits.carry j (S-23)) (DecimalDigits.carry j (S-24))
      hp hq23 hz hr h15 hJr23
  have hlow24 : DecimalDigits.carry j 24=0 := by
    change SevenColumn.carry (j 23) (DecimalDigits.carry j 23)=0
    rw [hj23,hjl23,hp0]
    all_goals decide +kernel
  exact P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
    j I S L 23 incoming.j_admissible base.admissible_I hSL.symm h23S
    incoming.grow_j incoming.map_ji hj23 hlow24 hback24

private theorem post_eleven_seven_shape
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h23L : 23<L) (hi20 : I 20=14) (hi21 : I 21=11)
    (hil : DecimalDigits.carry I 20=0)
    (hhl : DecimalDigits.carry H 20=1)
    (hgl : DecimalDigits.carry G 20=1)
    (hfl : DecimalDigits.carry F 20=1)
    (hhr : DecimalDigits.carry H (L-20)=0)
    (hgr : DecimalDigits.carry G (L-20)=0)
    (hfr : DecimalDigits.carry F (L-20)=0)
    (her : DecimalDigits.carry E (L-20)=0)
    (hf22Upper : F 22≤4) (hi23Upper : I 23≤14) (he22Seven : E 22=7) :
    E 20=9 ∧ E 21=9 ∧ DecimalDigits.carry E (L-22)=0 ∧
      I 23=14 ∧ DecimalDigits.carry I (L-24)=1 := by
  have h20L : 20<L := by omega
  have h21L : 21<L := by omega
  have h22L : 22<L := by omega
  have hHr20 := (eThreeSevenFolded% reverse_frame) H L 20
    base.admissible_H h20L
  simp only [Nat.reduceAdd] at hHr20
  rw [hhr] at hHr20
  have hGr20 := (eThreeSevenFolded% reverse_frame) G L 20
    base.admissible_G h20L
  simp only [Nat.reduceAdd] at hGr20
  rw [hgr] at hGr20
  have hFr20 := (eThreeSevenFolded% reverse_frame) F L 20
    base.admissible_F h20L
  simp only [Nat.reduceAdd] at hFr20
  rw [hfr] at hFr20
  have hEr20 := (eThreeSevenFolded% reverse_frame) E L 20
    base.admissible_E h20L
  simp only [Nat.reduceAdd] at hEr20
  rw [her] at hEr20
  have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
    base.admissible_I h20L base.mode_I
  simp only [Nat.reduceAdd] at hIH20
  rw [base.map_IH 20 h20L,hil] at hIH20
  have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
    base.admissible_H h20L base.mode_H
  simp only [Nat.reduceAdd] at hHG20
  rw [base.map_HG 20 h20L,hhl] at hHG20
  have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
    base.admissible_G h20L base.mode_G
  simp only [Nat.reduceAdd] at hGF20
  rw [base.map_GF 20 h20L,hgl] at hGF20
  have hFE20 := (eThreeSevenFolded% nongrowing_emission) F L 20
    base.admissible_F h20L base.mode_F
  simp only [Nat.reduceAdd] at hFE20
  rw [base.map_FE 20 h20L,hfl] at hFE20
  rw [hi20] at hIH20
  obtain ⟨hh20,hg20,hf20,_hiBack21,hhBack21,hgBack21⟩ :=
    (postRunFourteen% post_fourteen_f_nine)
      (H 20) (G 20) (F 20)
      (DecimalDigits.carry I (L-21)) (DecimalDigits.carry H (L-21))
      (DecimalDigits.carry G (L-21))
      ((eThreeSevenFolded% port_bit) I L 21 base.admissible_I)
      hHr20 hGr20 hIH20 hHG20 hGF20
  have hfBack21 : DecimalDigits.carry F (L-21)=0 := by
    rw [hf20] at hFr20
    unfold SevenColumn.carry at hFr20
    omega
  have he20 : E 20=9 := by
    rw [hf20,hfBack21] at hFE20
    exact hFE20
  have heBack21 : DecimalDigits.carry E (L-21)=0 := by
    rw [he20] at hEr20
    unfold SevenColumn.carry at hEr20
    omega
  have hIlow21 : DecimalDigits.carry I 21=1 := by
    change SevenColumn.carry (I 20) (DecimalDigits.carry I 20)=1
    rw [hi20,hil]
    all_goals decide +kernel
  have hHlow21 : DecimalDigits.carry H 21=1 := by
    change SevenColumn.carry (H 20) (DecimalDigits.carry H 20)=1
    rw [hh20,hhl]
    all_goals decide +kernel
  have hGlow21 : DecimalDigits.carry G 21=1 := by
    change SevenColumn.carry (G 20) (DecimalDigits.carry G 20)=1
    rw [hg20,hgl]
    all_goals decide +kernel
  have hFlow21 : DecimalDigits.carry F 21=1 := by
    change SevenColumn.carry (F 20) (DecimalDigits.carry F 20)=1
    rw [hf20,hfl]
    all_goals decide +kernel
  have hHr21 := (eThreeSevenFolded% reverse_frame) H L 21
    base.admissible_H h21L
  simp only [Nat.reduceAdd] at hHr21
  rw [hhBack21] at hHr21
  have hGr21 := (eThreeSevenFolded% reverse_frame) G L 21
    base.admissible_G h21L
  simp only [Nat.reduceAdd] at hGr21
  rw [hgBack21] at hGr21
  have hFr21 := (eThreeSevenFolded% reverse_frame) F L 21
    base.admissible_F h21L
  simp only [Nat.reduceAdd] at hFr21
  rw [hfBack21] at hFr21
  have hEr21 := (eThreeSevenFolded% reverse_frame) E L 21
    base.admissible_E h21L
  simp only [Nat.reduceAdd] at hEr21
  rw [heBack21] at hEr21
  have hIH21 := (eThreeSevenFolded% nongrowing_emission) I L 21
    base.admissible_I h21L base.mode_I
  simp only [Nat.reduceAdd] at hIH21
  rw [base.map_IH 21 h21L,hIlow21] at hIH21
  have hHG21 := (eThreeSevenFolded% nongrowing_emission) H L 21
    base.admissible_H h21L base.mode_H
  simp only [Nat.reduceAdd] at hHG21
  rw [base.map_HG 21 h21L,hHlow21] at hHG21
  have hGF21 := (eThreeSevenFolded% nongrowing_emission) G L 21
    base.admissible_G h21L base.mode_G
  simp only [Nat.reduceAdd] at hGF21
  rw [base.map_GF 21 h21L,hGlow21] at hGF21
  have hFE21 := (eThreeSevenFolded% nongrowing_emission) F L 21
    base.admissible_F h21L base.mode_F
  simp only [Nat.reduceAdd] at hFE21
  rw [base.map_FE 21 h21L,hFlow21] at hFE21
  rw [hi21] at hIH21
  obtain ⟨hh21,hg21,hf21,he21,hiBack22,hhBack22,hgBack22,hfBack22,heBack22⟩ :=
    (elevenNinePrevious% eleven_one_zero_contact)
      (H 21) (G 21) (F 21) (E 21)
      (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
      (DecimalDigits.carry G (L-22)) (DecimalDigits.carry F (L-22))
      (DecimalDigits.carry E (L-22))
      ((eThreeSevenFolded% port_bit) I L 22 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 22 base.admissible_H)
      hHr21 hGr21 hFr21 hEr21 hIH21 hHG21 hGF21 hFE21
  have hIlow22 : DecimalDigits.carry I 22=1 := by
    change SevenColumn.carry (I 21) (DecimalDigits.carry I 21)=1
    rw [hi21,hIlow21]
    all_goals decide +kernel
  have hHlow22 : DecimalDigits.carry H 22=0 := by
    change SevenColumn.carry (H 21) (DecimalDigits.carry H 21)=0
    rw [hh21,hHlow21]
    all_goals decide +kernel
  have hGlow22 : DecimalDigits.carry G 22=1 := by
    change SevenColumn.carry (G 21) (DecimalDigits.carry G 21)=1
    rw [hg21,hGlow21]
    all_goals decide +kernel
  have hFlow22 : DecimalDigits.carry F 22=1 := by
    change SevenColumn.carry (F 21) (DecimalDigits.carry F 21)=1
    rw [hf21,hFlow21]
    all_goals decide +kernel
  have hIr22 := (eThreeSevenFolded% reverse_frame) I L 22
    base.admissible_I h22L
  simp only [Nat.reduceAdd] at hIr22
  rw [hiBack22] at hIr22
  have hHr22 := (eThreeSevenFolded% reverse_frame) H L 22
    base.admissible_H h22L
  simp only [Nat.reduceAdd] at hHr22
  rw [hhBack22] at hHr22
  have hGr22 := (eThreeSevenFolded% reverse_frame) G L 22
    base.admissible_G h22L
  simp only [Nat.reduceAdd] at hGr22
  rw [hgBack22] at hGr22
  have hFr22 := (eThreeSevenFolded% reverse_frame) F L 22
    base.admissible_F h22L
  simp only [Nat.reduceAdd] at hFr22
  rw [hfBack22] at hFr22
  have hEr22 := (eThreeSevenFolded% reverse_frame) E L 22
    base.admissible_E h22L
  simp only [Nat.reduceAdd] at hEr22
  rw [heBack22] at hEr22
  have hIH22 := (eThreeSevenFolded% nongrowing_emission) I L 22
    base.admissible_I h22L base.mode_I
  simp only [Nat.reduceAdd] at hIH22
  rw [base.map_IH 22 h22L,hIlow22] at hIH22
  have hHG22 := (eThreeSevenFolded% nongrowing_emission) H L 22
    base.admissible_H h22L base.mode_H
  simp only [Nat.reduceAdd] at hHG22
  rw [base.map_HG 22 h22L,hHlow22] at hHG22
  have hGF22 := (eThreeSevenFolded% nongrowing_emission) G L 22
    base.admissible_G h22L base.mode_G
  simp only [Nat.reduceAdd] at hGF22
  rw [base.map_GF 22 h22L,hGlow22] at hGF22
  have hFE22 := (eThreeSevenFolded% nongrowing_emission) F L 22
    base.admissible_F h22L base.mode_F
  simp only [Nat.reduceAdd] at hFE22
  rw [base.map_FE 22 h22L,hFlow22] at hFE22
  have hiBound : I 22<19 := by
    have bound := base.admissible_I.2.2.1 22 h22L
    omega
  have hiBit := (eThreeSevenFolded% port_bit) I L 23 base.admissible_I
  have hhBit := (eThreeSevenFolded% port_bit) H L 23 base.admissible_H
  have hgBit := (eThreeSevenFolded% port_bit) G L 23 base.admissible_G
  have split := (elevenNinePrevious% after_eleven_nine_or_contact)
    (I 22) (H 22) (G 22) (F 22) (E 22)
    (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
    (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
    (DecimalDigits.carry E (L-23))
    hiBound hiBit hhBit hgBit hIr22 hHr22 hGr22 hFr22 hEr22
    hIH22 hHG22 hGF22 hFE22
  rcases split with remaining | contact
  · obtain ⟨hi22,hh22,hg22,_hf22,he22,_helower,_heupper,hiBack23⟩ := remaining
    have hIlow23 : DecimalDigits.carry I 23=1 := by
      change SevenColumn.carry (I 22) (DecimalDigits.carry I 22)=1
      rw [hi22,hIlow22]
      all_goals decide +kernel
    have hHlow23 : DecimalDigits.carry H 23=0 := by
      change SevenColumn.carry (H 22) (DecimalDigits.carry H 22)=0
      rw [hh22,hHlow22]
      all_goals decide +kernel
    have hGlow23 : DecimalDigits.carry G 23=0 := by
      change SevenColumn.carry (G 22) (DecimalDigits.carry G 22)=0
      rw [hg22,hGlow22]
      unfold SevenColumn.carry
      omega
    have hIr23 := (eThreeSevenFolded% reverse_frame) I L 23
      base.admissible_I h23L
    have hHr23 := (eThreeSevenFolded% reverse_frame) H L 23
      base.admissible_H h23L
    have hGr23 := (eThreeSevenFolded% reverse_frame) G L 23
      base.admissible_G h23L
    have hFr23 := (eThreeSevenFolded% reverse_frame) F L 23
      base.admissible_F h23L
    simp only [Nat.reduceAdd] at hIr23 hHr23 hGr23 hFr23
    rw [hiBack23] at hIr23
    have hIH23 := (eThreeSevenFolded% nongrowing_emission) I L 23
      base.admissible_I h23L base.mode_I
    have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
      base.admissible_H h23L base.mode_H
    have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
      base.admissible_G h23L base.mode_G
    simp only [Nat.reduceAdd] at hIH23 hHG23 hGF23
    rw [base.map_IH 23 h23L,hIlow23] at hIH23
    rw [base.map_HG 23 h23L,hHlow23] at hHG23
    rw [base.map_GF 23 h23L,hGlow23] at hGF23
    obtain ⟨hi14,hiBack24⟩ := seven_contact_reverse_one
      (I 23) (H 23) (G 23) (F 23)
      (DecimalDigits.carry H (L-23)) (DecimalDigits.carry G (L-23))
      (DecimalDigits.carry F (L-23)) (DecimalDigits.carry I (L-24))
      (DecimalDigits.carry H (L-24)) (DecimalDigits.carry G (L-24))
      (DecimalDigits.carry F (L-24))
      hi23Upper
      ((eThreeSevenFolded% port_bit) G L 23 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 23 base.admissible_F)
      ((eThreeSevenFolded% port_bit) I L 24 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 24 base.admissible_H)
      (by simpa only [he22Seven] using he22)
      hIr23 hHr23 hGr23 hFr23 hIH23 hHG23 hGF23
    exact ⟨he20,he21,heBack22,hi14,hiBack24⟩
  · have hf22 := contact.1
    omega

theorem original_sixteen_thirteen_eight_fourteen_eleven_seven_excluded
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22)
      ∧ (columnSum i L k=14 → k=20 ∨ k=22)
      ∧ (columnSum i L k=14 → k=20)
      ∧ (k=22 →
        columnSum i L 22=10 ∧ columnSum h L 22=0 ∧ columnSum g L 22=1 ∧
        columnSum f L 22≤4 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        columnSum i L 23≤4)
      ∧ (columnSum i L k=14 →
        9≤columnSum i L 21 ∧ columnSum i L 21≤11)
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 22=4 ∧
          (columnSum i L 23=9 ∨ columnSum i L 23=10))
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 23=9)
      ∧ (columnSum i L k=14 →
        columnSum i L 21=9 ∨ columnSum i L 21=11)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 22=9 ∧ columnSum h L 22=0 ∧
        columnSum g L 22≤1 ∧ columnSum f L 22≤4 ∧
        3≤columnSum e L 22 ∧ columnSum e L 22≤9 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=1)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        9≤columnSum i L 23 ∧ columnSum i L 23≤14 ∧
        columnSum e L 22≤7)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        (columnSum i L 23=14 →
          DecimalDigits.carry (columnSum i L) (L-24)=0) ∧
        columnSum e L 22≤6) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenLow.original_sixteen_thirteen_eight_fourteen_eleven_low
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=11 →
      (columnSum i L 23=14 →
        DecimalDigits.carry (columnSum i L) (L-24)=0) ∧
      columnSum e L 22≤6 := by
    intro hi20 hi21
    obtain ⟨hi22,_hh22,_hg22,hf22Upper,_he22Lower,_he22Upper,_hiBack23⟩ :=
      previousNext hi20 hi21
    obtain ⟨_hi23Lower,hi23Upper,he22Seven⟩ := previousLow hi20 hi21
    have hk20 := hfourteenTwenty hi20
    subst k
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_nextIncoming,_tenth,eleven⟩ := witnesses
    have base := ports.previous_remaining.previous.previous.1
    have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
    have h21L : 21<L := hkL
    have hL22 : L≠22 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 8 (by omega)
      have hindex : L-1-8=13 := by omega
      rw [hindex,hi8,hi13] at reflected
      omega
    have hL23 : L≠23 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 9 (by omega)
      have hindex : L-1-9=13 := by omega
      rw [hindex,hi9,hi13] at reflected
      omega
    have h23L : 23<L := by omega
    have hI11 : columnSum i L 11=9 :=
      (eleven hi7 hi8 hi9).incoming_eleventh.2.1
    have hL24 : L≠24 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 11 (by omega)
      have hindex : L-1-11=12 := by omega
      rw [hindex,hI11,hi12] at reflected
      omega
    have h24L : 24<L := by omega
    have reverseZero : columnSum i L 23=14 →
        DecimalDigits.carry (columnSum i L) (L-24)=0 := by
      intro hi23
      exact same_incoming_fourteen_reverse_zero R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve h24L
        hi12 hi13 hi16 hi17 (run 19 (by decide) (by decide)).1
        hi20 hi21 hi22 hi23
    have hnotSeven : columnSum e L 22≠7 := by
      intro he7
      obtain ⟨_he20,_he21,_heBack22,hi14,hiBack24⟩ :=
        post_eleven_seven_shape L N M V v
          (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          base h23L hi20 hi21 hil hhl hgl hfl hhr hgr hfr her
          hf22Upper hi23Upper he7
      have zero := reverseZero hi14
      omega
    exact ⟨reverseZero,by omega⟩
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow,sharpen⟩

#print axioms original_sixteen_thirteen_eight_fourteen_eleven_seven_excluded
end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenSevenExclusion
