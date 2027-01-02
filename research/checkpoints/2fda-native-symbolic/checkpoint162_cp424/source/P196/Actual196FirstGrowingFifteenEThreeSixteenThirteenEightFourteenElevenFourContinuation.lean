import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourteenContact

/-!
Retain the complete SAME original contact and selected exit. In its
I23=14/I24=4 subcase, the outgoing rows give I25<=4 while the SAME
incoming growing J map gives I25>=4. The accepted finite source-nine
tail obstruction then fixes reverse I26=1. The actual outgoing maps
force E23=15, F24=E24=18, H25=9, G25=18, F25>=17, E25>=15 and
9<=I26<=14. The SAME incoming terminal reflection gives 27<L.
The I24=9 source-nine branch, I24<=3 and all other old arms remain.
No whole I23=14 exclusion is claimed. Prior incoming tracking, the
source-nine scalar and finite-tail theorem retain their original credit.
Only original FirstHit/history witnesses and maps are used. Native entry0.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation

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

private theorem outgoing_four_seed
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h26L : 26<L) (hi23 : I 23=14) (hh23 : H 23=9)
    (hg23 : G 23=18) (hf23 : F 23≤17) (he23 : E 23≤15)
    (hi24 : I 24=4) :
    H 24=9 ∧ G 24=18 ∧ F 23=17 ∧ E 23=15 ∧ 17≤F 24 ∧
    DecimalDigits.carry I (L-25)=0 ∧
    DecimalDigits.carry H (L-25)=0 ∧ I 25≤4 := by
  have h23L : 23<L := by omega
  have h24L : 24<L := by omega
  have h25L : 25<L := by omega
  have hHlow23Bit := DecimalDigits.carry_bounded H L
    base.admissible_H.2.2.1 23 (by omega)
  have hHback24Bit := (eThreeSevenFolded% port_bit) H L 24 base.admissible_H
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
    base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hh23,hg23] at hHG23
  have hHports : DecimalDigits.carry H 23=0 ∧
      DecimalDigits.carry H (L-24)=0 := by
    unfold SevenColumn.lowDigit at hHG23
    omega
  have hIlow23Bit := DecimalDigits.carry_bounded I L
    base.admissible_I.2.2.1 23 (by omega)
  have hIlow24 : DecimalDigits.carry I 24=1 := by
    change SevenColumn.carry (I 23) (DecimalDigits.carry I 23)=1
    rw [hi23]
    unfold SevenColumn.carry
    omega
  have hHlow24 : DecimalDigits.carry H 24=0 := by
    change SevenColumn.carry (H 23) (DecimalDigits.carry H 23)=0
    rw [hh23,hHports.1]
    all_goals decide +kernel
  have hHr24 := (eThreeSevenFolded% reverse_frame) H L 24
    base.admissible_H h24L
  simp only [Nat.reduceAdd] at hHr24
  rw [hHports.2] at hHr24
  have hh24Upper : H 24≤9 := by
    unfold SevenColumn.carry at hHr24
    omega
  have hIback25Bit := (eThreeSevenFolded% port_bit) I L 25 base.admissible_I
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) I L 24
    base.admissible_I h24L base.mode_I
  simp only [Nat.reduceAdd] at hIH24
  rw [base.map_IH 24 h24L,hi24,hIlow24] at hIH24
  have hIback25 : DecimalDigits.carry I (L-25)=0 := by
    unfold SevenColumn.lowDigit at hIH24
    omega
  have hh24 : H 24=9 := by
    rw [hIback25] at hIH24
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH24
  have hHback25 : DecimalDigits.carry H (L-25)=0 := by
    rw [hh24] at hHr24
    unfold SevenColumn.carry at hHr24
    omega
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) H L 24
    base.admissible_H h24L base.mode_H
  simp only [Nat.reduceAdd] at hHG24
  rw [base.map_HG 24 h24L,hh24,hHlow24,hHback25] at hHG24
  have hg24 : G 24=18 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG24
  have hGback25Bit := (eThreeSevenFolded% port_bit) G L 25 base.admissible_G
  have hGr24 := (eThreeSevenFolded% reverse_frame) G L 24
    base.admissible_G h24L
  simp only [Nat.reduceAdd] at hGr24
  rw [hg24] at hGr24
  have hGback24 : DecimalDigits.carry G (L-24)=1 := by
    unfold SevenColumn.carry at hGr24
    omega
  have hGlow23Bit := DecimalDigits.carry_bounded G L
    base.admissible_G.2.2.1 23 (by omega)
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
    base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hg23,hGback24] at hGF23
  have hf23Exact : F 23=17 := by
    unfold SevenColumn.lowDigit at hGF23
    omega
  have hGlow24 : DecimalDigits.carry G 24=1 := by
    change SevenColumn.carry (G 23) (DecimalDigits.carry G 23)=1
    rw [hg23]
    unfold SevenColumn.carry
    omega
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) G L 24
    base.admissible_G h24L base.mode_G
  simp only [Nat.reduceAdd] at hGF24
  rw [base.map_GF 24 h24L,hg24,hGlow24] at hGF24
  have hf24Lower : 17≤F 24 := by
    unfold SevenColumn.lowDigit at hGF24
    omega
  have hf24Bound := base.admissible_F.2.2.1 24 h24L
  have hFback25Bit := (eThreeSevenFolded% port_bit) F L 25 base.admissible_F
  have hFr24 := (eThreeSevenFolded% reverse_frame) F L 24
    base.admissible_F h24L
  simp only [Nat.reduceAdd] at hFr24
  have hFback24 : DecimalDigits.carry F (L-24)=1 := by
    unfold SevenColumn.carry at hFr24
    omega
  have hFlow23Bit := DecimalDigits.carry_bounded F L
    base.admissible_F.2.2.1 23 (by omega)
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) F L 23
    base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hf23Exact,hFback24] at hFE23
  have he23Exact : E 23=15 := by
    unfold SevenColumn.lowDigit at hFE23
    omega
  have hIr25 := (eThreeSevenFolded% reverse_frame) I L 25
    base.admissible_I h25L
  have hHr25 := (eThreeSevenFolded% reverse_frame) H L 25
    base.admissible_H h25L
  simp only [Nat.reduceAdd] at hIr25 hHr25
  rw [hIback25] at hIr25
  rw [hHback25] at hHr25
  have hi25Upper : I 25≤9 := by
    unfold SevenColumn.carry at hIr25
    omega
  have hh25Upper : H 25≤9 := by
    unfold SevenColumn.carry at hHr25
    omega
  have hIlow25 : DecimalDigits.carry I 25=0 := by
    change SevenColumn.carry (I 24) (DecimalDigits.carry I 24)=0
    rw [hi24,hIlow24]
    all_goals decide +kernel
  have hIback26Bit := (eThreeSevenFolded% port_bit) I L 26 base.admissible_I
  have hIH25 := (eThreeSevenFolded% nongrowing_emission) I L 25
    base.admissible_I h25L base.mode_I
  simp only [Nat.reduceAdd] at hIH25
  rw [base.map_IH 25 h25L,hIlow25] at hIH25
  have hi25 : I 25≤4 := by
    by_cases h9 : I 25=9
    · rw [h9] at hIr25 hIH25
      have hz : DecimalDigits.carry I (L-26)=0 := by
        unfold SevenColumn.carry at hIr25
        omega
      rw [hz] at hIH25
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hIH25
      omega
    · have hi25Small : I 25≤8 := by omega
      unfold SevenColumn.lowDigit at hIH25
      omega
  exact ⟨hh24,hg24,hf23Exact,he23Exact,hf24Lower,hIback25,hHback25,hi25⟩

private theorem same_incoming_four_future
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 26<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi19 : I 19=9) (hi20 : I 20=14)
    (hi21 : I 21=11) (hi22 : I 22=9) (hi23 : I 23=14)
    (hi24 : I 24=4) (hi25Upper : I 25≤4) :
    27<L ∧ I 25=4 ∧ DecimalDigits.carry I (L-26)=1 := by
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
  have h24S : 24<S := by omega
  have h25S : 25<S := by omega
  have hJI24 := (eThreeSevenFolded% growing_emission) j S 24
    incoming.j_admissible h24S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI24
  rw [incoming.map_ji 24 (by omega),hlow24,hj23,hback24,hi24] at hJI24
  have hJr24 := (eThreeSevenFolded% reverse_frame) j S 24
    incoming.j_admissible h24S
  simp only [Nat.reduceAdd] at hJr24
  rw [hback24] at hJr24
  have hj24Bound := incoming.j_admissible.2.2.1 24 h24S
  have hb25 := (eThreeSevenFolded% port_bit) j S 25 incoming.j_admissible
  have hj24 : j 24=14 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hJI24
    unfold SevenColumn.carry at hJr24
    omega
  have hlow25 : DecimalDigits.carry j 25=1 := by
    change SevenColumn.carry (j 24) (DecimalDigits.carry j 24)=1
    rw [hj24,hlow24]
    all_goals decide +kernel
  have hJI25 := (eThreeSevenFolded% growing_emission) j S 25
    incoming.j_admissible h25S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI25
  rw [incoming.map_ji 25 (by omega),hlow25,hj24] at hJI25
  have hsourceCarry :
      SevenColumn.carry (5+9*1) (DecimalDigits.carry j (S-25))=1 := by
    unfold SevenColumn.carry
    omega
  have hfourLower :=
    (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      5 1 (I 25) (j 25) (DecimalDigits.carry j (S-25))
      (by decide) hb25 hsourceCarry hJI25).1
  have hi25 : I 25=4 := by omega
  have hj25Bound := incoming.j_admissible.2.2.1 25 h25S
  have hj25 : j 25=9 := by
    rw [hi25] at hJI25
    unfold SevenColumn.lowDigit at hJI25
    omega
  have hback25 : DecimalDigits.carry j (S-25)=0 := by
    rw [hj25,hi25] at hJI25
    unfold SevenColumn.lowDigit at hJI25
    omega
  have hJr25 := (eThreeSevenFolded% reverse_frame) j S 25
    incoming.j_admissible h25S
  simp only [Nat.reduceAdd] at hJr25
  rw [hj25,hback25] at hJr25
  have hback26 : DecimalDigits.carry j (S-26)=0 := by
    unfold SevenColumn.carry at hJr25
    omega
  have hlow26 : DecimalDigits.carry j 26=1 := by
    change SevenColumn.carry (j 25) (DecimalDigits.carry j 25)=1
    rw [hj25,hlow25]
    all_goals decide +kernel
  have h26S : 26<S := by
    by_cases hlt : 26<S
    · exact hlt
    · have hS : S=26 := by omega
      have hj0 : j 0=10 :=
        congrArg (fun xs : List Nat => xs.headD 0) incoming.original_j_prefix
      have href := incoming.j_admissible.2.2.2.1 0 (by omega)
      have hindex : S-1-0=25 := by omega
      rw [hindex,hj0,hj25] at href
      omega
  have hIback26Bit := (eThreeSevenFolded% port_bit) I L 26 base.admissible_I
  have hIback26 : DecimalDigits.carry I (L-26)=1 := by
    by_cases hone : DecimalDigits.carry I (L-26)=1
    · exact hone
    · have hzero : DecimalDigits.carry I (L-26)=0 := by omega
      exact False.elim
        (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
          j I S L 26 incoming.j_admissible base.admissible_I hSL incoming.map_ji
          incoming.grow_j (by decide) h26S hj25 hlow26 hback26 hzero)
  exact ⟨by omega,hi25,hIback26⟩


private theorem outgoing_four_future
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h26L : 26<L) (hi24 : I 24=4) (hh24 : H 24=9)
    (hg23 : G 23=18) (hg24 : G 24=18) (hf23 : F 23=17) (hi25 : I 25=4)
    (hiBack26 : DecimalDigits.carry I (L-26)=1)
    (hhBack25 : DecimalDigits.carry H (L-25)=0) :
    H 25=9 ∧ G 25=18 ∧ F 24=18 ∧ E 24=18 ∧
    17≤F 25 ∧ 15≤E 25 ∧ 9≤I 26 ∧ I 26≤14 := by
  have h24L : 24<L := by omega
  have h25L : 25<L := by omega
  have hIlow24Bit := DecimalDigits.carry_bounded I L
    base.admissible_I.2.2.1 24 (by omega)
  have hIlow25 : DecimalDigits.carry I 25=0 := by
    change SevenColumn.carry (I 24) (DecimalDigits.carry I 24)=0
    rw [hi24]
    unfold SevenColumn.carry
    omega
  have hIH25 := (eThreeSevenFolded% nongrowing_emission) I L 25
    base.admissible_I h25L base.mode_I
  simp only [Nat.reduceAdd] at hIH25
  rw [base.map_IH 25 h25L,hi25,hIlow25,hiBack26] at hIH25
  have hh25 : H 25=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH25
  have hHlow24Bit := DecimalDigits.carry_bounded H L
    base.admissible_H.2.2.1 24 (by omega)
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) H L 24
    base.admissible_H h24L base.mode_H
  simp only [Nat.reduceAdd] at hHG24
  rw [base.map_HG 24 h24L,hh24,hg24,hhBack25] at hHG24
  have hHlow24 : DecimalDigits.carry H 24=0 := by
    unfold SevenColumn.lowDigit at hHG24
    omega
  have hHlow25 : DecimalDigits.carry H 25=0 := by
    change SevenColumn.carry (H 24) (DecimalDigits.carry H 24)=0
    rw [hh24,hHlow24]
    all_goals decide +kernel
  have hHr25 := (eThreeSevenFolded% reverse_frame) H L 25
    base.admissible_H h25L
  simp only [Nat.reduceAdd] at hHr25
  rw [hh25,hhBack25] at hHr25
  have hhBack26 : DecimalDigits.carry H (L-26)=0 := by
    unfold SevenColumn.carry at hHr25
    omega
  have hHG25 := (eThreeSevenFolded% nongrowing_emission) H L 25
    base.admissible_H h25L base.mode_H
  simp only [Nat.reduceAdd] at hHG25
  rw [base.map_HG 25 h25L,hh25,hHlow25,hhBack26] at hHG25
  have hg25 : G 25=18 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG25
  have hGback26Bit := (eThreeSevenFolded% port_bit) G L 26 base.admissible_G
  have hGr25 := (eThreeSevenFolded% reverse_frame) G L 25
    base.admissible_G h25L
  simp only [Nat.reduceAdd] at hGr25
  rw [hg25] at hGr25
  have hgBack25 : DecimalDigits.carry G (L-25)=1 := by
    unfold SevenColumn.carry at hGr25
    omega
  have hGlow24Bit := DecimalDigits.carry_bounded G L
    base.admissible_G.2.2.1 24 (by omega)
  have hGlow25 : DecimalDigits.carry G 25=1 := by
    change SevenColumn.carry (G 24) (DecimalDigits.carry G 24)=1
    rw [hg24]
    unfold SevenColumn.carry
    omega
  have hGF25 := (eThreeSevenFolded% nongrowing_emission) G L 25
    base.admissible_G h25L base.mode_G
  simp only [Nat.reduceAdd] at hGF25
  rw [base.map_GF 25 h25L,hg25,hGlow25] at hGF25
  have hf25 : 17≤F 25 := by
    unfold SevenColumn.lowDigit at hGF25
    omega
  have hf25Bound := base.admissible_F.2.2.1 25 h25L
  have hFback26Bit := (eThreeSevenFolded% port_bit) F L 26 base.admissible_F
  have hFr25 := (eThreeSevenFolded% reverse_frame) F L 25
    base.admissible_F h25L
  simp only [Nat.reduceAdd] at hFr25
  have hfBack25 : DecimalDigits.carry F (L-25)=1 := by
    unfold SevenColumn.carry at hFr25
    omega
  have hGlow23Bit := DecimalDigits.carry_bounded G L
    base.admissible_G.2.2.1 23 (by omega)
  have hGlow24 : DecimalDigits.carry G 24=1 := by
    change SevenColumn.carry (G 23) (DecimalDigits.carry G 23)=1
    rw [hg23]
    unfold SevenColumn.carry
    omega
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) G L 24
    base.admissible_G h24L base.mode_G
  simp only [Nat.reduceAdd] at hGF24
  rw [base.map_GF 24 h24L,hg24,hGlow24,hgBack25] at hGF24
  have hf24 : F 24=18 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF24
  have hFlow23Bit := DecimalDigits.carry_bounded F L
    base.admissible_F.2.2.1 23 (by omega)
  have hFlow24 : DecimalDigits.carry F 24=1 := by
    change SevenColumn.carry (F 23) (DecimalDigits.carry F 23)=1
    rw [hf23]
    unfold SevenColumn.carry
    omega
  have hFE24 := (eThreeSevenFolded% nongrowing_emission) F L 24
    base.admissible_F h24L base.mode_F
  simp only [Nat.reduceAdd] at hFE24
  rw [base.map_FE 24 h24L,hf24,hFlow24,hfBack25] at hFE24
  have he24 : E 24=18 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE24
  have hFlow25 : DecimalDigits.carry F 25=1 := by
    change SevenColumn.carry (F 24) (DecimalDigits.carry F 24)=1
    rw [hf24,hFlow24]
    all_goals decide +kernel
  have hFE25 := (eThreeSevenFolded% nongrowing_emission) F L 25
    base.admissible_F h25L base.mode_F
  simp only [Nat.reduceAdd] at hFE25
  rw [base.map_FE 25 h25L,hFlow25] at hFE25
  have he25 : 15≤E 25 := by
    unfold SevenColumn.lowDigit at hFE25
    omega
  have hIback27Bit := (eThreeSevenFolded% port_bit) I L 27 base.admissible_I
  have hIr26 := (eThreeSevenFolded% reverse_frame) I L 26
    base.admissible_I h26L
  simp only [Nat.reduceAdd] at hIr26
  rw [hiBack26] at hIr26
  have hi26Lower : 9≤I 26 := by
    unfold SevenColumn.carry at hIr26
    omega
  have hHr26 := (eThreeSevenFolded% reverse_frame) H L 26
    base.admissible_H h26L
  simp only [Nat.reduceAdd] at hHr26
  rw [hhBack26] at hHr26
  have hh26Upper : H 26≤9 := by
    unfold SevenColumn.carry at hHr26
    omega
  have hIlow26 : DecimalDigits.carry I 26=0 := by
    change SevenColumn.carry (I 25) (DecimalDigits.carry I 25)=0
    rw [hi25,hIlow25]
    all_goals decide +kernel
  have hi26Bound := base.admissible_I.2.2.1 26 h26L
  have hIH26 := (eThreeSevenFolded% nongrowing_emission) I L 26
    base.admissible_I h26L base.mode_I
  simp only [Nat.reduceAdd] at hIH26
  rw [base.map_IH 26 h26L,hIlow26] at hIH26
  have hi26Upper : I 26≤14 := by
    unfold SevenColumn.lowDigit at hIH26
    omega
  exact ⟨hh25,hg25,hf24,he24,hf25,he25,hi26Lower,hi26Upper⟩

theorem original_sixteen_thirteen_eight_fourteen_eleven_four_continuation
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
        columnSum e L 22≤6)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 23=14 →
        columnSum e L 22=6 ∧ columnSum h L 23=9 ∧ columnSum g L 23=18 ∧
        (columnSum f L 23=16 ∨ columnSum f L 23=17) ∧
        12≤columnSum e L 23 ∧ columnSum e L 23≤15 ∧
        (columnSum i L 24≤4 ∨ columnSum i L 24=9))
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 23=14 → columnSum i L 24=4 →
        27<L ∧ columnSum i L 25=4 ∧
        DecimalDigits.carry (columnSum i L) (L-26)=1 ∧
        columnSum h L 24=9 ∧ columnSum g L 24=18 ∧
        columnSum f L 23=17 ∧ columnSum e L 23=15 ∧
        columnSum f L 24=18 ∧ columnSum e L 24=18 ∧
        columnSum h L 25=9 ∧ columnSum g L 25=18 ∧
        17≤columnSum f L 25 ∧ 15≤columnSum e L 25 ∧
        9≤columnSum i L 26 ∧ columnSum i L 26≤14) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourteenContact.original_sixteen_thirteen_eight_fourteen_eleven_fourteen_contact
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow,previousSeven,contact⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=11 →
      columnSum i L 23=14 → columnSum i L 24=4 →
      27<L ∧ columnSum i L 25=4 ∧
      DecimalDigits.carry (columnSum i L) (L-26)=1 ∧
      columnSum h L 24=9 ∧ columnSum g L 24=18 ∧
      columnSum f L 23=17 ∧ columnSum e L 23=15 ∧
      columnSum f L 24=18 ∧ columnSum e L 24=18 ∧
      columnSum h L 25=9 ∧ columnSum g L 25=18 ∧
      17≤columnSum f L 25 ∧ 15≤columnSum e L 25 ∧
      9≤columnSum i L 26 ∧ columnSum i L 26≤14 := by
    intro hi20 hi21 hi23 hi24
    obtain ⟨hi22,_hh22,_hg22,_hf22Upper,_he22Lower,_he22Upper,_hiBack23⟩ :=
      previousNext hi20 hi21
    obtain ⟨_he6,hh23,hg23,hf23Cases,_he23Lower,he23Upper,_nextCases⟩ :=
      contact hi20 hi21 hi23
    have hf23Upper : columnSum f L 23≤17 := by omega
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
    have hI11 : columnSum i L 11=9 :=
      (eleven hi7 hi8 hi9).incoming_eleventh.2.1
    have hL24 : L≠24 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 11 (by omega)
      have hindex : L-1-11=12 := by omega
      rw [hindex,hI11,hi12] at reflected
      omega
    have hL25 : L≠25 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 8 (by omega)
      have hindex : L-1-8=16 := by omega
      rw [hindex,hi8,hi16] at reflected
      omega
    have hL26 : L≠26 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 12 (by omega)
      have hindex : L-1-12=13 := by omega
      rw [hindex,hi12,hi13] at reflected
      omega
    have h26L : 26<L := by omega
    obtain ⟨hh24,hg24,hf23,he23,_hf24Lower,_hiBack25,hhBack25,hi25Upper⟩ :=
      outgoing_four_seed L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        base h26L hi23 hh23 hg23 hf23Upper he23Upper hi24
    obtain ⟨h27L,hi25,hiBack26⟩ :=
      same_incoming_four_future R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve h26L
        hi12 hi13 hi16 hi17 (run 19 (by decide) (by decide)).1
        hi20 hi21 hi22 hi23 hi24 hi25Upper
    obtain ⟨hh25,hg25,hf24,he24,hf25,he25,hi26Lower,hi26Upper⟩ :=
      outgoing_four_future L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        base h26L hi24 hh24 hg23 hg24 hf23 hi25 hiBack26 hhBack25
    exact ⟨h27L,hi25,hiBack26,hh24,hg24,hf23,he23,hf24,he24,
      hh25,hg25,hf25,he25,hi26Lower,hi26Upper⟩
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow,previousSeven,contact,sharpen⟩

#print axioms original_sixteen_thirteen_eight_fourteen_eleven_four_continuation

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation
