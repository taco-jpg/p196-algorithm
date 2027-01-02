import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenSevenExclusion

/-!
Retain the entire original SAME I20=14/I21=11 history and selected exit.
In the retained I23=14 branch, the previous finite-tail conclusion gives
reverse I24=0. The actual outgoing maps then force E22=6, H23=9 and G23=18,
with F23=16 or17 and 12<=E23<=15. The SAME next emission retains I24<=4
or the genuine source-nine value I24=9.
No whole I23=14 exclusion is claimed. The I21=9 branch and all other
I23 values keep the complete preceding result. Prior contact setup,
source-nine scalar, finite-tail argument and original-time exclusions
keep their original credit. No earlier GrowingLow or shifted FirstHit
is used, and no source or native execution is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourteenContact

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

private theorem fourteen_contact_row
    (e0 h g f e b c d x y w : Nat)
    (he0 : e0≤6) (hy : y<2) (hw : w<2)
    (hsum : e0=3+4*b+2*c+d)
    (rh : SevenColumn.carry h x=b)
    (rg : SevenColumn.carry g y=c)
    (rf : SevenColumn.carry f w=d)
    (ih : h=SevenColumn.lowDigit 14 1+SevenColumn.lowDigit 14 0)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h x)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g y)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f w) :
    e0=6 ∧ h=9 ∧ g=18 ∧ x=0 ∧ (f=16 ∨ f=17) ∧ 12≤e ∧ e≤15 := by
  have hb0 : b=0 := by omega
  have hh9 : h=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
  have hx0 : x=0 := by
    rw [hh9,hb0] at rh
    unfold SevenColumn.carry at rh
    omega
  have hg18 : g=18 := by
    rw [hh9,hx0] at hg
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  have hc1 : c=1 := by
    rw [hg18] at rg
    unfold SevenColumn.carry at rg
    omega
  have hf : f=16+y := by
    rw [hg18] at gf
    unfold SevenColumn.lowDigit at gf
    omega
  have hd1 : d=1 := by
    rw [hf] at rf
    unfold SevenColumn.carry at rf
    omega
  have he : e=12+2*y+w := by
    rw [hf] at fe
    unfold SevenColumn.lowDigit at fe
    omega
  exact ⟨by omega,hh9,hg18,hx0,by omega,by omega,by omega⟩

private theorem post_eleven_fourteen_contact
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h24L : 24<L) (hi20 : I 20=14) (hi21 : I 21=11)
    (hil : DecimalDigits.carry I 20=0)
    (hhl : DecimalDigits.carry H 20=1)
    (hgl : DecimalDigits.carry G 20=1)
    (hfl : DecimalDigits.carry F 20=1)
    (hhr : DecimalDigits.carry H (L-20)=0)
    (hgr : DecimalDigits.carry G (L-20)=0)
    (hfr : DecimalDigits.carry F (L-20)=0)
    (her : DecimalDigits.carry E (L-20)=0)
    (hf22Upper : F 22≤4) (he22Upper : E 22≤6)
    (hi23 : I 23=14) (hiBack24 : DecimalDigits.carry I (L-24)=0) :
    E 22=6 ∧ H 23=9 ∧ G 23=18 ∧ (F 23=16 ∨ F 23=17) ∧
      12≤E 23 ∧ E 23≤15 ∧ (I 24≤4 ∨ I 24=9) := by
  have h23L : 23<L := by omega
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
  obtain ⟨hh21,hg21,hf21,_he21,hiBack22,hhBack22,hgBack22,hfBack22,heBack22⟩ :=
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
  · obtain ⟨hi22,hh22,hg22,_hf22,he22,_helower,_heupper,_hiBack23⟩ := remaining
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
    have hFlow23 : DecimalDigits.carry F 23=0 := by
      change SevenColumn.carry (F 22) (DecimalDigits.carry F 22)=0
      rw [hFlow22]
      unfold SevenColumn.carry
      omega
    have hHr23 := (eThreeSevenFolded% reverse_frame) H L 23
      base.admissible_H h23L
    have hGr23 := (eThreeSevenFolded% reverse_frame) G L 23
      base.admissible_G h23L
    have hFr23 := (eThreeSevenFolded% reverse_frame) F L 23
      base.admissible_F h23L
    simp only [Nat.reduceAdd] at hHr23 hGr23 hFr23
    have hIH23 := (eThreeSevenFolded% nongrowing_emission) I L 23
      base.admissible_I h23L base.mode_I
    have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
      base.admissible_H h23L base.mode_H
    have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
      base.admissible_G h23L base.mode_G
    have hFE23 := (eThreeSevenFolded% nongrowing_emission) F L 23
      base.admissible_F h23L base.mode_F
    simp only [Nat.reduceAdd] at hIH23 hHG23 hGF23 hFE23
    rw [base.map_IH 23 h23L,hIlow23] at hIH23
    rw [base.map_HG 23 h23L,hHlow23] at hHG23
    rw [base.map_GF 23 h23L,hGlow23] at hGF23
    rw [base.map_FE 23 h23L,hFlow23] at hFE23
    rw [hi23,hiBack24] at hIH23
    obtain ⟨he6,hh9,hg18,hhBack24,hfCases,heLower,heUpper⟩ :=
      fourteen_contact_row (E 22) (H 23) (G 23) (F 23) (E 23)
        (DecimalDigits.carry H (L-23)) (DecimalDigits.carry G (L-23))
        (DecimalDigits.carry F (L-23)) (DecimalDigits.carry H (L-24))
        (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
        he22Upper
        ((eThreeSevenFolded% port_bit) G L 24 base.admissible_G)
        ((eThreeSevenFolded% port_bit) F L 24 base.admissible_F)
        he22 hHr23 hGr23 hFr23 hIH23 hHG23 hGF23 hFE23
    have hIr24 := (eThreeSevenFolded% reverse_frame) I L 24
      base.admissible_I h24L
    have hHr24 := (eThreeSevenFolded% reverse_frame) H L 24
      base.admissible_H h24L
    simp only [Nat.reduceAdd] at hIr24 hHr24
    rw [hiBack24] at hIr24
    rw [hhBack24] at hHr24
    have hi24Upper : I 24≤9 := by
      unfold SevenColumn.carry at hIr24
      omega
    have hh24Upper : H 24≤9 := by
      unfold SevenColumn.carry at hHr24
      omega
    have hIlow24 : DecimalDigits.carry I 24=1 := by
      change SevenColumn.carry (I 23) (DecimalDigits.carry I 23)=1
      rw [hi23,hIlow23]
      all_goals decide +kernel
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) I L 24
      base.admissible_I h24L base.mode_I
    simp only [Nat.reduceAdd] at hIH24
    rw [base.map_IH 24 h24L,hIlow24] at hIH24
    have nextCases : I 24≤4 ∨ I 24=9 := by
      by_cases h9 : I 24=9
      · exact Or.inr h9
      · have hsmall : I 24≤8 := by omega
        have bit := (eThreeSevenFolded% port_bit) I L 25 base.admissible_I
        unfold SevenColumn.lowDigit at hIH24
        exact Or.inl (by omega)
    exact ⟨he6,hh9,hg18,hfCases,heLower,heUpper,nextCases⟩
  · have hf22 := contact.1
    omega

theorem original_sixteen_thirteen_eight_fourteen_eleven_fourteen_contact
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
        (columnSum i L 24≤4 ∨ columnSum i L 24=9)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenSevenExclusion.original_sixteen_thirteen_eight_fourteen_eleven_seven_excluded
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow,previousSeven⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=11 →
      columnSum i L 23=14 →
      columnSum e L 22=6 ∧ columnSum h L 23=9 ∧ columnSum g L 23=18 ∧
      (columnSum f L 23=16 ∨ columnSum f L 23=17) ∧
      12≤columnSum e L 23 ∧ columnSum e L 23≤15 ∧
      (columnSum i L 24≤4 ∨ columnSum i L 24=9) := by
    intro hi20 hi21 hi23
    obtain ⟨_hi22,_hh22,_hg22,hf22Upper,_he22Lower,_he22Upper,_hiBack23⟩ :=
      previousNext hi20 hi21
    obtain ⟨reverseZero,he22Six⟩ := previousSeven hi20 hi21
    have hiBack24 := reverseZero hi23
    have hk20 := hfourteenTwenty hi20
    subst k
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_nextIncoming,_tenth,eleven⟩ := witnesses
    have base := ports.previous_remaining.previous.previous.1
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
    have h24L : 24<L := by omega
    exact post_eleven_fourteen_contact L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h24L hi20 hi21 hil hhl hgl hfl hhr hgr hfr her
      hf22Upper he22Six hi23 hiBack24
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,previousNext,previousLow,previousSeven,sharpen⟩

#print axioms original_sixteen_thirteen_eight_fourteen_eleven_fourteen_contact

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourteenContact
