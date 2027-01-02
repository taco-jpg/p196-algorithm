import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightContactRestriction

/-!
Refine the SAME selected original k22/E22=8 contact after the existing
original-time middle-weight exclusion. The four retained nongrowing maps
give I23=13 or the saturated row I/H/G/F/E23=14/9/18/18/17.
The complete previous original history and both old witness tuples remain.
All other contacts and the I23=13 alternative remain open.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightNextRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction

open CapActualFirstHitNineRunFortyExitObstruction

open CapActualFirstHitNineRunThirtyEightExitObstruction

open CapActualFirstHitNineRunThirtyFourExitObstruction

open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction


open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage

open CapActualFirstHitNineRunTwentyTwoContactMode

open CapActualFirstHitNineRunTwentyTwoContactObstruction


open CapActualFirstHitNineRunTwentyTwoG12Exclusion

open CapActualFirstHitNineRunTwentyTwoEightContactRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling

private theorem eight_contact_next_row
    (i h g f e a b c d : Nat)
    (hi : i<19) (ha : a<2) (_hb : b<2) (hc : c<2) (hd : d<2)
    (ri : SevenColumn.carry i a=1)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=1)
    (rf : SevenColumn.carry f d=1)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d)
    (weight : digitWeight e≤3 ∨ 8≤digitWeight e) :
    i=13 ∨ (i=14 ∧ h=9 ∧ g=18 ∧ f=18 ∧ e=17 ∧
      a=0 ∧ b=0 ∧ c=1 ∧ d=1) := by
  unfold SevenColumn.carry at ri rh rg rf
  unfold SevenColumn.lowDigit at ih hg gf fe
  unfold digitWeight at weight
  have hiLower : 9≤i := by omega
  have hiLowDigit : (i+1)%10=i-9 := by omega
  have hiHighDigit : (i+a)%10=i+a-10 := by omega
  rw [hiLowDigit,hiHighDigit] at ih
  have hhSmall : h+b<10 := by omega
  have hhLowDigit : (h+0)%10=h := by
    simpa only [Nat.add_zero] using
      (Nat.mod_eq_of_lt (show h<10 by omega))
  have hhHighDigit : (h+b)%10=h+b := Nat.mod_eq_of_lt hhSmall
  rw [hhLowDigit,hhHighDigit] at hg
  have hgLower : 9≤g := by omega
  have hgUpper : g<19 := by omega
  have hgLowDigit : (g+1)%10=g-9 := by omega
  have hgHighDigit : (g+c)%10=g+c-10 := by omega
  rw [hgLowDigit,hgHighDigit] at gf
  have hfLower : 9≤f := by omega
  have bounds : 13≤i ∧ i≤14 := by omega
  by_cases hi13 : i=13
  · exact Or.inl hi13
  have hi14 : i=14 := by omega
  have hh9 : h=9 := by omega
  have ha0 : a=0 := by omega
  have hb0 : b=0 := by omega
  have hg18 : g=18 := by omega
  have hf : f=17+c := by omega
  have hfLowDigit : (f+0)%10=f-10 := by omega
  have hfHighDigit : (f+d)%10=f+d-10 := by omega
  rw [hfLowDigit,hfHighDigit] at fe
  have he : e=14+2*c+d := by omega
  have heMod : e%10=e-10 := by omega
  have heDiv : e/10=1 := by omega
  rw [heMod,heDiv] at weight
  have hc1 : c=1 := by omega
  have hd1 : d=1 := by omega
  exact Or.inr ⟨hi14,hh9,hg18,(by omega),(by omega),ha0,hb0,hc1,hd1⟩

private theorem eight_contact_successor_row
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h23L : 23<L)
    (hi22 : I 22=12) (hh22 : H 22=5) (hg22 : G 22=11) (hf22 : F 22=3)
    (hil : DecimalDigits.carry I 22=0)
    (hhl : DecimalDigits.carry H 22=1)
    (hgl : DecimalDigits.carry G 22=0)
    (hfl : DecimalDigits.carry F 22=1)
    (hir : DecimalDigits.carry I (L-23)=1)
    (hhr : DecimalDigits.carry H (L-23)=0)
    (hgr : DecimalDigits.carry G (L-23)=1)
    (hfr : DecimalDigits.carry F (L-23)=1)
    (weight : digitWeight (E 23)≤3 ∨ 8≤digitWeight (E 23)) :
    I 23=13 ∨
      (I 23=14 ∧ H 23=9 ∧ G 23=18 ∧ F 23=18 ∧ E 23=17 ∧
        DecimalDigits.carry I (L-24)=0 ∧
        DecimalDigits.carry H (L-24)=0 ∧
        DecimalDigits.carry G (L-24)=1 ∧
        DecimalDigits.carry F (L-24)=1) := by
  have hil23 : DecimalDigits.carry I 23=1 := by
    change SevenColumn.carry (I 22) (DecimalDigits.carry I 22)=1
    rw [hi22,hil]
    all_goals decide +kernel
  have hhl23 : DecimalDigits.carry H 23=0 := by
    change SevenColumn.carry (H 22) (DecimalDigits.carry H 22)=0
    rw [hh22,hhl]
    all_goals decide +kernel
  have hgl23 : DecimalDigits.carry G 23=1 := by
    change SevenColumn.carry (G 22) (DecimalDigits.carry G 22)=1
    rw [hg22,hgl]
    all_goals decide +kernel
  have hfl23 : DecimalDigits.carry F 23=0 := by
    change SevenColumn.carry (F 22) (DecimalDigits.carry F 22)=0
    rw [hf22,hfl]
    all_goals decide +kernel
  have hIr23 := (eThreeSevenFolded% reverse_frame) I L 23 base.admissible_I h23L
  simp only [Nat.reduceAdd] at hIr23
  rw [hir] at hIr23
  have hHr23 := (eThreeSevenFolded% reverse_frame) H L 23 base.admissible_H h23L
  simp only [Nat.reduceAdd] at hHr23
  rw [hhr] at hHr23
  have hGr23 := (eThreeSevenFolded% reverse_frame) G L 23 base.admissible_G h23L
  simp only [Nat.reduceAdd] at hGr23
  rw [hgr] at hGr23
  have hFr23 := (eThreeSevenFolded% reverse_frame) F L 23 base.admissible_F h23L
  simp only [Nat.reduceAdd] at hFr23
  rw [hfr] at hFr23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) I L 23
    base.admissible_I h23L base.mode_I
  simp only [Nat.reduceAdd] at hIH23
  rw [base.map_IH 23 h23L,hil23] at hIH23
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
    base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hhl23] at hHG23
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
    base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hgl23] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) F L 23
    base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hfl23] at hFE23
  exact eight_contact_next_row (I 23) (H 23) (G 23) (F 23) (E 23)
    (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
    (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
    (by have bound := base.admissible_I.2.2.1 23 h23L; omega)
    ((eThreeSevenFolded% port_bit) I L 24 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 24 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 24 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 24 base.admissible_F)
    hIr23 hHr23 hGr23 hFr23 hIH23 hHG23 hGF23 hFE23 weight

def OriginalNineRunTwentyTwoEightNextHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightContactHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, (
(
(
( (((16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧
    ((columnSum i L) k=13 → (columnSum h L) k=6 ∧ (columnSum g L) k=14 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=14 → (columnSum h L) k=9 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=12 →
    ((columnSum h L) k=4 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∨
    ((columnSum h L) k=4 ∧ (columnSum g L) k=10 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      (columnSum f L) k=DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=11 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      (columnSum f L) k=2+DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=12 ∧ (columnSum f L) k=4 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0))) ∧ k≤24 ∧
    (k=24 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11 ∨ columnSum g L k=12))) ∧ k≤22) ∧
    (k=22 → (columnSum i L k=13 ∨ columnSum i L k=14 ∨ columnSum g L k=9) →
      ∃ previous K,
        Canonical (orbit 196 (tau-2)) previous K ∧ K+1=W ∧
        (∀ j, j<W → nextColumns (columnSum previous K) K j=columnSum gFinal W j) ∧
        GrowingEarlier W K previous gFinal ∧
        17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19)) ∧
    (k=22 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11 ∨ columnSum g L k=12))
    ) ∧
    (k=22 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11))
    ) ∧
    (k=22 → columnSum e L 22=8 →
      digitWeight (columnSum e L 23)≤3 ∨ 8≤digitWeight (columnSum e L 23))
    ) ∧
    (k=22 → columnSum e L 22=8 →
      (columnSum i L 23=13 ∨
        (columnSum i L 23=14 ∧ columnSum h L 23=9 ∧
          columnSum g L 23=18 ∧ columnSum f L 23=18 ∧ columnSum e L 23=17 ∧
          DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
          DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-24)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-24)=1)))

theorem original_nine_run_twenty_two_eight_next
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    OriginalNineRunTwentyTwoEightNextHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_contact
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  have unpacked := old.2
  obtain ⟨k,saved⟩ := unpacked
  have retained := saved
  have selected := saved.1.1.1.1.1.1
  rcases selected with ⟨_hk16,hkL,_hexit,hIL,hHL,hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,_run,_even,_contact13,_contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8
  rcases hk with rfl
  have hi22 : columnSum i L 22=12 := (retained.1.2 rfl).1
  have weight := retained.2 rfl he8
  have witnesses := history.2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
  have base := ports.previous_remaining.previous.previous.1
  have h23L : 23<L := hkL
  have gBit := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have fBit := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  rcases contact12 hi22 with h9 | h10 | h11 | h12
  · have he9 := h9.2.2.2.1
    omega
  · obtain ⟨_hh,_hg,_hiBack,_hhBack,hf,he⟩ := h10
    simp only [Nat.reduceAdd] at hf he
    omega
  · obtain ⟨hh5,hg11,hiBack,hhBack,hf,he⟩ := h11
    simp only [Nat.reduceAdd] at hf he
    have hf3 : columnSum f L 22=3 := by omega
    have hgBack : DecimalDigits.carry (columnSum g L) (L-23)=1 := by omega
    have hfBack : DecimalDigits.carry (columnSum f L) (L-23)=1 := by omega
    exact eight_contact_successor_row L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h23L hi22 hh5 hg11 hf3 hIL hHL hGL hFL
      hiBack hhBack hgBack hfBack weight
  · have he9 := h12.2.2.2.1
    omega

theorem original_firstp_nine_run_twenty_two_eight_next
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N, (
(
(
(
      ((
      (2≤tau-19 ∧ (tau-19)-2<tau-19 ∧ ((tau-19)-2)+7=(tau-19)+5 ∧
        FirstGrowingActualFrame ((tau-19)-2) U N P V v e a p c ∧
        FirstGrowingActualEighthHistory ((tau-19)-2) U N P V v e a p c ∧
        OriginalFifthActualSuccessorHistory ((tau-19)-2) R S s) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyFourContactHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunBelowTwentyFourHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoModeHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoLowContactHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoTwoLowContactsHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightContactHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightNextHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_twenty_two_eight_contact
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  have earlier := saved.1.1
  rcases earlier with ⟨⟨⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩,_mode⟩,_low⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_eight_next
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoEightNextRestriction

#print axioms CapActualFirstHitNineRunTwentyTwoEightNextRestriction.original_nine_run_twenty_two_eight_next
#print axioms CapActualFirstHitNineRunTwentyTwoEightNextRestriction.original_firstp_nine_run_twenty_two_eight_next
