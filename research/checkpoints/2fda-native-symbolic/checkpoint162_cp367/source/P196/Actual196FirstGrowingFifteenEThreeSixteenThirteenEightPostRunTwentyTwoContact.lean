import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen
import P196.CapActualFirstHitNineRunTwentyTwoContactObstruction

/-!
Retain the SAME original I17=8/I18=4 post-run witness. The existing complete
original-contact callback excludes the fourteen-valued exit at22 and the
F22=E22=9 alternative of the ten-valued exit there. The exact prior scalar
splits are reused, including the source-nine alternatives. Ten-valued exits
19..22 and the fourteen-valued exit20 remain; no whole-arm claim is made.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact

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

macro "postRunFourteen%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree ++ n.getId)))

macro "postRunContact%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoContactObstruction
    (`CapActualFirstHitNineRunTwentyTwoContactObstruction ++ n.getId)))

private theorem post_twenty_two_contact_or_small
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h23L : 23<L) (hvalues : I 22=10 ∨ I 22=14)
    (hil : DecimalDigits.carry I 22=0)
    (hhl : DecimalDigits.carry H 22=1)
    (hgl : DecimalDigits.carry G 22=1)
    (hfl : DecimalDigits.carry F 22=1)
    (hhr : DecimalDigits.carry H (L-22)=0)
    (hgr : DecimalDigits.carry G (L-22)=0)
    (hfr : DecimalDigits.carry F (L-22)=0)
    (her : DecimalDigits.carry E (L-22)=0) :
    (F 22=9 ∧ E 22=9 ∧ DecimalDigits.carry F (L-23)=0 ∧
      DecimalDigits.carry E (L-23)=0) ∨
    (I 22=10 ∧ H 22=0 ∧ G 22=1 ∧ F 22≤4 ∧
      DecimalDigits.carry I (L-23)=0 ∧ DecimalDigits.carry H (L-23)=0 ∧
      I 23≤4) := by
  have h22L : 22<L := by omega
  have hHr := (eThreeSevenFolded% reverse_frame) H L 22
    base.admissible_H h22L
  have hGr := (eThreeSevenFolded% reverse_frame) G L 22
    base.admissible_G h22L
  have hFr := (eThreeSevenFolded% reverse_frame) F L 22
    base.admissible_F h22L
  have hEr := (eThreeSevenFolded% reverse_frame) E L 22
    base.admissible_E h22L
  simp only [Nat.reduceAdd] at hHr hGr hFr hEr
  rw [hhr] at hHr
  rw [hgr] at hGr
  rw [hfr] at hFr
  rw [her] at hEr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L 22
    base.admissible_I h22L base.mode_I
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L 22
    base.admissible_H h22L base.mode_H
  have hGF := (eThreeSevenFolded% nongrowing_emission) G L 22
    base.admissible_G h22L base.mode_G
  have hFE := (eThreeSevenFolded% nongrowing_emission) F L 22
    base.admissible_F h22L base.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [base.map_IH 22 h22L,hil] at hIH
  rw [base.map_HG 22 h22L,hhl] at hHG
  rw [base.map_GF 22 h22L,hgl] at hGF
  rw [base.map_FE 22 h22L,hfl] at hFE
  rcases hvalues with hi10 | hi14
  · rw [hi10] at hIH
    have split := (postTenIncoming% post_ten_split)
      (H 22) (G 22) (F 22) (E 22)
      (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
      (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
      (DecimalDigits.carry E (L-23))
      ((eThreeSevenFolded% port_bit) I L 23 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 23 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 23 base.admissible_G)
      hFr hEr hIH hHG hGF hFE
    rcases split with big | small
    · exact Or.inl big
    · obtain ⟨hh0,hg1,hf4,hbi0,hbh0,hlink⟩ := small
      have hiCarry : DecimalDigits.carry I 23=1 := by
        change SevenColumn.carry (I 22) (DecimalDigits.carry I 22)=1
        rw [hi10,hil]
        all_goals decide +kernel
      have hhCarry : DecimalDigits.carry H 23=0 := by
        change SevenColumn.carry (H 22) (DecimalDigits.carry H 22)=0
        rw [hh0,hhl]
        all_goals decide +kernel
      have hgCarry : DecimalDigits.carry G 23=0 := by
        change SevenColumn.carry (G 22) (DecimalDigits.carry G 22)=0
        rw [hg1,hgl]
        all_goals decide +kernel
      have hIrNext := (eThreeSevenFolded% reverse_frame) I L 23
        base.admissible_I h23L
      have hHrNext := (eThreeSevenFolded% reverse_frame) H L 23
        base.admissible_H h23L
      have hGrNext := (eThreeSevenFolded% reverse_frame) G L 23
        base.admissible_G h23L
      have hFrNext := (eThreeSevenFolded% reverse_frame) F L 23
        base.admissible_F h23L
      simp only [Nat.reduceAdd] at hIrNext hHrNext hGrNext hFrNext
      rw [hbi0] at hIrNext
      rw [hbh0] at hHrNext
      have hIHNext := (eThreeSevenFolded% nongrowing_emission) I L 23
        base.admissible_I h23L base.mode_I
      have hHGNext := (eThreeSevenFolded% nongrowing_emission) H L 23
        base.admissible_H h23L base.mode_H
      have hGFNext := (eThreeSevenFolded% nongrowing_emission) G L 23
        base.admissible_G h23L base.mode_G
      simp only [Nat.reduceAdd] at hIHNext hHGNext hGFNext
      rw [base.map_IH 23 h23L,hiCarry] at hIHNext
      rw [base.map_HG 23 h23L,hhCarry] at hHGNext
      rw [base.map_GF 23 h23L,hgCarry] at hGFNext
      have hsmall := (postTenIncoming% post_ten_small_next)
        (I 23) (H 23) (G 23) (F 23)
        (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
        (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
        (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
        ((eThreeSevenFolded% port_bit) G L 24 base.admissible_G)
        hIrNext hHrNext hGrNext hFrNext hlink hIHNext hHGNext hGFNext
      exact Or.inr ⟨hi10,hh0,hg1,hf4,hbi0,hbh0,hsmall⟩
  · rw [hi14] at hIH
    obtain ⟨_hh9,_hg9,hf9,_hbi1,_hbh0,_hbg0⟩ :=
      (postRunFourteen% post_fourteen_f_nine)
        (H 22) (G 22) (F 22)
        (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
        (DecimalDigits.carry G (L-23))
        ((eThreeSevenFolded% port_bit) I L 23 base.admissible_I)
        hHr hGr hIH hHG hGF
    have hfBack : DecimalDigits.carry F (L-23)=0 := by
      rw [hf9] at hFr
      unfold SevenColumn.carry at hFr
      omega
    have he9 : E 22=9 := by
      rw [hf9,hfBack] at hFE
      exact hFE
    have heBack : DecimalDigits.carry E (L-23)=0 := by
      rw [he9] at hEr
      unfold SevenColumn.carry at hEr
      omega
    exact Or.inl ⟨hf9,he9,hfBack,heBack⟩

theorem original_sixteen_thirteen_eight_post_run_twenty_two_contact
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
        columnSum i L 23≤4) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen.original_sixteen_thirteen_eight_even_fourteen
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore,heven⟩ := old
  have last : k=22 →
      columnSum i L 22=10 ∧ columnSum h L 22=0 ∧ columnSum g L 22=1 ∧
      columnSum f L 22≤4 ∧
      DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
      columnSum i L 23≤4 := by
    intro hk
    subst k
    have h23L : 23<L := hkL
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
    have base := ports.previous_remaining.previous.previous.1
    have interval : ∀ m, 16≤m → m<22 → columnSum e L m=9 := by
      intro m hm hm22
      by_cases h16 : m=16
      · simpa only [h16] using he16
      by_cases h17 : m=17
      · simpa only [h17] using he17
      by_cases h18 : m=18
      · simpa only [h18] using he18
      exact (run m (by omega) hm22).2.2.2.2.1
    have split := post_twenty_two_contact_or_small L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h23L hvalues hil hhl hgl hfl hhr hgr hfr her
    rcases split with contact | small
    · obtain ⟨hF22,hE22,hFback,hEback⟩ := contact
      exact False.elim
        ((postRunContact% original_twenty_two_contact_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 h23L
          interval hF22 hE22 hfl hFback hEback)
    · exact small
  have fourteenTwenty : columnSum i L k=14 → k=20 := by
    intro hfourteen
    rcases heven hfourteen with h20 | h22
    · exact h20
    · have hten := (last h22).1
      have hvalue : columnSum i L 22=14 := by
        simpa only [h22] using hfourteen
      omega
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore,heven,
    fourteenTwenty,last⟩

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact.original_sixteen_thirteen_eight_post_run_twenty_two_contact

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact
