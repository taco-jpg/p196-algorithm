import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenExclusion

/-!
Preserve the complete original selected I17=8/I18=4 history and its SAME
I20=14 witness. In the remaining I21=11 arm, every I22 different from9
creates the original F22=E22=9 contact and is excluded by the existing
original-time callback. The real I22=9 source-nine wrap remains, with its
actual next rows and reverse port. No whole I21=11 exclusion is claimed.

The accepted post_fourteen_f_nine arithmetic, existing map setup and
original_twenty_two_contact_impossible transport are reused with their
prior credit. All old witnesses, maps, times, source-nine alternatives and
terminal widths remain. No inverse search or native execution is used.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenNine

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

private theorem eleven_one_zero_contact
    (h g f e a b c d z : Nat) (ha : a<2) (hb : b<2)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit 11 1+SevenColumn.lowDigit 11 a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    h=4 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by
  have hbnd : h+b<10 := by unfold SevenColumn.carry at rh; omega
  have gbnd : g+c<10 := by unfold SevenColumn.carry at rg; omega
  have fbnd : f+d<10 := by unfold SevenColumn.carry at rf; omega
  have ebnd : e+z<10 := by unfold SevenColumn.carry at re; omega
  have hmod : SevenColumn.lowDigit 11 a=1+a := by
    unfold SevenColumn.lowDigit
    omega
  rw [hmod] at ih
  change h=2+(1+a) at ih
  have hl1 : SevenColumn.lowDigit h 1=h+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlb : SevenColumn.lowDigit h b=h+b := Nat.mod_eq_of_lt hbnd
  rw [hl1,hlb] at hg
  have hg9 : g=9 := by
    by_cases hnine : g=9
    · exact hnine
    · have gl1 : SevenColumn.lowDigit g 1=g+1 :=
        Nat.mod_eq_of_lt (by omega)
      have glc : SevenColumn.lowDigit g c=g+c := Nat.mod_eq_of_lt gbnd
      rw [gl1,glc] at gf
      omega
  have ha1 : a=1 := by omega
  have hh4 : h=4 := by omega
  have hb0 : b=0 := by omega
  have hc0 : c=0 := by omega
  have hf9 : f=9 := by
    rw [hg9,hc0] at gf
    exact gf
  have hd0 : d=0 := by omega
  have he9 : e=9 := by
    rw [hf9,hd0] at fe
    exact fe
  have hz0 : z=0 := by omega
  exact ⟨hh4,hg9,hf9,he9,ha1,hb0,hc0,hd0,hz0⟩

private theorem after_eleven_nine_or_contact
    (i h g f e a b c d z : Nat)
    (hi : i<19) (ha : a<2) (hb : b<2) (hc : c<2)
    (ri : SevenColumn.carry i a=1)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    (i=9 ∧ h=0 ∧ g=b ∧ f=1+2*b+c ∧
      e=3+4*b+2*c+d ∧ 3≤e ∧ e≤9 ∧ a=1) ∨
    (f=9 ∧ e=9 ∧ d=0 ∧ z=0) := by
  have hbnd : h+b<10 := by unfold SevenColumn.carry at rh; omega
  have gbnd : g+c<10 := by unfold SevenColumn.carry at rg; omega
  have fbnd : f+d<10 := by unfold SevenColumn.carry at rf; omega
  have ebnd : e+z<10 := by unfold SevenColumn.carry at re; omega
  by_cases hi9 : i=9
  · have ha1 : a=1 := by
      rw [hi9] at ri
      unfold SevenColumn.carry at ri
      omega
    have hh0 : h=0 := by
      rw [hi9,ha1] at ih
      exact ih
    have hmodb : SevenColumn.lowDigit 0 b=b := by
      unfold SevenColumn.lowDigit
      omega
    have hgb : g=b := by
      rw [hh0,hmodb] at hg
      change g=0+b at hg
      simpa only [Nat.zero_add] using hg
    have gl1 : SevenColumn.lowDigit g 1=g+1 :=
      Nat.mod_eq_of_lt (by omega)
    have glc : SevenColumn.lowDigit g c=g+c :=
      Nat.mod_eq_of_lt gbnd
    have hf : f=1+2*b+c := by
      rw [gl1,glc] at gf
      omega
    have fl1 : SevenColumn.lowDigit f 1=f+1 :=
      Nat.mod_eq_of_lt (by omega)
    have fld : SevenColumn.lowDigit f d=f+d := Nat.mod_eq_of_lt fbnd
    have he : e=3+4*b+2*c+d := by
      rw [fl1,fld] at fe
      omega
    exact Or.inl ⟨hi9,hh0,hgb,hf,he,by omega,by omega,ha1⟩
  · have hi10 : 10≤i := by
      unfold SevenColumn.carry at ri
      omega
    have ihlinear : h+19=2*i+a := by
      unfold SevenColumn.lowDigit at ih
      omega
    have hpositive : 1≤h := by omega
    have hl0 : SevenColumn.lowDigit h 0=h := by
      simpa only [SevenColumn.lowDigit,Nat.add_zero] using
        (Nat.mod_eq_of_lt (show h<10 by omega))
    have hlb : SevenColumn.lowDigit h b=h+b := Nat.mod_eq_of_lt hbnd
    have gpositive : 2≤g := by
      rw [hl0,hlb] at hg
      omega
    have fpositive : 5≤f := by
      by_cases hg9 : g=9
      · have hc0 : c=0 := by omega
        rw [hg9,hc0] at gf
        change f=9 at gf
        omega
      · have gl1 : SevenColumn.lowDigit g 1=g+1 :=
          Nat.mod_eq_of_lt (by omega)
        have glc : SevenColumn.lowDigit g c=g+c := Nat.mod_eq_of_lt gbnd
        rw [gl1,glc] at gf
        omega
    have hf9 : f=9 := by
      by_cases hnine : f=9
      · exact hnine
      · have fl1 : SevenColumn.lowDigit f 1=f+1 :=
          Nat.mod_eq_of_lt (by omega)
        have fld : SevenColumn.lowDigit f d=f+d := Nat.mod_eq_of_lt fbnd
        rw [fl1,fld] at fe
        omega
    have hd0 : d=0 := by omega
    have he9 : e=9 := by
      rw [hf9,hd0] at fe
      exact fe
    have hz0 : z=0 := by omega
    exact Or.inr ⟨hf9,he9,hd0,hz0⟩

private theorem post_fourteen_eleven_nine_or_contact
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
    (her : DecimalDigits.carry E (L-20)=0) :
    E 20=9 ∧ E 21=9 ∧
    ((I 22=9 ∧ H 22=0 ∧ G 22≤1 ∧ F 22≤4 ∧
        3≤E 22 ∧ E 22≤9 ∧ DecimalDigits.carry I (L-23)=1) ∨
      (F 22=9 ∧ E 22=9 ∧ DecimalDigits.carry F 22=1 ∧
        DecimalDigits.carry F (L-23)=0 ∧
        DecimalDigits.carry E (L-23)=0)) := by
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
    eleven_one_zero_contact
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
  have split := after_eleven_nine_or_contact
    (I 22) (H 22) (G 22) (F 22) (E 22)
    (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
    (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
    (DecimalDigits.carry E (L-23))
    hiBound hiBit hhBit hgBit hIr22 hHr22 hGr22 hFr22 hEr22
    hIH22 hHG22 hGF22 hFE22
  rcases split with remaining | contact
  · obtain ⟨hi22,hh22,hg22,hf22,_he22,helower,heupper,hiBack23⟩ := remaining
    exact ⟨he20,he21,Or.inl
      ⟨hi22,hh22,by omega,by omega,helower,heupper,hiBack23⟩⟩
  · obtain ⟨hf22,he22,hfBack23,heBack23⟩ := contact
    exact ⟨he20,he21,Or.inr ⟨hf22,he22,hFlow22,hfBack23,heBack23⟩⟩

theorem original_sixteen_thirteen_eight_fourteen_eleven_nine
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
        DecimalDigits.carry (columnSum i L) (L-23)=1) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenExclusion.original_sixteen_thirteen_eight_fourteen_ten_excluded
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,nineSharpen,tenExcluded⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=11 →
      columnSum i L 22=9 ∧ columnSum h L 22=0 ∧
      columnSum g L 22≤1 ∧ columnSum f L 22≤4 ∧
      3≤columnSum e L 22 ∧ columnSum e L 22≤9 ∧
      DecimalDigits.carry (columnSum i L) (L-23)=1 := by
    intro hi20 hi21
    have hk20 := hfourteenTwenty hi20
    subst k
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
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
    have h23L : 23<L := by omega
    obtain ⟨he20,he21,split⟩ := post_fourteen_eleven_nine_or_contact
      L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h23L hi20 hi21 hil hhl hgl hfl hhr hgr hfr her
    rcases split with remaining | contact
    · exact remaining
    · obtain ⟨hf22,he22,hfCarry,hfBack,heBack⟩ := contact
      have interval : ∀ m, 16≤m → m<22 → columnSum e L m=9 := by
        intro m hm hm22
        by_cases h16 : m=16
        · simpa only [h16] using he16
        by_cases h17 : m=17
        · simpa only [h17] using he17
        by_cases h18 : m=18
        · simpa only [h18] using he18
        by_cases h20 : m=20
        · simpa only [h20] using he20
        by_cases h21 : m=21
        · simpa only [h21] using he21
        exact (run m (by omega) (by omega)).2.2.2.2.1
      exact False.elim
        ((postRunContact% original_twenty_two_contact_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 h23L
          interval hf22 he22 hfCarry hfBack heBack)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,
    nineSharpen,tenExcluded,sharpen⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenNine

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenNine.original_sixteen_thirteen_eight_fourteen_eleven_nine
