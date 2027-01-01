import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact

/-!
Retain the complete SAME original I17=8/I18=4 selected-exit history.
When its selected exit is fourteen, the existing theorem fixes that exit at20.
The exact four outgoing nongrowing maps force the following cell into9..11:
the alternative fourteen creates the original E[16,22) nine block and the
F22=E22=9 contact, excluded by the existing original-time callback. All
source-nine alternatives and all ten-valued selected exits remain explicit.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenNextBound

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

private theorem one_next_bounded_or_fourteen
    (i h g a b c : Nat) (hi : i<19) (ha : a<2)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b) :
    i≤11 ∨ i=14 := by
  by_cases hsmall : i≤11
  · exact Or.inl hsmall
  have hbound : h+b<10 := by
    unfold SevenColumn.carry at rh
    omega
  have gbound : g+c<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hlinear : h+19=2*i+a := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hh9 : h=9 := by
    by_cases hx : h=9
    · exact hx
    · have hh8 : h≤8 := by omega
      have hl1 : SevenColumn.lowDigit h 1=h+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hlb : SevenColumn.lowDigit h b=h+b :=
        Nat.mod_eq_of_lt hbound
      rw [hl1,hlb] at hg
      omega
  exact Or.inr (by omega)

private theorem four_one_zero_contact
    (i h g f e a b c d z : Nat)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    f=9 ∧ e=9 ∧ d=0 ∧ z=0 := by
  have ib : i+a<10 := by unfold SevenColumn.carry at ri; omega
  have hb : h+b<10 := by unfold SevenColumn.carry at rh; omega
  have gb : g+c<10 := by unfold SevenColumn.carry at rg; omega
  have fb : f+d<10 := by unfold SevenColumn.carry at rf; omega
  have eb : e+z<10 := by unfold SevenColumn.carry at re; omega
  have hpositive : 1≤h := by
    by_cases hi9 : i=9
    · have ha0 : a=0 := by omega
      rw [hi9,ha0] at ih
      change h=9 at ih
      omega
    · have hi8 : i≤8 := by omega
      have hl1 : SevenColumn.lowDigit i 1=i+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hla : SevenColumn.lowDigit i a=i+a := Nat.mod_eq_of_lt ib
      rw [hl1,hla] at ih
      omega
  have gpositive : 3≤g := by
    by_cases hh9 : h=9
    · have hb0 : b=0 := by omega
      rw [hh9,hb0] at hg
      change g=9 at hg
      omega
    · have hh8 : h≤8 := by omega
      have hl1 : SevenColumn.lowDigit h 1=h+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hlb : SevenColumn.lowDigit h b=h+b := Nat.mod_eq_of_lt hb
      rw [hl1,hlb] at hg
      omega
  have fpositive : 7≤f := by
    by_cases hg9 : g=9
    · have hc0 : c=0 := by omega
      rw [hg9,hc0] at gf
      change f=9 at gf
      omega
    · have hg8 : g≤8 := by omega
      have hl1 : SevenColumn.lowDigit g 1=g+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hlc : SevenColumn.lowDigit g c=g+c := Nat.mod_eq_of_lt gb
      rw [hl1,hlc] at gf
      omega
  have hf9 : f=9 := by
    by_cases hx : f=9
    · exact hx
    · have hf8 : f≤8 := by omega
      have hl1 : SevenColumn.lowDigit f 1=f+1 :=
        Nat.mod_eq_of_lt (by omega)
      have hld : SevenColumn.lowDigit f d=f+d := Nat.mod_eq_of_lt fb
      rw [hl1,hld] at fe
      omega
  have hd0 : d=0 := by omega
  have he9 : e=9 := by
    rw [hf9,hd0] at fe
    exact fe
  have hz0 : z=0 := by omega
  exact ⟨hf9,he9,hd0,hz0⟩

private theorem fourteen_one_zero_contact
    (h g f e a b c d z : Nat) (ha : a<2)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit 14 1+SevenColumn.lowDigit 14 a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by
  have hb : h+b<10 := by unfold SevenColumn.carry at rh; omega
  have gb : g+c<10 := by unfold SevenColumn.carry at rg; omega
  have fb : f+d<10 := by unfold SevenColumn.carry at rf; omega
  have eb : e+z<10 := by unfold SevenColumn.carry at re; omega
  have hmod : SevenColumn.lowDigit 14 a=4+a := by
    have bit : a=0 ∨ a=1 := by omega
    rcases bit with hzero | hone
    · subst a
      decide +kernel
    · subst a
      decide +kernel
  rw [hmod] at ih
  change h=5+(4+a) at ih
  have hh9 : h=9 := by omega
  have ha0 : a=0 := by omega
  have hb0 : b=0 := by omega
  have hg9 : g=9 := by
    rw [hh9,hb0] at hg
    exact hg
  have hc0 : c=0 := by omega
  have hf9 : f=9 := by
    rw [hg9,hc0] at gf
    exact gf
  have hd0 : d=0 := by omega
  have he9 : e=9 := by
    rw [hf9,hd0] at fe
    exact fe
  have hz0 : z=0 := by omega
  exact ⟨hh9,hg9,hf9,he9,ha0,hb0,hc0,hd0,hz0⟩

private theorem post_fourteen_twenty_next
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h23L : 23<L) (hi20 : I 20=14)
    (hil : DecimalDigits.carry I 20=0)
    (hhl : DecimalDigits.carry H 20=1)
    (hgl : DecimalDigits.carry G 20=1)
    (hfl : DecimalDigits.carry F 20=1)
    (hhr : DecimalDigits.carry H (L-20)=0)
    (hgr : DecimalDigits.carry G (L-20)=0)
    (hfr : DecimalDigits.carry F (L-20)=0)
    (her : DecimalDigits.carry E (L-20)=0) :
    (9≤I 21 ∧ I 21≤11) ∨
    (E 20=9 ∧ E 21=9 ∧ F 22=9 ∧ E 22=9 ∧
      DecimalDigits.carry F 22=1 ∧
      DecimalDigits.carry F (L-23)=0 ∧
      DecimalDigits.carry E (L-23)=0) := by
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
  obtain ⟨hh20,hg20,hf20,hiBack21,hhBack21,hgBack21⟩ :=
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
  have hIr21 := (eThreeSevenFolded% reverse_frame) I L 21
    base.admissible_I h21L
  simp only [Nat.reduceAdd] at hIr21
  rw [hiBack21] at hIr21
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
  have hiLower : 9≤I 21 := by
    have bit := (eThreeSevenFolded% port_bit) I L 22 base.admissible_I
    unfold SevenColumn.carry at hIr21
    omega
  have hiUpper := base.admissible_I.2.2.1 21 h21L
  have split := one_next_bounded_or_fourteen
    (I 21) (H 21) (G 21)
    (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
    (DecimalDigits.carry G (L-22))
    (by omega) ((eThreeSevenFolded% port_bit) I L 22 base.admissible_I)
    hHr21 hGr21 hIH21 hHG21
  rcases split with small | hi21
  · exact Or.inl ⟨hiLower,small⟩
  · rw [hi21] at hIH21
    obtain ⟨hh21,hg21,hf21,he21,hiBack22,hhBack22,hgBack22,hfBack22,heBack22⟩ :=
      fourteen_one_zero_contact
        (H 21) (G 21) (F 21) (E 21)
        (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
        (DecimalDigits.carry G (L-22)) (DecimalDigits.carry F (L-22))
        (DecimalDigits.carry E (L-22))
        ((eThreeSevenFolded% port_bit) I L 22 base.admissible_I)
        hHr21 hGr21 hFr21 hEr21 hIH21 hHG21 hGF21 hFE21
    have hIlow22 : DecimalDigits.carry I 22=1 := by
      change SevenColumn.carry (I 21) (DecimalDigits.carry I 21)=1
      rw [hi21,hIlow21]
      all_goals decide +kernel
    have hHlow22 : DecimalDigits.carry H 22=1 := by
      change SevenColumn.carry (H 21) (DecimalDigits.carry H 21)=1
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
    obtain ⟨hf22,he22,hfBack23,heBack23⟩ :=
      four_one_zero_contact
        (I 22) (H 22) (G 22) (F 22) (E 22)
        (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
        (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
        (DecimalDigits.carry E (L-23))
        hIr22 hHr22 hGr22 hFr22 hEr22 hIH22 hHG22 hGF22 hFE22
    exact Or.inr ⟨he20,he21,hf22,he22,hFlow22,hfBack23,heBack23⟩

theorem original_sixteen_thirteen_eight_fourteen_next_bound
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
        9≤columnSum i L 21 ∧ columnSum i L 21≤11) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact.original_sixteen_thirteen_eight_post_run_twenty_two_contact
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last⟩ := old
  have sharpen : columnSum i L k=14 →
      9≤columnSum i L 21 ∧ columnSum i L 21≤11 := by
    intro hi20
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
    have split := post_fourteen_twenty_next L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h23L hi20 hil hhl hgl hfl hhr hgr hfr her
    rcases split with small | contact
    · exact small
    · obtain ⟨he20,he21,hf22,he22,hfCarry,hfBack,heBack⟩ := contact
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
    hfourteenBefore,heven,hfourteenTwenty,last,sharpen⟩

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenNextBound.original_sixteen_thirteen_eight_fourteen_next_bound

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenNextBound
