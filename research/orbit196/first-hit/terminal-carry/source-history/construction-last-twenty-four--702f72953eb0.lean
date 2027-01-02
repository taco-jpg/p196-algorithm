import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour

/-! Retain the SAME original post-run history and remove the fourteen/F-nine last-position cases at24. The exact original contact transport is reused; positions19..23 and the ten/small-F last case remain. -/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightLastTen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "postLastContact%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyFourContactObstruction
    (`CapActualFirstHitNineRunTwentyFourContactObstruction ++ n.getId)))

private theorem post_small_f_scalar
    (i h g f e bi bh bg bf be : Nat)
    (hi : i=10 ∨ i=14)
    (hbi : bi<2) (hbg : bg<2)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf)
    (hfne : f≠9) :
    i=10 ∧ h=0 ∧ g=1 ∧ (f=3 ∨ f=4) ∧ 7≤e ∧ e≤9 := by
  have hhs : h+bh<10 := by
    unfold SevenColumn.carry at rh
    omega
  have hgs : g+bg<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hfs : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  have hes : e+be<10 := by
    unfold SevenColumn.carry at re
    omega
  have hf8 : f≤8 := by omega
  have hfd : SevenColumn.lowDigit f 1=f+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hfb : SevenColumn.lowDigit f bf=f+bf :=
    Nat.mod_eq_of_lt hfs
  have heq : e=2*f+1+bf := by
    rw [hfd,hfb] at fe
    omega
  have hf4 : f≤4 := by omega
  have hg8 : g≤8 := by
    by_cases hg9 : g=9
    · have hbg0 : bg=0 := by omega
      have hnine := gf
      rw [hg9,hbg0] at hnine
      have hf9 : f=9 := hnine
      omega
    · omega
  have hgd : SevenColumn.lowDigit g 1=g+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hgb : SevenColumn.lowDigit g bg=g+bg :=
    Nat.mod_eq_of_lt hgs
  have hfeq : f=2*g+1+bg := by
    rw [hgd,hgb] at gf
    omega
  have hg1 : g≤1 := by omega
  have hh8 : h≤8 := by
    by_cases hh9 : h=9
    · have hbh0 : bh=0 := by omega
      have hnine := hg
      rw [hh9,hbh0] at hnine
      have hg9 : g=9 := hnine
      omega
    · omega
  have hhd : SevenColumn.lowDigit h 1=h+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hhb : SevenColumn.lowDigit h bh=h+bh :=
    Nat.mod_eq_of_lt hhs
  have hgeq : g=2*h+1+bh := by
    rw [hhd,hhb] at hg
    omega
  have hh0 : h=0 := by omega
  have hgone : g=1 := by omega
  have hi10 : i=10 := by
    rcases hi with hten | hfourteen
    · exact hten
    · have hmod : SevenColumn.lowDigit 14 bi=4+bi := by
        have hdivision := Nat.mod_add_div (14+bi) 10
        have hquotient : (14+bi)/10=1 := by omega
        unfold SevenColumn.lowDigit
        omega
      rw [hfourteen] at ih
      change h=4+SevenColumn.lowDigit 14 bi at ih
      rw [hmod,hh0] at ih
      omega
  exact ⟨hi10,hh0,hgone,(by omega),(by omega),(by omega)⟩

theorem original_sixteen_thirteen_eight_last_ten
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
    ∃ k, 19≤k ∧ k≤24 ∧ k+1<L ∧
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
      ∧ (k=24 → columnSum i L k=10 ∧ columnSum h L k=0 ∧
        columnSum g L k=1 ∧ (columnSum f L k=3 ∨ columnSum f L k=4) ∧
        7≤columnSum e L k ∧ columnSum e L k≤9) := by
  have old := original_sixteen_thirteen_eight_exit_twenty_four
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk24,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩ := old
  have last : k=24 → columnSum i L k=10 ∧ columnSum h L k=0 ∧
      columnSum g L k=1 ∧ (columnSum f L k=3 ∨ columnSum f L k=4) ∧
      7≤columnSum e L k ∧ columnSum e L k≤9 := by
    intro hk
    subst k
    have h24L : 24<L := by omega
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
    have base := ports.previous_remaining.previous.previous.1
    have hHr := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24
      base.admissible_H h24L
    have hGr := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24
      base.admissible_G h24L
    have hFr := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24
      base.admissible_F h24L
    have hEr := (eThreeSevenFolded% reverse_frame) (columnSum e L) L 24
      base.admissible_E h24L
    simp only [Nat.reduceAdd] at hHr hGr hFr hEr
    rw [hhr] at hHr
    rw [hgr] at hGr
    rw [hfr] at hFr
    rw [her] at hEr
    have hIH := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24
      base.admissible_I h24L base.mode_I
    have hHG := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24
      base.admissible_H h24L base.mode_H
    have hGF := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24
      base.admissible_G h24L base.mode_G
    have hFE := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24
      base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hIH hHG hGF hFE
    rw [base.map_IH 24 h24L,hil] at hIH
    rw [base.map_HG 24 h24L,hhl] at hHG
    rw [base.map_GF 24 h24L,hgl] at hGF
    rw [base.map_FE 24 h24L,hfl] at hFE
    have hFne : columnSum f L 24≠9 := by
      intro hf9
      have hFback : DecimalDigits.carry (columnSum f L) (L-25)=0 := by
        have hr := hFr
        rw [hf9] at hr
        unfold SevenColumn.carry at hr
        omega
      have he9 : columnSum e L 24=9 := by
        have he := hFE
        rw [hf9,hFback] at he
        exact he
      have hEback : DecimalDigits.carry (columnSum e L) (L-25)=0 := by
        have hr := hEr
        rw [he9] at hr
        unfold SevenColumn.carry at hr
        omega
      have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
        intro m hm hm24
        by_cases h16 : m=16
        · simpa only [h16] using he16
        by_cases h17 : m=17
        · simpa only [h17] using he17
        by_cases h18 : m=18
        · simpa only [h18] using he18
        exact (run m (by omega) hm24).2.2.2.2.1
      exact (postLastContact% original_twenty_four_contact_impossible)
        tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
        segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 (by omega)
        interval hf9 he9 hfl hFback hEback
    exact post_small_f_scalar
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24)
      (columnSum f L 24) (columnSum e L 24)
      (DecimalDigits.carry (columnSum i L) (L-25))
      (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25))
      (DecimalDigits.carry (columnSum f L) (L-25))
      (DecimalDigits.carry (columnSum e L) (L-25))
      hvalues
      ((eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I)
      ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
      hHr hGr hFr hEr hIH hHG hGF hFE hFne
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk24,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,last⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightLastTen

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightLastTen.original_sixteen_thirteen_eight_last_ten
