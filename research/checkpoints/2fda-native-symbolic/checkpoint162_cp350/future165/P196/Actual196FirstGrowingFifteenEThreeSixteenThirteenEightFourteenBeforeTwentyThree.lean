import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyThree

/-!
Exclude the SAME post-run exit14 at23. The complete original exit witness remains;
only an additional implication locates the14 arm at19..22. The10 arm at23 remains.
The four-output contact observation specializes the prior unentered702 preparation
without independent generic arithmetic credit. The exact beaf positive-cell helper
and6d6 original-time obstruction are reused with their full SAME maps and ports.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyThree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem post_fourteen_f_nine
    (h g f bi bh bg : Nat) (hbi : bi<2)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (ih : h=SevenColumn.lowDigit 14 0+SevenColumn.lowDigit 14 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg) :
    h=9 ∧ g=9 ∧ f=9 ∧ bi=1 ∧ bh=0 ∧ bg=0 := by
  have hsmall : h+bh<10 := by
    unfold SevenColumn.carry at rh
    omega
  have gsmall : g+bg<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hmod : SevenColumn.lowDigit 14 bi=4+bi := by
    have bit : bi=0 ∨ bi=1 := by omega
    rcases bit with hzero | hone
    · subst bi
      decide +kernel
    · subst bi
      decide +kernel
  rw [hmod] at ih
  change h=4+(4+bi) at ih
  have hbi1 : bi=1 := by
    by_cases hone : bi=1
    · exact hone
    · have hzero : bi=0 := by omega
      have hh8 : h=8 := by simpa only [hzero] using ih
      have hmodbh : SevenColumn.lowDigit 8 bh=8+bh :=
        Nat.mod_eq_of_lt (by omega)
      rw [hh8,hmodbh] at hg
      change g=9+(8+bh) at hg
      omega
  have hh9 : h=9 := by omega
  have hbh0 : bh=0 := by omega
  have hg9 : g=9 := by
    rw [hh9,hbh0] at hg
    exact hg
  have hbg0 : bg=0 := by omega
  have hf9 : f=9 := by
    rw [hg9,hbg0] at gf
    exact gf
  exact ⟨hh9,hg9,hf9,hbi1,hbh0,hbg0⟩

theorem original_sixteen_thirteen_eight_fourteen_before_twenty_three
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
    ∃ k, 19≤k ∧ k≤23 ∧ k+1<L ∧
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
      ∧ (columnSum i L k=14 → k≤22) := by
  have old := original_sixteen_thirteen_eight_exit_twenty_three
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk23,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩ := old
  have hbefore : columnSum i L k=14 → k≤22 := by
    intro hfourteen
    by_cases hsmall : k≤22
    · exact hsmall
    · have hk : k=23 := by omega
      subst k
      have h23L : 23<L := by omega
      have witnesses := kept.2
      obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
        _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
        _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
      have base := ports.previous_remaining.previous.previous.1
      have hL25 : 25<L := by
        by_cases hwide : 25<L
        · exact hwide
        · have hL : L=25 := by omega
          have reflected := base.admissible_I.2.2.2.1 8 (by omega)
          have hindex : L-1-8=16 := by omega
          rw [hindex,hi8,hi16] at reflected
          omega
      have hHr := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23
        base.admissible_H h23L
      have hGr := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 23
        base.admissible_G h23L
      have hFr := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23
        base.admissible_F h23L
      have hEr := (eThreeSevenFolded% reverse_frame) (columnSum e L) L 23
        base.admissible_E h23L
      simp only [Nat.reduceAdd] at hHr hGr hFr hEr
      rw [hhr] at hHr
      rw [hgr] at hGr
      rw [hfr] at hFr
      rw [her] at hEr
      have hIH := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23
        base.admissible_I h23L base.mode_I
      have hHG := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23
        base.admissible_H h23L base.mode_H
      have hGF := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23
        base.admissible_G h23L base.mode_G
      have hFE := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23
        base.admissible_F h23L base.mode_F
      simp only [Nat.reduceAdd] at hIH hHG hGF hFE
      rw [base.map_IH 23 h23L,hil,hfourteen] at hIH
      rw [base.map_HG 23 h23L,hhl] at hHG
      rw [base.map_GF 23 h23L,hgl] at hGF
      rw [base.map_FE 23 h23L,hfl] at hFE
      obtain ⟨_hH9,_hG9,hF9,_hbi1,_hbh0,_hbg0⟩ := post_fourteen_f_nine
        (columnSum h L 23) (columnSum g L 23) (columnSum f L 23)
        (DecimalDigits.carry (columnSum i L) (L-24))
        (DecimalDigits.carry (columnSum h L) (L-24))
        (DecimalDigits.carry (columnSum g L) (L-24))
        ((eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I)
        hHr hGr hIH hHG hGF
      have hFback : DecimalDigits.carry (columnSum f L) (L-24)=0 := by
        rw [hF9] at hFr
        unfold SevenColumn.carry at hFr
        omega
      have hE23 : columnSum e L 23=9 := by
        rw [hF9,hFback] at hFE
        exact hFE
      have hEback : DecimalDigits.carry (columnSum e L) (L-24)=0 := by
        rw [hE23] at hEr
        unfold SevenColumn.carry at hEr
        omega
      have hpositive : 1≤columnSum e L 24 :=
        (postExitContact% following_contact_positive)
          (columnSum f L) (columnSum e L) L 23
          base.admissible_F base.mode_F base.map_FE (by omega)
          hF9 hfl hFback
      have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
        intro m hm hm24
        by_cases h16 : m=16
        · simpa only [h16] using he16
        by_cases h17 : m=17
        · simpa only [h17] using he17
        by_cases h18 : m=18
        · simpa only [h18] using he18
        by_cases h23 : m=23
        · simpa only [h23] using hE23
        exact (run m (by omega) (by omega)).2.2.2.2.1
      exact False.elim
        ((postExitTwentyFour% original_twenty_four_positive_exit_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 hL25
          interval hpositive hEback)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk23,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hbefore⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree.original_sixteen_thirteen_eight_fourteen_before_twenty_three
