import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixNineNext
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext

/-!
Retain the complete original Six result and the SAME selected witness.
Only its k21/I21=6/E21=9/I22=4 arm is strengthened: I23 is 9,12,13 or14,
E23 is at most16, and all six exact adjacent row families are retained.
The accepted FiveNext choice lemma is reused at its exact scalar premises.
No FirstHit segment or time shift, no added entrance premise, and no global196 claim.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowAdjacent
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196OneGrowthFirstHitNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sixLowFiveAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext ++ n.getId)))

private theorem low_nine_chain
    (h g f e bh bg bf : Nat)
    (_hbh : bh<2) (_hbg : bg<2) (_hbf : bf<2)
    (hh : h=9)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    g=9 ∧ f=9 ∧ e=0 ∧ bh=0 ∧ bg=1 ∧ bf=1 := by
  have hb0 : bh=0 := by
    rw [hh] at rh
    unfold SevenColumn.carry at rh
    omega
  have hg9 : g=9 := by
    rw [hh,hb0] at hgEq
    exact hgEq
  have hb1 : bg=1 := by
    rw [hg9] at rg
    unfold SevenColumn.carry at rg
    omega
  have hf9 : f=9 := by
    rw [hg9,hb1] at gf
    exact gf
  have hf1 : bf=1 := by
    rw [hf9] at rf
    unfold SevenColumn.carry at rf
    omega
  have he0 : e=0 := by
    rw [hf9,hf1] at fe
    exact fe
  exact ⟨hg9,hf9,he0,hb0,hb1,hf1⟩

private theorem six_low_adjacent_rows
    (i h g f e bi bh bg bf : Nat)
    (hi : i≤18)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=9 ∨ i=12 ∨ i=13 ∨ i=14) ∧ e≤16 ∧
    ((i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1) ∨
 (i=12 ∧ h=4 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=1) ∨
 (i=13 ∧ h=6 ∧ g=14 ∧ f=9 ∧ e=0 ∧ bi=0 ∧ bh=1 ∧ bg=1 ∧ bf=1) ∨
 (i=13 ∧ h=7 ∧ g=15+bh ∧ f=10+2*bh+bg ∧ e=1+4*bh+2*bg+bf ∧ bi=1) ∨
 (i=14 ∧ h=8 ∧ g=17+bh ∧ f=14+2*bh+bg ∧ e=9+4*bh+2*bg+bf ∧ bi=0) ∨
 (i=14 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1)) := by
  have hi14 : i≤14 := by
    by_cases upper : i≤14
    · exact upper
    have hi15 : 15≤i := by omega
    have il0 : SevenColumn.lowDigit i 0=i-10 := by
      unfold SevenColumn.lowDigit
      omega
    have ilb : SevenColumn.lowDigit i bi=i+bi-10 := by
      unfold SevenColumn.lowDigit
      omega
    rw [il0,ilb] at ih
    unfold SevenColumn.carry at rh
    omega
  have choices := (sixLowFiveAccepted% five_next_choices)
    i h g 10 0 1 bi bh bg hi14 (by decide) hbi hbh hbg
    ri rh rg ih hgEq (by decide)
  have rows : ((i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1) ∨
 (i=12 ∧ h=4 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=1) ∨
 (i=13 ∧ h=6 ∧ g=14 ∧ f=9 ∧ e=0 ∧ bi=0 ∧ bh=1 ∧ bg=1 ∧ bf=1) ∨
 (i=13 ∧ h=7 ∧ g=15+bh ∧ f=10+2*bh+bg ∧ e=1+4*bh+2*bg+bf ∧ bi=1) ∨
 (i=14 ∧ h=8 ∧ g=17+bh ∧ f=14+2*bh+bg ∧ e=9+4*bh+2*bg+bf ∧ bi=0) ∨
 (i=14 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=0 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1)) := by
    rcases choices with hi9 | hi12 | hi13 | hi14
    · have hbi1 : bi=1 := by
        rw [hi9] at ri
        unfold SevenColumn.carry at ri
        omega
      have hh9 : h=9 := by
        rw [hi9,hbi1] at ih
        exact ih
      obtain ⟨hg9,hf9,he0,hbh0,hbg1,hbf1⟩ :=
        low_nine_chain h g f e bh bg bf hbh hbg hbf hh9 rh rg rf hgEq gf fe
      exact Or.inl ⟨hi9,hh9,hg9,hf9,he0,hbi1,hbh0,hbg1,hbf1⟩
    · have hbi0 : bi=0 := by
        by_cases hzero : bi=0
        · exact hzero
        have hbi1 : bi=1 := by omega
        have hh5 : h=5 := by
          rw [hi12,hbi1] at ih
          exact ih
        have hg11 : g=11+bh := by
          rw [hh5] at hgEq
          unfold SevenColumn.lowDigit at hgEq
          omega
        have hfu : f≤5 := by
          rw [hg11] at gf
          unfold SevenColumn.lowDigit at gf
          omega
        unfold SevenColumn.carry at rf
        omega
      have hh4 : h=4 := by
        rw [hi12,hbi0] at ih
        exact ih
      have hbh0 : bh=0 := by
        by_cases hzero : bh=0
        · exact hzero
        have hbh1 : bh=1 := by omega
        have hg10 : g=10 := by
          rw [hh4,hbh1] at hgEq
          exact hgEq
        have hfu : f≤1 := by
          rw [hg10] at gf
          unfold SevenColumn.lowDigit at gf
          omega
        unfold SevenColumn.carry at rf
        omega
      have hg9 : g=9 := by
        rw [hh4,hbh0] at hgEq
        exact hgEq
      have hbg1 : bg=1 := by
        rw [hg9] at rg
        unfold SevenColumn.carry at rg
        omega
      have hf9 : f=9 := by
        rw [hg9,hbg1] at gf
        exact gf
      have hbf1 : bf=1 := by
        rw [hf9] at rf
        unfold SevenColumn.carry at rf
        omega
      have he0 : e=0 := by
        rw [hf9,hbf1] at fe
        exact fe
      exact Or.inr (Or.inl ⟨hi12,hh4,hg9,hf9,he0,hbi0,hbh0,hbg1,hbf1⟩)
    · by_cases hbi0 : bi=0
      · have hh6 : h=6 := by
          rw [hi13,hbi0] at ih
          exact ih
        have hbh1 : bh=1 := by
          by_cases hone : bh=1
          · exact hone
          have hbh0 : bh=0 := by omega
          have hg13 : g=13 := by
            rw [hh6,hbh0] at hgEq
            exact hgEq
          have hfu : f≤7 := by
            rw [hg13] at gf
            unfold SevenColumn.lowDigit at gf
            omega
          unfold SevenColumn.carry at rf
          omega
        have hg14 : g=14 := by
          rw [hh6,hbh1] at hgEq
          exact hgEq
        have hf8 : f=8+bg := by
          rw [hg14] at gf
          unfold SevenColumn.lowDigit at gf
          omega
        have bits : bg=1 ∧ bf=1 := by
          rw [hf8] at rf
          unfold SevenColumn.carry at rf
          omega
        have hf9 : f=9 := by
          rw [bits.1] at hf8
          exact hf8
        have he0 : e=0 := by
          rw [hf9,bits.2] at fe
          exact fe
        exact Or.inr (Or.inr (Or.inl
          ⟨hi13,hh6,hg14,hf9,he0,hbi0,hbh1,bits.1,bits.2⟩))
      · have hbi1 : bi=1 := by omega
        have hh7 : h=7 := by
          rw [hi13,hbi1] at ih
          exact ih
        have hg15 : g=15+bh := by
          rw [hh7] at hgEq
          unfold SevenColumn.lowDigit at hgEq
          omega
        have hf10 : f=10+2*bh+bg := by
          rw [hg15] at gf
          unfold SevenColumn.lowDigit at gf
          omega
        have he1 : e=1+4*bh+2*bg+bf := by
          rw [hf10] at fe
          unfold SevenColumn.lowDigit at fe
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi13,hh7,hg15,hf10,he1,hbi1⟩)))
    · by_cases hbi0 : bi=0
      · have hh8 : h=8 := by
          rw [hi14,hbi0] at ih
          exact ih
        have hg17 : g=17+bh := by
          rw [hh8] at hgEq
          unfold SevenColumn.lowDigit at hgEq
          omega
        have hf14 : f=14+2*bh+bg := by
          rw [hg17] at gf
          unfold SevenColumn.lowDigit at gf
          omega
        have he9 : e=9+4*bh+2*bg+bf := by
          rw [hf14] at fe
          unfold SevenColumn.lowDigit at fe
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hi14,hh8,hg17,hf14,he9,hbi0⟩))))
      · have hbi1 : bi=1 := by omega
        have hh9 : h=9 := by
          rw [hi14,hbi1] at ih
          exact ih
        obtain ⟨hg9,hf9,he0,hbh0,hbg1,hbf1⟩ :=
          low_nine_chain h g f e bh bg bf hbh hbg hbf hh9 rh rg rf hgEq gf fe
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hi14,hh9,hg9,hf9,he0,hbi1,hbh0,hbg1,hbf1⟩))))
  have he16 : e≤16 := by
    rcases rows with row | row | row | row | row | row
    all_goals
      have heq := row.2.2.2.2.1
      omega
  exact ⟨choices,he16,rows⟩

theorem original_sixteen_thirteen_seven_twenty_one_six_low_adjacent

    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
(((((((((
   (
(
FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      (columnSum i L 21=4 ∨ columnSum i L 21=5 ∨ columnSum i L 21=6 ∨ columnSum i L 21=9) ∧
      (columnSum e L 21=9 →
        (columnSum i L 21=4 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=5 ∧ columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=1 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=9 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∀ k, 21≤k → k+1<L →
        (∀ m, 20≤m → m<k → columnSum i L m=9) → columnSum i L k≠9 →
        k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧
          columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧
          columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=21 → columnSum i L 21=6 → columnSum e L 21=9 →
          ((columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧
            24<L ∧ columnSum i L 22=4 ∧ columnSum h L 22=9 ∧
            columnSum g L 22=9 ∧ columnSum f L 22=9 ∧ columnSum e L 22=0 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
            9≤columnSum i L 23) ∨
           (columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧
            columnSum i L 22=15 ∧ columnSum h L 22=11 ∧ columnSum g L 22=4 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
            ((columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
              DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
              DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
              DecimalDigits.carry (columnSum e L) (L-23)=0) ∨
             (columnSum f L 22=10 ∧
              columnSum e L 22=DecimalDigits.carry (columnSum f L) (L-23) ∧
              DecimalDigits.carry (columnSum g L) (L-23)=1))))))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧
          columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=21 → columnSum i L 21=6 → columnSum e L 21=9 →
          ((columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧
            24<L ∧ columnSum i L 22=4 ∧ columnSum h L 22=9 ∧
            columnSum g L 22=9 ∧ columnSum f L 22=9 ∧ columnSum e L 22=0 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
            9≤columnSum i L 23) ∨
           (columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧
            columnSum i L 22=15 ∧ columnSum h L 22=11 ∧ columnSum g L 22=4 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
            ((columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
              DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
              DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
              DecimalDigits.carry (columnSum e L) (L-23)=0) ∨
             (columnSum f L 22=10 ∧
              columnSum e L 22=DecimalDigits.carry (columnSum f L) (L-23) ∧
              DecimalDigits.carry (columnSum g L) (L-23)=1))))) ∧
        (k=21 → columnSum i L 21=6 → columnSum e L 21=9 →
          columnSum i L 22=4 →
          (columnSum i L 23=9 ∨ columnSum i L 23=12 ∨
            columnSum i L 23=13 ∨ columnSum i L 23=14) ∧
          columnSum e L 23≤16 ∧
          ((columnSum i L 23=9 ∧ columnSum h L 23=9 ∧ columnSum g L 23=9 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
 (columnSum i L 23=12 ∧ columnSum h L 23=4 ∧ columnSum g L 23=9 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=0 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
 (columnSum i L 23=13 ∧ columnSum h L 23=6 ∧ columnSum g L 23=14 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=0 ∧ DecimalDigits.carry (columnSum h L) (L-24)=1 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
 (columnSum i L 23=13 ∧ columnSum h L 23=7 ∧ columnSum g L 23=15+DecimalDigits.carry (columnSum h L) (L-24) ∧ columnSum f L 23=10+2*DecimalDigits.carry (columnSum h L) (L-24)+DecimalDigits.carry (columnSum g L) (L-24) ∧ columnSum e L 23=1+4*DecimalDigits.carry (columnSum h L) (L-24)+2*DecimalDigits.carry (columnSum g L) (L-24)+DecimalDigits.carry (columnSum f L) (L-24) ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
 (columnSum i L 23=14 ∧ columnSum h L 23=8 ∧ columnSum g L 23=17+DecimalDigits.carry (columnSum h L) (L-24) ∧ columnSum f L 23=14+2*DecimalDigits.carry (columnSum h L) (L-24)+DecimalDigits.carry (columnSum g L) (L-24) ∧ columnSum e L 23=9+4*DecimalDigits.carry (columnSum h L) (L-24)+2*DecimalDigits.carry (columnSum g L) (L-24)+DecimalDigits.carry (columnSum f L) (L-24) ∧ DecimalDigits.carry (columnSum i L) (L-24)=0) ∨
 (columnSum i L 23=14 ∧ columnSum h L 23=9 ∧ columnSum g L 23=9 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1)))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixNineNext.original_sixteen_thirteen_seven_twenty_one_six_nine_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,?_⟩
  intro hk hi21 he21 hi22four
  subst k
  have six := prior rfl hi21 he21
  rcases six with low | high
  · obtain ⟨hh21,hg21,hf21,h24L,_hi22,hh22,hg22,hf22,_he22,
      hIR23,hHR23,hGR23,hFR23,_hI23lower⟩ := low
    obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,_remaining⟩ := history.2
    have base := ports.previous_remaining.previous.previous.1
    have hIl22 : DecimalDigits.carry (columnSum i L) 22=0 := by
      change SevenColumn.carry (columnSum i L 21) (DecimalDigits.carry (columnSum i L) 21)=0
      simpa only [hi21,hIL] using (show SevenColumn.carry 6 1=0 from rfl)
    have hHl22 : DecimalDigits.carry (columnSum h L) 22=1 := by
      change SevenColumn.carry (columnSum h L 21) (DecimalDigits.carry (columnSum h L) 21)=1
      simpa only [hh21,hHL] using (show SevenColumn.carry 13 0=1 from rfl)
    have hGl22 : DecimalDigits.carry (columnSum g L) 22=0 := by
      change SevenColumn.carry (columnSum g L 21) (DecimalDigits.carry (columnSum g L) 21)=0
      simpa only [hg21,hGL] using (show SevenColumn.carry 6 1=0 from rfl)
    have hFl22 : DecimalDigits.carry (columnSum f L) 22=1 := by
      change SevenColumn.carry (columnSum f L 21) (DecimalDigits.carry (columnSum f L) 21)=1
      simpa only [hf21,hFL] using (show SevenColumn.carry 14 0=1 from rfl)
    have hIl23 : DecimalDigits.carry (columnSum i L) 23=0 := by
      change SevenColumn.carry (columnSum i L 22) (DecimalDigits.carry (columnSum i L) 22)=0
      simpa only [hi22four,hIl22] using (show SevenColumn.carry 4 0=0 from rfl)
    have hHl23 : DecimalDigits.carry (columnSum h L) 23=1 := by
      change SevenColumn.carry (columnSum h L 22) (DecimalDigits.carry (columnSum h L) 22)=1
      simpa only [hh22,hHl22] using (show SevenColumn.carry 9 1=1 from rfl)
    have hGl23 : DecimalDigits.carry (columnSum g L) 23=0 := by
      change SevenColumn.carry (columnSum g L 22) (DecimalDigits.carry (columnSum g L) 22)=0
      simpa only [hg22,hGl22] using (show SevenColumn.carry 9 0=0 from rfl)
    have hFl23 : DecimalDigits.carry (columnSum f L) 23=1 := by
      change SevenColumn.carry (columnSum f L 22) (DecimalDigits.carry (columnSum f L) 22)=1
      simpa only [hf22,hFl22] using (show SevenColumn.carry 9 1=1 from rfl)
    have h23L : 23<L := by omega
    have hIb24 := (eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I
    have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
    have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
    have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
    have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I h23L
    have hHr23 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23 base.admissible_H h23L
    have hGr23 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 23 base.admissible_G h23L
    have hFr23 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23 base.admissible_F h23L
    simp only [Nat.reduceAdd] at hIr23 hHr23 hGr23 hFr23
    rw [hIR23] at hIr23
    rw [hHR23] at hHr23
    rw [hGR23] at hGr23
    rw [hFR23] at hFr23
    have hIH23 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23 base.admissible_I h23L base.mode_I
    have hHG23 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23 base.admissible_H h23L base.mode_H
    have hGF23 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23 base.admissible_G h23L base.mode_G
    have hFE23 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23 base.admissible_F h23L base.mode_F
    simp only [Nat.reduceAdd] at hIH23 hHG23 hGF23 hFE23
    rw [base.map_IH 23 h23L,hIl23] at hIH23
    rw [base.map_HG 23 h23L,hHl23] at hHG23
    rw [base.map_GF 23 h23L,hGl23] at hGF23
    rw [base.map_FE 23 h23L,hFl23] at hFE23
    exact six_low_adjacent_rows
      (columnSum i L 23) (columnSum h L 23) (columnSum g L 23)
      (columnSum f L 23) (columnSum e L 23)
      (DecimalDigits.carry (columnSum i L) (L-24))
      (DecimalDigits.carry (columnSum h L) (L-24))
      (DecimalDigits.carry (columnSum g L) (L-24))
      (DecimalDigits.carry (columnSum f L) (L-24))
      (base.admissible_I.2.2.1 23 h23L) hIb24 hHb24 hGb24 hFb24
      hIr23 hHr23 hGr23 hFr23 hIH23 hHG23 hGF23 hFE23
  · have hi15 := high.2.2.2.1
    omega

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowAdjacent

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowAdjacent.original_sixteen_thirteen_seven_twenty_one_six_low_adjacent
