import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeEightExclusion
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases
import P196.CapActualOriginalTwentyThreeSixteenTwelveBufferObstruction

/-!
The SAME selected k23/I23=6 arm has an exact successor.
The original incoming growing history supplies I24>=4. The source-nine
H24=9 alternative is retained and forced, rather than discarded.
The original-time C23=16/C24=12 obstruction removes only E24=18.
All prior hypotheses, complete result and SAME selected witness remain.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact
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

macro "sixZeroPrevious%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases ++ n.getId)))

private theorem six_low_port
    (f e bg bf : Nat)
    (hfl : 13≤f) (hfu : f≤14) (he : e≤7)
    (hbg : bg<2) (hbf : bf<2)
    (gf : f=SevenColumn.lowDigit 6 1+SevenColumn.lowDigit 6 bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    f=13 ∧ bg=0 ∧ e=6+bf := by
  have hf13 : f=13 := by
    rcases (show f=13 ∨ f=14 by omega) with h13 | h14
    · exact h13
    · have fl : SevenColumn.lowDigit f 0=4 := by rw [h14]; rfl
      have fr : SevenColumn.lowDigit f bf=4+bf := by
        rw [h14]
        rcases (show bf=0 ∨ bf=1 by omega) with hb | hb
        · subst bf; decide
        · subst bf; decide
      rw [fl,fr] at fe
      omega
  have gl : SevenColumn.lowDigit 6 bg=6+bg := Nat.mod_eq_of_lt (by omega)
  have g1 : SevenColumn.lowDigit 6 1=7 := rfl
  rw [g1,gl] at gf
  have hbg0 : bg=0 := by omega
  have fl : SevenColumn.lowDigit f 0=3 := by rw [hf13]; rfl
  have fr : SevenColumn.lowDigit f bf=3+bf := by
    rw [hf13]
    rcases (show bf=0 ∨ bf=1 by omega) with hb | hb
    · subst bf; decide
    · subst bf; decide
  rw [fl,fr] at fe
  exact ⟨hf13,hbg0,by omega⟩

private theorem six_lower_exact_successor
    (i h g f bi bh bg : Nat)
    (hlower : 4≤i)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg) :
    i=4 ∧ h=9 ∧ g=9 ∧ f=18 ∧ bi=1 ∧ bh=0 ∧ bg=0 := by
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hhb : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have hgb : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have il0 : SevenColumn.lowDigit i 0=i := by
    unfold SevenColumn.lowDigit
    rw [Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  have ilb : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hib
  rw [il0,ilb] at ih
  have hh9 : h=9 := by
    by_cases hh : h=9
    · exact hh
    · have hl1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt (by omega)
      have hlb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hhb
      rw [hl1,hlb] at hg
      omega
  have hbh0 : bh=0 := by omega
  have hg9 : g=9 := by
    simpa only [hh9,hbh0,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hg
  have hbg0 : bg=0 := by omega
  have hf18 : f=18 := by
    simpa only [hg9,hbg0,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using gf
  exact ⟨by omega,hh9,hg9,hf18,by omega,hbh0,hbg0⟩

theorem original_sixteen_thirteen_seven_twenty_three_six_exact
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
((((    ((((((((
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
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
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
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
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
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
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
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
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
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum e L 23≤7))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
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
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum e L 23≤7) ∧
        (k=23 → columnSum i L 23=6 →
          columnSum e L 23=7 ∧ columnSum f L 23=13 ∧
          DecimalDigits.carry (columnSum g L) (L-24)=0 ∧
          columnSum i L 24=4 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=9 ∧ columnSum f L 24=18 ∧
          columnSum e L 24=17 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeEightExclusion.original_sixteen_thirteen_seven_twenty_three_eight_exclusion
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,low⟩ := old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,low,?_⟩
  intro hk hi23
  subst k
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have he16 : columnSum e L 16=9 := by
    have first :=
      Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
        R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
    obtain ⟨_kept,_hi14,_hj14,_hh14,_hg14,_hf14,_he14,
      _hi15,_hh15,_hg15,_hf15,_he15,
      _hir16,_hhr16,_hgr16,_hfr16,_her16,_h16L,_choices,
      k0,hk016,_hk0L,_values0,_il0,_hl0,_gl0,_fl0,
      _ir0,_hr0,_gr0,_fr0,_er0,run0,_even0,contact13,_contact14,_contact12⟩ := first
    have hfirst : k0=16 := by
      by_cases heq : k0=16
      · exact heq
      · have hnine := (run0 16 (by decide) (by omega)).1
        omega
    subst k0
    exact (contact13 hi16).2.2.2.1
  have incoming := ports.previous_incoming
  have h23L : 23<L := by omega
  have h24L : 24<L := by omega
  have h25L : 25<L := by
    by_cases h25 : L=25
    · have hs := base.admissible_I.2.2.2.1 16 (by omega)
      have idx : L-1-16=8 := by omega
      rw [idx,hi16,hi8] at hs
      omega
    omega
  have rowSix :
      columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
      13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
      6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
      DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-24)=0 := by
    rcases shape rfl with five | six
    · have h5 := five.1
      omega
    · exact six.2
  obtain ⟨hh23,hg23,hflo,hfhi,_helo,_hehi,hIR24,hHR24⟩ := rowSix
  have hGF23 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum g L) L 23 base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hGL,hg23] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum f L) L 23 base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hFL] at hFE23
  obtain ⟨hf23,hGR24,heEq⟩ := six_low_port
    (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    hflo hfhi (low rfl)
    ((eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G)
    ((eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F)
    hGF23 hFE23
  have earlier :=
    (Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.refine_sixteen_thirteen_seven_nine_continuation
      R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17
  have hi18 := earlier.1
  obtain ⟨_hh18,_hg18,_hf18,_hir19,_hhr19,_hgr19,_hfr19,_her19,hi19⟩ :=
    earlier.2.2.2.2.2 he18
  obtain ⟨_h20S,hj19,hjl20⟩ := (sevenNineParityEntry% same_seven_incoming_eight_base)
    R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 hi17 hi18 hi19
  have hSL := incoming.width_ji
  have bound := (sixZeroPrevious% six_exit_incoming_lower_bound)
    S L (columnSum j S) (columnSum i L)
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j (by omega)
    hj19 hjl20 (run 20 (by decide) (by decide)).1
    (run 21 (by decide) (by decide)).1 (run 22 (by decide) (by decide)).1 hi23
  have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
    change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=_
    rw [hi23,hIL]
    decide
  have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
    change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=_
    rw [hh23,hHL]
    decide
  have hGl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
    change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=_
    rw [hg23,hGL]
    decide
  have hFl24 : DecimalDigits.carry (columnSum f L) 24=1 := by
    change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=_
    rw [hf23,hFL]
    decide
  have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
  have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
  have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
  simp only [Nat.reduceAdd] at hIr24 hHr24 hGr24
  rw [hIR24] at hIr24
  rw [hHR24] at hHr24
  rw [hGR24] at hGr24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
  simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24
  rw [base.map_IH 24 h24L,hIl24] at hIH24
  rw [base.map_HG 24 h24L,hHl24] at hHG24
  rw [base.map_GF 24 h24L,hGl24] at hGF24
  obtain ⟨hi24,hh24,hg24,hf24,hIR25,hHR25,hGR25⟩ := six_lower_exact_successor
    (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
    (DecimalDigits.carry (columnSum i L) (L-25))
    (DecimalDigits.carry (columnSum h L) (L-25))
    (DecimalDigits.carry (columnSum g L) (L-25))
    bound hIr24 hHr24 hGr24 hIH24 hHG24 hGF24
  have hfb := (eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F
  have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
  simp only [Nat.reduceAdd] at hFr24
  rw [hf24] at hFr24
  have fcarry : SevenColumn.carry 18 (DecimalDigits.carry (columnSum f L) (L-25))=1 := by
    unfold SevenColumn.carry
    omega
  rw [fcarry] at hFr24
  have he23 : columnSum e L 23=7 := by omega
  have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
  simp only [Nat.reduceAdd] at hFE24
  rw [base.map_FE 24 h24L,hFl24,hf24] at hFE24
  have flb : SevenColumn.lowDigit 18 (DecimalDigits.carry (columnSum f L) (L-25))=
      8+DecimalDigits.carry (columnSum f L) (L-25) := by
    rcases (show DecimalDigits.carry (columnSum f L) (L-25)=0 ∨
      DecimalDigits.carry (columnSum f L) (L-25)=1 by omega) with hb | hb
    · rw [hb]; decide
    · rw [hb]; decide
  rw [show SevenColumn.lowDigit 18 1=9 from rfl,flb] at hFE24
  have interval : ∀ m, 16≤m → m<23 → columnSum e L m=9 := by
    intro m hm hm23
    by_cases h16 : m=16
    · simpa only [h16] using he16
    by_cases h17 : m=17
    · simpa only [h17] using he17
    by_cases h18 : m=18
    · simpa only [h18] using he18
    by_cases h19 : m=19
    · simpa only [h19] using he19
    exact (run m (by omega) (by omega)).2.2.2.2
  have not18 : columnSum e L 24≠18 := by
    intro he24
    exact CapActualOriginalTwentyThreeSixteenTwelveBufferObstruction.original_twenty_three_seven_eighteen_buffer_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 h24L interval hER he23 he24
  have he24 : columnSum e L 24=17 := by omega
  have hFR25 : DecimalDigits.carry (columnSum f L) (L-25)=0 := by omega
  exact ⟨he23,hf23,hGR24,hi24,hh24,hg24,hf24,he24,hIR25,hHR25,hGR25,hFR25⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact.original_sixteen_thirteen_seven_twenty_three_six_exact
