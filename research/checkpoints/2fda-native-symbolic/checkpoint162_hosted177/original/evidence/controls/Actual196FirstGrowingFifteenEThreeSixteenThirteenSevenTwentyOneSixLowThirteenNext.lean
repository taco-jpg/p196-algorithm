import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowAdjacent
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixFifteenExclusion

/-!
Retain the complete original SixLow result and its SAME selected witness.
The exact SixHigh conclusion removes I22=15. In the remaining low arm,
I23=13 and H23=6 force I24=8 and the correlated original row24.
All other adjacent row families and all original FirstHit/frame/time premises remain.
This source is a new unentered candidate, not a global actual196 conclusion.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenNext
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

private theorem thirteen_six_next_rows
    (i h g f e bi bh bg bf : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    i=8 ∧ h=17+bi ∧ g=14+2*bi+bh ∧
      f=9+4*bi+2*bh+bg ∧
      e+1=8*bi+4*bh+2*bg+bf ∧ e≤14 := by
  have hi9 : i≤9 := by
    have hc := ri
    unfold SevenColumn.carry at hc
    omega
  have hgn9 : g≠9 := by
    intro hg9
    have hbg1 : bg=1 := by
      rw [hg9] at rg
      unfold SevenColumn.carry at rg
      omega
    have hf0 : f=0 := by
      rw [hg9,hbg1] at gf
      exact gf
    rw [hf0] at rf
    unfold SevenColumn.carry at rf
    omega
  have hhn9 : h≠9 := by
    intro hh9
    have hbh1 : bh=1 := by
      rw [hh9] at rh
      unfold SevenColumn.carry at rh
      omega
    have hg9 : g=9 := by
      rw [hh9,hbh1] at hgEq
      exact hgEq
    exact hgn9 hg9
  have hin9 : i≠9 := by
    intro hi
    have hbi0 : bi=0 := by
      rw [hi] at ri
      unfold SevenColumn.carry at ri
      omega
    have hh9 : h=9 := by
      rw [hi,hbi0] at ih
      exact ih
    exact hhn9 hh9
  have hi8 : i≤8 := by omega
  have ihLinear : h=2*i+1+bi := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hh18 : h≤18 := by omega
  have hh10 : 10≤h := by
    have hc := rh
    unfold SevenColumn.carry at hc
    omega
  have hgLinear : g+20=2*h+bh := by
    unfold SevenColumn.lowDigit at hgEq
    omega
  have hg17 : g≤17 := by omega
  have hg10 : 10≤g := by
    have hc := rg
    unfold SevenColumn.carry at hc
    omega
  have gfLinear : f+20=2*g+1+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hf9 : 9≤f := by
    have hc := rf
    unfold SevenColumn.carry at hc
    omega
  have hiEq : i=8 := by omega
  have hhEq : h=17+bi := by omega
  have hgEq' : g=14+2*bi+bh := by omega
  have hfEq : f=9+4*bi+2*bh+bg := by omega
  have hf16 : f≤16 := by omega
  have feLinear : e+20=2*f+1+bf := by
    have hc := rf
    unfold SevenColumn.carry at hc
    unfold SevenColumn.lowDigit at fe
    omega
  have heEq : e+1=8*bi+4*bh+2*bg+bf := by omega
  have he14 : e≤14 := by omega
  exact ⟨hiEq,hhEq,hgEq',hfEq,heEq,he14⟩

theorem original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_next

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
(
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
 (columnSum i L 23=14 ∧ columnSum h L 23=9 ∧ columnSum g L 23=9 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1))))
) ∧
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
 (columnSum i L 23=14 ∧ columnSum h L 23=9 ∧ columnSum g L 23=9 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧ DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1))) ∧
        (k=21 → columnSum i L 21=6 → columnSum e L 21=9 →
          columnSum i L 22=4 ∧
          (columnSum i L 23=13 → columnSum h L 23=6 →
            columnSum i L 24=8 ∧
            columnSum h L 24=17+DecimalDigits.carry (columnSum i L) (L-25) ∧
            columnSum g L 24=14+2*DecimalDigits.carry (columnSum i L) (L-25)+
              DecimalDigits.carry (columnSum h L) (L-25) ∧
            columnSum f L 24=9+4*DecimalDigits.carry (columnSum i L) (L-25)+
              2*DecimalDigits.carry (columnSum h L) (L-25)+
              DecimalDigits.carry (columnSum g L) (L-25) ∧
            columnSum e L 24+1=8*DecimalDigits.carry (columnSum i L) (L-25)+
              4*DecimalDigits.carry (columnSum h L) (L-25)+
              2*DecimalDigits.carry (columnSum g L) (L-25)+
              DecimalDigits.carry (columnSum f L) (L-25) ∧
            columnSum e L 24≤14))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowAdjacent.original_sixteen_thirteen_seven_twenty_one_six_low_adjacent
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  have stronger := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixFifteenExclusion.original_sixteen_thirteen_seven_twenty_one_six_fifteen_exclusion
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,adjacent⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,adjacent,?_⟩
  intro hk hi21 he21
  subst k
  obtain ⟨kk,hkk21,_hkkL,_hkodd,_hkvalues,_hkIL,_hkHL,_hkGL,_hkFL,
    _hkIR,_hkHR,_hkGR,_hkFR,_hkER,runHigh,_positionsHigh,_priorHigh,forced⟩ :=
    stronger.2 hi17 he17 he18 he19 he20
  have hkk : kk=21 := by
    by_cases same : kk=21
    · exact same
    have hI21nine := (runHigh 21 (by decide) (by omega)).1
    omega
  have hi22four := (forced hkk hi21 he21).1
  refine ⟨hi22four,?_⟩
  intro hi23 hh23
  have rows := (adjacent rfl hi21 he21 hi22four).2.2
  have selected :
      columnSum g L 23=14 ∧ columnSum f L 23=9 ∧ columnSum e L 23=0 ∧
      DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-24)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-24)=1 ∧
      DecimalDigits.carry (columnSum f L) (L-24)=1 := by
    rcases rows with row1 | row2 | row3 | row4 | row5 | row6
    · have hrow := row1.1
      omega
    · have hrow := row2.1
      omega
    · exact row3.2.2
    · have hrow := row4.2.1
      omega
    · have hrow := row5.1
      omega
    · have hrow := row6.1
      omega
  obtain ⟨hg23,hf23,_he23,hIR24,hHR24,hGR24,hFR24⟩ := selected
  rcases prior rfl hi21 he21 with low | high
  · obtain ⟨hh21,hg21,hf21,h24L,_hi22,hh22,hg22,hf22,_he22,
      _hIR23,_hHR23,_hGR23,_hFR23,_hI23lower⟩ := low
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
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=1 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=1
      simpa only [hi23,hIl23] using (show SevenColumn.carry 13 0=1 from rfl)
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=0 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=0
      simpa only [hh23,hHl23] using (show SevenColumn.carry 6 1=0 from rfl)
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=1 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=1
      simpa only [hg23,hGl23] using (show SevenColumn.carry 14 0=1 from rfl)
    have hFl24 : DecimalDigits.carry (columnSum f L) 24=1 := by
      change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=1
      simpa only [hf23,hFl23] using (show SevenColumn.carry 9 1=1 from rfl)
    have hIb25 := (eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I
    have hHb25 := (eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H
    have hGb25 := (eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G
    have hFb25 := (eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F
    have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
    have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
    have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
    have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
    simp only [Nat.reduceAdd] at hIr24 hHr24 hGr24 hFr24
    rw [hIR24] at hIr24
    rw [hHR24] at hHr24
    rw [hGR24] at hGr24
    rw [hFR24] at hFr24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24 hFE24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    rw [base.map_FE 24 h24L,hFl24] at hFE24
    exact thirteen_six_next_rows
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24)
      (columnSum f L 24) (columnSum e L 24)
      (DecimalDigits.carry (columnSum i L) (L-25))
      (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25))
      (DecimalDigits.carry (columnSum f L) (L-25))
      hIb25 hHb25 hGb25 hFb25 hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
  · have hi15 := high.2.2.2.1
    omega

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_next
