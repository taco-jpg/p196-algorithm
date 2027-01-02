import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenExitChoices

/-!
Same original k21/I21five/E21nine history, conditional E22 in {5,6,7}.
Exact 51 allowed adjacent row and reverse-port tuples from the original local equations.
This is a source-only candidate; no native gate has passed for this source.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows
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

def middleExitRows : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (5, 6, 13, 6, 12, 5, 0, 0, 0, 0),
  (5, 6, 13, 6, 12, 6, 0, 0, 0, 1),
  (5, 6, 13, 6, 13, 7, 0, 0, 1, 0),
  (5, 6, 13, 6, 13, 8, 0, 0, 1, 1),
  (5, 6, 13, 7, 14, 9, 0, 1, 0, 0),
  (5, 6, 13, 7, 14, 10, 0, 1, 0, 1),
  (5, 6, 13, 7, 15, 11, 0, 1, 1, 0),
  (5, 6, 13, 7, 15, 12, 0, 1, 1, 1),
  (5, 6, 14, 8, 16, 13, 1, 0, 0, 0),
  (5, 6, 14, 8, 16, 14, 1, 0, 0, 1),
  (5, 6, 14, 8, 17, 15, 1, 0, 1, 0),
  (5, 6, 14, 8, 17, 16, 1, 0, 1, 1),
  (5, 6, 14, 9, 18, 17, 1, 1, 0, 0),
  (5, 6, 14, 9, 18, 18, 1, 1, 0, 1),
  (5, 9, 9, 9, 18, 17, 0, 1, 0, 0),
  (5, 9, 9, 9, 18, 18, 0, 1, 0, 1),
  (6, 6, 14, 9, 9, 9, 1, 1, 1, 0),
  (6, 7, 15, 10, 0, 1, 0, 0, 0, 0),
  (6, 7, 15, 10, 0, 2, 0, 0, 0, 1),
  (6, 7, 15, 10, 1, 3, 0, 0, 1, 0),
  (6, 7, 15, 10, 1, 4, 0, 0, 1, 1),
  (6, 7, 15, 11, 2, 5, 0, 1, 0, 0),
  (6, 7, 15, 11, 2, 6, 0, 1, 0, 1),
  (6, 7, 15, 11, 3, 7, 0, 1, 1, 0),
  (6, 7, 15, 11, 3, 8, 0, 1, 1, 1),
  (6, 7, 16, 12, 4, 9, 1, 0, 0, 0),
  (6, 7, 16, 12, 4, 10, 1, 0, 0, 1),
  (6, 7, 16, 12, 5, 11, 1, 0, 1, 0),
  (6, 7, 16, 12, 5, 12, 1, 0, 1, 1),
  (6, 7, 16, 13, 6, 13, 1, 1, 0, 0),
  (6, 7, 16, 13, 6, 14, 1, 1, 0, 1),
  (6, 7, 16, 13, 7, 15, 1, 1, 1, 0),
  (6, 7, 16, 13, 7, 16, 1, 1, 1, 1),
  (6, 8, 17, 14, 8, 17, 0, 0, 0, 0),
  (6, 8, 17, 14, 8, 18, 0, 0, 0, 1),
  (6, 8, 17, 14, 9, 9, 0, 0, 1, 0),
  (6, 9, 9, 9, 9, 9, 0, 1, 1, 0),
  (7, 6, 14, 9, 9, 0, 1, 1, 1, 1),
  (7, 8, 17, 14, 9, 0, 0, 0, 1, 1),
  (7, 8, 17, 15, 10, 1, 0, 1, 0, 0),
  (7, 8, 17, 15, 10, 2, 0, 1, 0, 1),
  (7, 8, 17, 15, 11, 3, 0, 1, 1, 0),
  (7, 8, 17, 15, 11, 4, 0, 1, 1, 1),
  (7, 8, 18, 16, 12, 5, 1, 0, 0, 0),
  (7, 8, 18, 16, 12, 6, 1, 0, 0, 1),
  (7, 8, 18, 16, 13, 7, 1, 0, 1, 0),
  (7, 8, 18, 16, 13, 8, 1, 0, 1, 1),
  (7, 8, 18, 17, 14, 9, 1, 1, 0, 0),
  (7, 8, 18, 17, 14, 10, 1, 1, 0, 1),
  (7, 8, 18, 17, 15, 11, 1, 1, 1, 0),
  (7, 8, 18, 17, 15, 12, 1, 1, 1, 1),
  (7, 9, 9, 9, 9, 0, 0, 1, 1, 1)
]

private theorem middle_exit_row
    (q i h g f E a b c d bi bh bg bf : Nat)
    (hq : q=5 ∨ q=6 ∨ q=7)
    (hilo : 6≤i)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (hw : q=8*a+4*b+2*c+d)
    (ri : SevenColumn.carry i bi=a)
    (rh : SevenColumn.carry h bh=b)
    (rg : SevenColumn.carry g bg=c)
    (rf : SevenColumn.carry f bf=d)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : E=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (q,i,h,g,f,E,bi,bh,bg,bf) ∈ middleExitRows := by
  have ha0 : a=0 := by omega
  have hi9 : i≤9 := by
    unfold SevenColumn.carry at ri
    omega
  have hiCases : i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  have biCases : bi=0 ∨ bi=1 := by omega
  have bhCases : bh=0 ∨ bh=1 := by omega
  have bgCases : bg=0 ∨ bg=1 := by omega
  have bfCases : bf=0 ∨ bf=1 := by omega
  rcases hiCases with rfl|rfl|rfl|rfl <;>
    rcases biCases with rfl|rfl <;>
    rcases bhCases with rfl|rfl <;>
    rcases bgCases with rfl|rfl <;>
    rcases bfCases with rfl|rfl <;>
    simp_all [SevenColumn.carry, SevenColumn.lowDigit, middleExitRows] <;> omega

theorem original_sixteen_thirteen_seven_twenty_one_five_eleven_middle_rows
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
(((((    (((((((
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
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          (columnSum i L 22=10 ∨ columnSum i L 22=11) ∧
          (columnSum i L 22=10 →
            columnSum h L 22=1 ∧ columnSum g L 22=4 ∧
            columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum e L) (L-23)=0) ∧
          (columnSum i L 22=11 →
            columnSum h L 22=2+DecimalDigits.carry (columnSum i L) (L-23) ∧
            columnSum g L 22=5+2*DecimalDigits.carry (columnSum i L) (L-23)+
              DecimalDigits.carry (columnSum h L) (L-23) ∧
            columnSum f L 22=10+4*DecimalDigits.carry (columnSum i L) (L-23)+
              2*DecimalDigits.carry (columnSum h L) (L-23)+
              DecimalDigits.carry (columnSum g L) (L-23) ∧
            columnSum e L 22=8*DecimalDigits.carry (columnSum i L) (L-23)+
              4*DecimalDigits.carry (columnSum h L) (L-23)+
              2*DecimalDigits.carry (columnSum g L) (L-23)+
              DecimalDigits.carry (columnSum f L) (L-23) ∧
            (DecimalDigits.carry (columnSum i L) (L-23)=1 →
              DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
              DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
              columnSum f L 22=14 ∧
              columnSum e L 22=8+DecimalDigits.carry (columnSum f L) (L-23)))))) ∧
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
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          (columnSum i L 22=10 ∨ columnSum i L 22=11) ∧
          (columnSum i L 22=10 →
            columnSum h L 22=1 ∧ columnSum g L 22=4 ∧
            columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum e L) (L-23)=0) ∧
          (columnSum i L 22=11 →
            columnSum h L 22=2+DecimalDigits.carry (columnSum i L) (L-23) ∧
            columnSum g L 22=5+2*DecimalDigits.carry (columnSum i L) (L-23)+
              DecimalDigits.carry (columnSum h L) (L-23) ∧
            columnSum f L 22=10+4*DecimalDigits.carry (columnSum i L) (L-23)+
              2*DecimalDigits.carry (columnSum h L) (L-23)+
              DecimalDigits.carry (columnSum g L) (L-23) ∧
            columnSum e L 22=8*DecimalDigits.carry (columnSum i L) (L-23)+
              4*DecimalDigits.carry (columnSum h L) (L-23)+
              2*DecimalDigits.carry (columnSum g L) (L-23)+
              DecimalDigits.carry (columnSum f L) (L-23) ∧
            (DecimalDigits.carry (columnSum i L) (L-23)=1 →
              DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
              DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
              columnSum f L 22=14 ∧
              columnSum e L 22=8+DecimalDigits.carry (columnSum f L) (L-23)))) ∧
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          columnSum i L 22=11))) ∧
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
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          (columnSum i L 22=10 ∨ columnSum i L 22=11) ∧
          (columnSum i L 22=10 →
            columnSum h L 22=1 ∧ columnSum g L 22=4 ∧
            columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum e L) (L-23)=0) ∧
          (columnSum i L 22=11 →
            columnSum h L 22=2+DecimalDigits.carry (columnSum i L) (L-23) ∧
            columnSum g L 22=5+2*DecimalDigits.carry (columnSum i L) (L-23)+
              DecimalDigits.carry (columnSum h L) (L-23) ∧
            columnSum f L 22=10+4*DecimalDigits.carry (columnSum i L) (L-23)+
              2*DecimalDigits.carry (columnSum h L) (L-23)+
              DecimalDigits.carry (columnSum g L) (L-23) ∧
            columnSum e L 22=8*DecimalDigits.carry (columnSum i L) (L-23)+
              4*DecimalDigits.carry (columnSum h L) (L-23)+
              2*DecimalDigits.carry (columnSum g L) (L-23)+
              DecimalDigits.carry (columnSum f L) (L-23) ∧
            (DecimalDigits.carry (columnSum i L) (L-23)=1 →
              DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
              DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
              columnSum f L 22=14 ∧
              columnSum e L 22=8+DecimalDigits.carry (columnSum f L) (L-23)))) ∧
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          columnSum i L 22=11) ∧
        (k=21 → columnSum i L 21=5 → columnSum e L 21=9 →
          25<L ∧ 6≤columnSum i L 23 ∧ columnSum i L 23≤17 ∧
          columnSum e L 22≤8 ∧
          (columnSum e L 22=8 →
            columnSum h L 22=3 ∧ columnSum g L 22=7 ∧ columnSum f L 22=14 ∧
            DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
            DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
            DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
            DecimalDigits.carry (columnSum f L) (L-23)=0 ∧
            (columnSum i L 23=9 ∨ columnSum i L 23=10) ∧
            1≤columnSum e L 23)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=5 → columnSum e L 21=9 →
      (columnSum e L 22=3 ∨ columnSum e L 22=5 ∨ columnSum e L 22=6 ∨
        columnSum e L 22=7 ∨ columnSum e L 22=8) ∧
      (columnSum e L 22=3 → columnSum i L 23=9) ∧
      (columnSum e L 22=5 → columnSum i L 23=6 ∨ columnSum i L 23=9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=5 → columnSum e L 21=9 →
      (columnSum e L 22=5 ∨ columnSum e L 22=6 ∨ columnSum e L 22=7) →
      (columnSum e L 22, columnSum i L 23, columnSum h L 23,
        columnSum g L 23, columnSum f L 23, columnSum e L 23,
        DecimalDigits.carry (columnSum i L) (L-24),
        DecimalDigits.carry (columnSum h L) (L-24),
        DecimalDigits.carry (columnSum g L) (L-24),
        DecimalDigits.carry (columnSum f L) (L-24)) ∈ middleExitRows) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenExitChoices.original_sixteen_thirteen_seven_twenty_one_five_eleven_exit_choices
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21 he21 he22middle
  have priorOld := old.1
  obtain ⟨k,hk21,_hkL,_hodd,_hvalues,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_positions,prior,onlyEleven,restriction⟩ :=
    priorOld.2 hi17 he17 he18 he19 he20
  have hk : k=21 := by
    by_cases heq : k=21
    · exact heq
    · have h21k : 21<k := by omega
      have hnine := (run 21 (by decide) h21k).1
      omega
  subst k
  have hi22 := onlyEleven rfl hi21 he21
  have choices := prior rfl hi21 he21
  obtain ⟨hh22,hg22,hf22,he22,_high⟩ := choices.2.2 hi22
  obtain ⟨hwide,hilo,_hiupper,_heupper,_eHigh⟩ := restriction rfl hi21 he21
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hIb23 := (eThreeSevenFolded% port_bit) (columnSum i L) L 23 base.admissible_I
  have hHb23 := (eThreeSevenFolded% port_bit) (columnSum h L) L 23 base.admissible_H
  have hGb23 := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have hFb23 := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  have hIb24 := (eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I
  have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have hIl22 := DecimalDigits.carry_bounded (columnSum i L) L base.admissible_I.2.2.1 22 (by omega)
  have hHl22 := DecimalDigits.carry_bounded (columnSum h L) L base.admissible_H.2.2.1 22 (by omega)
  have hGl22 := DecimalDigits.carry_bounded (columnSum g L) L base.admissible_G.2.2.1 22 (by omega)
  have hFl22 := DecimalDigits.carry_bounded (columnSum f L) L base.admissible_F.2.2.1 22 (by omega)
  have hIr0 : DecimalDigits.carry (columnSum i L) (L-23)=0 := by omega
  have hHr1 : DecimalDigits.carry (columnSum h L) (L-23)=1 := by omega
  have hIl23 : DecimalDigits.carry (columnSum i L) 23=1 := by
    change (columnSum i L 22+DecimalDigits.carry (columnSum i L) 22)/10=1
    rw [hi22]
    omega
  have hHl23 : DecimalDigits.carry (columnSum h L) 23=0 := by
    change (columnSum h L 22+DecimalDigits.carry (columnSum h L) 22)/10=0
    omega
  have hGl23 : DecimalDigits.carry (columnSum g L) 23=0 := by
    change (columnSum g L 22+DecimalDigits.carry (columnSum g L) 22)/10=0
    omega
  have hFl23 : DecimalDigits.carry (columnSum f L) 23=1 := by
    change (columnSum f L 22+DecimalDigits.carry (columnSum f L) 22)/10=1
    omega
  have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I (by omega)
  have hHr23 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23 base.admissible_H (by omega)
  have hGr23 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 23 base.admissible_G (by omega)
  have hFr23 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hIr23 hHr23 hGr23 hFr23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23 base.admissible_I (by omega) base.mode_I
  simp only [Nat.reduceAdd] at hIH23
  rw [base.map_IH 23 (by omega),hIl23] at hIH23
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23 base.admissible_H (by omega) base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 (by omega),hHl23] at hHG23
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23 base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 (by omega),hGl23] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23 base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 (by omega),hFl23] at hFE23
  exact middle_exit_row (columnSum e L 22)
    (columnSum i L 23) (columnSum h L 23) (columnSum g L 23)
    (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-23))
    (DecimalDigits.carry (columnSum h L) (L-23))
    (DecimalDigits.carry (columnSum g L) (L-23))
    (DecimalDigits.carry (columnSum f L) (L-23))
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    he22middle hilo hIb24 hHb24 hGb24 hFb24 he22
    hIr23 hHr23 hGr23 hFr23 hIH23 hHG23 hGF23 hFE23

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows.original_sixteen_thirteen_seven_twenty_one_five_eleven_middle_rows

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows
