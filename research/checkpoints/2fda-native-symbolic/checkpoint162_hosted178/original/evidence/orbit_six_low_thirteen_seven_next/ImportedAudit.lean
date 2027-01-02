import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext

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

example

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
            columnSum e L 24≤14)))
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
            columnSum e L 24≤14)) ∧
        (k=21 → columnSum i L 21=6 → columnSum e L 21=9 →
          columnSum i L 23=13 → columnSum h L 23=7 →
          25<L ∧ 9≤columnSum i L 24 ∧ columnSum i L 24≤13 ∧
          DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
          columnSum g L 23=15 ∧
          columnSum f L 23=10+DecimalDigits.carry (columnSum g L) (L-24) ∧
          columnSum e L 23=1+2*DecimalDigits.carry (columnSum g L) (L-24)+
            DecimalDigits.carry (columnSum f L) (L-24) ∧
          columnSum e L 23≤4 ∧
          (columnSum e L 23=4 → columnSum i L 24=13))) := by
  exact Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_seven_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_seven_next

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_seven_next
