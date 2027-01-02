import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows

/-! Source only: same selected actual k=21, I21=5, E21=9, E22=5/6/7.
No Lean gate or global claim is made. Width and exact central carry compatibility only. -/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleCenter
open Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows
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

private theorem row_bound (q i h g f E bi bh bg bf : Nat)
    (hr : (q,i,h,g,f,E,bi,bh,bg,bf) ∈ middleExitRows) : 6≤i ∧ i≤9 := by
  simp only [middleExitRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals omega

private theorem odd_center_rows (q i h g f E bi bh bg bf : Nat)
    (hr : (q,i,h,g,f,E,bi,bh,bg,bf) ∈ middleExitRows)
    (ai : bi=1) (ah : bh=0) (ag : bg=0) (af : bf=1)
    (pi : i%2=0) (ph : h%2=0) (pg : g%2=0) (pf : f%2=0) (pe : E%2=0) :
    (q,i,h,g,f,E,bi,bh,bg,bf) ∈ [(5, 6, 14, 8, 16, 14, 1, 0, 0, 1), (7, 8, 18, 16, 12, 6, 1, 0, 0, 1)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  simp only [middleExitRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals omega

private theorem even_center_rows (q i h g f E bi bh bg bf : Nat)
    (hr : (q,i,h,g,f,E,bi,bh,bg,bf) ∈ middleExitRows)
    (ai : bi=(i+1)/10) (ah : bh=h/10) (ag : bg=g/10) (af : bf=(f+1)/10) :
    (q,i,h,g,f,E,bi,bh,bg,bf) ∈ [(5, 6, 13, 7, 14, 10, 0, 1, 0, 1), (6, 7, 15, 11, 3, 7, 0, 1, 1, 0), (7, 8, 17, 15, 11, 4, 0, 1, 1, 1)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  simp only [middleExitRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals omega


theorem original_sixteen_thirteen_seven_twenty_one_five_eleven_middle_center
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
((((((    (((((((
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
        DecimalDigits.carry (columnSum f L) (L-24)) ∈ middleExitRows)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=5 → columnSum e L 21=9 →
      (columnSum e L 22=5 ∨ columnSum e L 22=6 ∨ columnSum e L 22=7) →
      47≤L ∧
      (L=47 → (columnSum e L 22, columnSum i L 23, columnSum h L 23,
        columnSum g L 23, columnSum f L 23, columnSum e L 23,
        DecimalDigits.carry (columnSum i L) (L-24),
        DecimalDigits.carry (columnSum h L) (L-24),
        DecimalDigits.carry (columnSum g L) (L-24),
        DecimalDigits.carry (columnSum f L) (L-24)) ∈ [(5, 6, 14, 8, 16, 14, 1, 0, 0, 1), (7, 8, 18, 16, 12, 6, 1, 0, 0, 1)]) ∧
      (L=48 → (columnSum e L 22, columnSum i L 23, columnSum h L 23,
        columnSum g L 23, columnSum f L 23, columnSum e L 23,
        DecimalDigits.carry (columnSum i L) (L-24),
        DecimalDigits.carry (columnSum h L) (L-24),
        DecimalDigits.carry (columnSum g L) (L-24),
        DecimalDigits.carry (columnSum f L) (L-24)) ∈ [(5, 6, 13, 7, 14, 10, 0, 1, 0, 1), (6, 7, 15, 11, 3, 7, 0, 1, 1, 0), (7, 8, 17, 15, 11, 4, 0, 1, 1, 1)])) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleRows.original_sixteen_thirteen_seven_twenty_one_five_eleven_middle_rows tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21 he21 he22middle
  have rows := old.2 hi17 he17 he18 he19 he20 hi21 he21 he22middle
  obtain ⟨k,hk21,_hkL,_hodd,_hvalues,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_positions,prior,onlyEleven,restriction⟩ :=
    old.1.1.2 hi17 he17 he18 he19 he20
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
  obtain ⟨hwide,_hilo,_hiupper,_heupper,_eHigh⟩ := restriction rfl hi21 he21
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
  have hi20 := (run 20 (by decide) (by decide)).1
  have hib := row_bound (columnSum e L 22) (columnSum i L 23) (columnSum h L 23)
    (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24)) rows
  have hmin : 47≤L := by
    by_contra hsmall
    have widths : L=26 ∨ L=27 ∨ L=28 ∨ L=29 ∨ L=30 ∨ L=31 ∨ L=32 ∨ L=33 ∨ L=34 ∨ L=35 ∨ L=36 ∨ L=37 ∨ L=38 ∨ L=39 ∨ L=40 ∨ L=41 ∨ L=42 ∨ L=43 ∨ L=44 ∨ L=45 ∨ L=46 := by omega
    rcases widths with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
    · have hm := base.admissible_I.2.2.2.1 7 (by omega)
      have idx : L-1-7=18 := by omega
      rw [idx,hi7,hi18] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 7 (by omega)
      have idx : L-1-7=19 := by omega
      rw [idx,hi7,hi19] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 7 (by omega)
      have idx : L-1-7=20 := by omega
      rw [idx,hi7,hi20] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 7 (by omega)
      have idx : L-1-7=21 := by omega
      rw [idx,hi7,hi21] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 8 (by omega)
      have idx : L-1-8=21 := by omega
      rw [idx,hi8,hi21] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 8 (by omega)
      have idx : L-1-8=22 := by omega
      rw [idx,hi8,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 9 (by omega)
      have idx : L-1-9=22 := by omega
      rw [idx,hi9,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 12 (by omega)
      have idx : L-1-12=20 := by omega
      rw [idx,hi12,hi20] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 12 (by omega)
      have idx : L-1-12=21 := by omega
      rw [idx,hi12,hi21] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 12 (by omega)
      have idx : L-1-12=22 := by omega
      rw [idx,hi12,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 13 (by omega)
      have idx : L-1-13=22 := by omega
      rw [idx,hi13,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 16 (by omega)
      have idx : L-1-16=20 := by omega
      rw [idx,hi16,hi20] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 16 (by omega)
      have idx : L-1-16=21 := by omega
      rw [idx,hi16,hi21] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 16 (by omega)
      have idx : L-1-16=22 := by omega
      rw [idx,hi16,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 17 (by omega)
      have idx : L-1-17=22 := by omega
      rw [idx,hi17,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 18 (by omega)
      have idx : L-1-18=22 := by omega
      rw [idx,hi18,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 19 (by omega)
      have idx : L-1-19=22 := by omega
      rw [idx,hi19,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 20 (by omega)
      have idx : L-1-20=22 := by omega
      rw [idx,hi20,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 21 (by omega)
      have idx : L-1-21=22 := by omega
      rw [idx,hi21,hi22] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 21 (by omega)
      have idx : L-1-21=23 := by omega
      rw [idx,hi21] at hm
      omega
    · have hm := base.admissible_I.2.2.2.1 22 (by omega)
      have idx : L-1-22=23 := by omega
      rw [idx,hi22] at hm
      omega
  have hHb23 := (eThreeSevenFolded% port_bit) (columnSum h L) L 23 base.admissible_H
  have hGb23 := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have hFb23 := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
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
  refine ⟨hmin,?_,?_⟩
  · intro hw
    have hc : L-1-23=23 := by omega
    have hcut : L-24=23 := by omega
    have bi : DecimalDigits.carry (columnSum i L) (L-24)=1 := by rw [hcut,hIl23]
    have bh : DecimalDigits.carry (columnSum h L) (L-24)=0 := by rw [hcut,hHl23]
    have bg : DecimalDigits.carry (columnSum g L) (L-24)=0 := by rw [hcut,hGl23]
    have bf : DecimalDigits.carry (columnSum f L) (L-24)=1 := by rw [hcut,hFl23]
    have pi : columnSum i L 23 % 2=0 := by
      unfold columnSum reflected
      rw [hc]
      omega
    have ph : columnSum h L 23 % 2=0 := by
      unfold columnSum reflected
      rw [hc]
      omega
    have pg : columnSum g L 23 % 2=0 := by
      unfold columnSum reflected
      rw [hc]
      omega
    have pf : columnSum f L 23 % 2=0 := by
      unfold columnSum reflected
      rw [hc]
      omega
    have pe : columnSum e L 23 % 2=0 := by
      unfold columnSum reflected
      rw [hc]
      omega
    exact odd_center_rows (columnSum e L 22) (columnSum i L 23) (columnSum h L 23)
    (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24)) rows bi bh bg bf pi ph pg pf pe
  · intro hw
    have hcut : L-24=24 := by omega
    have bi : DecimalDigits.carry (columnSum i L) (L-24)=(columnSum i L 23+1)/10 := by
      rw [hcut]
      change (columnSum i L 23+DecimalDigits.carry (columnSum i L) 23)/10=_
      rw [hIl23]
    have bh : DecimalDigits.carry (columnSum h L) (L-24)=(columnSum h L 23+0)/10 := by
      rw [hcut]
      change (columnSum h L 23+DecimalDigits.carry (columnSum h L) 23)/10=_
      rw [hHl23]
    have bg : DecimalDigits.carry (columnSum g L) (L-24)=(columnSum g L 23+0)/10 := by
      rw [hcut]
      change (columnSum g L 23+DecimalDigits.carry (columnSum g L) 23)/10=_
      rw [hGl23]
    have bf : DecimalDigits.carry (columnSum f L) (L-24)=(columnSum f L 23+1)/10 := by
      rw [hcut]
      change (columnSum f L 23+DecimalDigits.carry (columnSum f L) 23)/10=_
      rw [hFl23]
    exact even_center_rows (columnSum e L 22) (columnSum i L 23) (columnSum h L 23)
    (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24)) rows bi (by simpa only [Nat.add_zero] using bh) (by simpa only [Nat.add_zero] using bg) bf

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleCenter
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenMiddleCenter.original_sixteen_thirteen_seven_twenty_one_five_eleven_middle_center
