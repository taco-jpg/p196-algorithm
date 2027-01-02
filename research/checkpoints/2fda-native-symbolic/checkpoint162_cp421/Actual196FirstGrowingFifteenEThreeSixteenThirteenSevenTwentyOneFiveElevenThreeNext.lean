import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenExitChoices

/-!
The original later-k21/I21five/E21nine branch retains its complete parent result.
If E22=3, the exact next row has I/H/G23=9/9/18,F23=16+bG24,
and E23=13+2*bG24+bF24. The same reverse I/H ports at24 are zero,
forcing the next original I24 to be at most4 or exactly9.
All33 original public premises and the same selected witness are retained.
This Lean draft requires independent source/API review and original native validation.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeNext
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

private theorem three_ports (a b c d : Nat)
    (hd : d<2) (hweight : 3=8*a+4*b+2*c+d) :
    a=0 ∧ b=0 ∧ c=1 ∧ d=1 := by
  omega

private theorem three_exit_row (h g f E bi bh bg bf : Nat)
    (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry 9 bi=0)
    (rh : SevenColumn.carry h bh=0)
    (ih : h=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : E=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    bi=0 ∧ bh=0 ∧ h=9 ∧ g=18 ∧ f=16+bg ∧ E=13+2*bg+bf := by
  have hbi0 : bi=0 := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : h=9 := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hbh0 : bh=0 := by
    unfold SevenColumn.carry at rh
    omega
  have hg18 : g=18 := by
    unfold SevenColumn.lowDigit at hg
    omega
  have hf : f=16+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hE : E=13+2*bg+bf := by
    unfold SevenColumn.lowDigit at fe
    omega
  exact ⟨hbi0,hbh0,hh9,hg18,hf,hE⟩

private theorem after_two_nines (q h bq bh : Nat)
    (hbq : bq<2)
    (rq : SevenColumn.carry q bq=0)
    (rh : SevenColumn.carry h bh=0)
    (qh : h=SevenColumn.lowDigit q 1+SevenColumn.lowDigit q bq) :
    q≤4 ∨ q=9 := by
  have hq9 : q≤9 := by
    unfold SevenColumn.carry at rq
    omega
  have hh9 : h≤9 := by
    unfold SevenColumn.carry at rh
    omega
  by_cases heq : q=9
  · exact Or.inr heq
  · have hq8 : q≤8 := by omega
    have hform : h=2*q+1+bq := by
      unfold SevenColumn.lowDigit at qh
      omega
    exact Or.inl (by omega)

theorem original_sixteen_thirteen_seven_twenty_one_five_eleven_three_next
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
      columnSum i L 21=5 → columnSum e L 21=9 → columnSum e L 22=3 →
      columnSum i L 23=9 ∧ columnSum h L 23=9 ∧ columnSum g L 23=18 ∧
      columnSum f L 23=16+DecimalDigits.carry (columnSum g L) (L-24) ∧
      columnSum e L 23=13+2*DecimalDigits.carry (columnSum g L) (L-24)+
        DecimalDigits.carry (columnSum f L) (L-24) ∧
      13≤columnSum e L 23 ∧ columnSum e L 23≤16 ∧
      DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
      (columnSum i L 24≤4 ∨ columnSum i L 24=9)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenExitChoices.original_sixteen_thirteen_seven_twenty_one_five_eleven_exit_choices
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21 he21 he22three
  have hi23 := (old.2 hi17 he17 he18 he19 he20 hi21 he21).2.1 he22three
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
  obtain ⟨hwide,_hilo,_hiupper,_heupper,_eHigh⟩ := restriction rfl hi21 he21
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hIl22 := DecimalDigits.carry_bounded (columnSum i L) L base.admissible_I.2.2.1 22 (by omega)
  have hHl22 := DecimalDigits.carry_bounded (columnSum h L) L base.admissible_H.2.2.1 22 (by omega)
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hGl22 := DecimalDigits.carry_bounded (columnSum g L) L base.admissible_G.2.2.1 22 (by omega)
  have hFb23 := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have weight3 : 3=8*DecimalDigits.carry (columnSum i L) (L-23)+
      4*DecimalDigits.carry (columnSum h L) (L-23)+
      2*DecimalDigits.carry (columnSum g L) (L-23)+
      DecimalDigits.carry (columnSum f L) (L-23) := by
    simpa only [he22three] using he22
  obtain ⟨hIr0,hHr0,hGr1,_hFr1⟩ := three_ports
    (DecimalDigits.carry (columnSum i L) (L-23))
    (DecimalDigits.carry (columnSum h L) (L-23))
    (DecimalDigits.carry (columnSum g L) (L-23))
    (DecimalDigits.carry (columnSum f L) (L-23))
    hFb23 weight3
  have hf22t : columnSum f L 22=12 := by
    rw [hIr0,hHr0,hGr1] at hf22
    omega
  have hFl22 := DecimalDigits.carry_bounded (columnSum f L) L base.admissible_F.2.2.1 22 (by omega)
  have hFl23 : DecimalDigits.carry (columnSum f L) 23=1 := by
    change (columnSum f L 22+DecimalDigits.carry (columnSum f L) 22)/10=1
    rw [hf22t]
    omega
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
  have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I (by omega)
  have hHr23 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23 base.admissible_H (by omega)
  simp only [Nat.reduceAdd] at hIr23 hHr23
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
  obtain ⟨hIr24zero,hHr24zero,hh23,hg23,hf23,he23⟩ := three_exit_row
    (columnSum h L 23) (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    hGb24 hFb24
    (by simpa only [hi23,hIr0] using hIr23)
    (by simpa only [hHr0] using hHr23)
    (by simpa only [hi23] using hIH23)
    hHG23 hGF23 hFE23
  have hIl24 : DecimalDigits.carry (columnSum i L) 24=1 := by
    change (columnSum i L 23+DecimalDigits.carry (columnSum i L) 23)/10=1
    rw [hi23,hIl23]
    decide
  have hIb25 := (eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I
  have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I (by omega)
  have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H (by omega)
  simp only [Nat.reduceAdd] at hIr24 hHr24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I (by omega) base.mode_I
  simp only [Nat.reduceAdd] at hIH24
  rw [base.map_IH 24 (by omega),hIl24] at hIH24
  have next := after_two_nines (columnSum i L 24) (columnSum h L 24)
    (DecimalDigits.carry (columnSum i L) (L-25))
    (DecimalDigits.carry (columnSum h L) (L-25))
    hIb25 (by simpa only [hIr24zero] using hIr24)
    (by simpa only [hHr24zero] using hHr24) hIH24
  exact ⟨hi23,hh23,hg23,hf23,he23,by omega,by omega,hIr24zero,hHr24zero,next⟩


#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeNext.original_sixteen_thirteen_seven_twenty_one_five_eleven_three_next

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeNext
