import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeNext

/-!
Refine the SAME original later-k21/I21five/E21nine/E22three branch.
The exact row24 reverse carries and nongrowing emissions force:
E23<=14 implies I24<=1; E23=15 implies1<=I24<=3;
E23=16 implies I24=3 or4 or9.
The complete parent result and all33 original premises remain unchanged.
Complete Lean draft; independent review and original native gates remain pending.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeRow24Refinement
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

private theorem row24_weight_restrictions
    (i h g f bi bh bg bf u v : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=u)
    (rf : SevenColumn.carry f bf=v)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg) :
    (u=0 → i≤1) ∧
    (u=1 → v=0 → 1≤i ∧ i≤3) ∧
    (u=1 → v=1 → i=3 ∨ i=4 ∨ i=9) := by
  have hi9 : i≤9 := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : h≤9 := by
    unfold SevenColumn.carry at rh
    omega
  by_cases high : i=4 ∨ i=9
  · have hh : h=9 := by
      rcases high with hi4 | hi9eq
      · rw [hi4] at ih
        unfold SevenColumn.lowDigit at ih
        omega
      · have hz : bi=0 := by
          rw [hi9eq] at ri
          unfold SevenColumn.carry at ri
          omega
        rw [hi9eq,hz] at ih
        exact ih
    have hbh0 : bh=0 := by
      rw [hh] at rh
      unfold SevenColumn.carry at rh
      omega
    have hgg : g=18 := by
      rw [hh,hbh0] at hg
      exact hg
    have hu : u=1 := by
      rw [hgg] at rg
      unfold SevenColumn.carry at rg
      omega
    have hff : f=17+bg := by
      rw [hgg] at gf
      unfold SevenColumn.lowDigit at gf
      omega
    have hv : v=1 := by
      unfold SevenColumn.carry at rf
      omega
    exact ⟨by omega,by omega,by
      intro _hu _hv
      exact Or.inr high⟩
  · have hi8 : i≤8 := by omega
    have hh : h=2*i+1+bi := by
      unfold SevenColumn.lowDigit at ih
      omega
    have hi3 : i≤3 := by omega
    have hh8 : h≤8 := by omega
    have hgg : g=4*i+2+2*bi+bh := by
      unfold SevenColumn.lowDigit at hg
      omega
    refine ⟨?_,?_,?_⟩
    · intro hu
      unfold SevenColumn.carry at rg
      omega
    · intro hu _hv
      have hi1 : 1≤i := by
        unfold SevenColumn.carry at rg
        omega
      exact ⟨hi1,hi3⟩
    · intro hu hv
      have hgcarry : 10≤g+bg := by
        unfold SevenColumn.carry at rg
        omega
      have hgnine : g≠9 := by
        intro heq
        have hb1 : bg=1 := by omega
        have hf0 : f=0 := by
          rw [heq,hb1] at gf
          exact gf
        rw [hf0] at rf
        unfold SevenColumn.carry at rf
        omega
      have hg10 : 10≤g := by omega
      have hg17 : g≤17 := by omega
      have hff : f+20=2*g+1+bg := by
        unfold SevenColumn.lowDigit at gf
        omega
      have hflow : 10≤f+bf := by
        unfold SevenColumn.carry at rf
        omega
      exact Or.inl (by omega)

theorem original_sixteen_thirteen_seven_twenty_one_five_eleven_three_row24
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
      columnSum i L 21=5 → columnSum e L 21=9 → columnSum e L 22=3 →
      columnSum i L 23=9 ∧ columnSum h L 23=9 ∧ columnSum g L 23=18 ∧
      columnSum f L 23=16+DecimalDigits.carry (columnSum g L) (L-24) ∧
      columnSum e L 23=13+2*DecimalDigits.carry (columnSum g L) (L-24)+
        DecimalDigits.carry (columnSum f L) (L-24) ∧
      13≤columnSum e L 23 ∧ columnSum e L 23≤16 ∧
      DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
      (columnSum i L 24≤4 ∨ columnSum i L 24=9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=5 → columnSum e L 21=9 → columnSum e L 22=3 →
      (columnSum e L 23≤14 → columnSum i L 24≤1) ∧
      (columnSum e L 23=15 → 1≤columnSum i L 24 ∧ columnSum i L 24≤3) ∧
      (columnSum e L 23=16 → columnSum i L 24=3 ∨ columnSum i L 24=4 ∨ columnSum i L 24=9)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeNext.original_sixteen_thirteen_seven_twenty_one_five_eleven_three_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21 he21 he22three
  obtain ⟨hi23,hh23,hg23,_hf23,he23,_heLower,_heUpper,hIR24,hHR24,_oldNext⟩ :=
    old.2 hi17 he17 he18 he19 he20 hi21 he21 he22three
  have priorOld := old.1.1
  obtain ⟨k,hk21,_hkL,_hodd,_hvalues,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_positions,prior,onlyEleven,restriction⟩ :=
    priorOld.2 hi17 he17 he18 he19 he20
  have hk : k=21 := by
    by_cases heq : k=21
    · exact heq
    · have hnine := (run 21 (by decide) (by omega)).1
      omega
  subst k
  have hi22 := onlyEleven rfl hi21 he21
  obtain ⟨hh22,_hg22,_hf22,_he22,_high⟩ := (prior rfl hi21 he21).2.2 hi22
  obtain ⟨hwide,_hilo,_hiupper,_heupper,_eHigh⟩ := restriction rfl hi21 he21
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,_remaining⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hIl22 := DecimalDigits.carry_bounded (columnSum i L) L base.admissible_I.2.2.1 22 (by omega)
  have hHl22 := DecimalDigits.carry_bounded (columnSum h L) L base.admissible_H.2.2.1 22 (by omega)
  have hGl23 := DecimalDigits.carry_bounded (columnSum g L) L base.admissible_G.2.2.1 23 (by omega)
  have hIb23 := (eThreeSevenFolded% port_bit) (columnSum i L) L 23 base.admissible_I
  have hIl23 : DecimalDigits.carry (columnSum i L) 23=1 := by
    change (columnSum i L 22+DecimalDigits.carry (columnSum i L) 22)/10=1
    rw [hi22]
    omega
  have hHl23 : DecimalDigits.carry (columnSum h L) 23=0 := by
    change (columnSum h L 22+DecimalDigits.carry (columnSum h L) 22)/10=0
    omega
  have hIl24 : DecimalDigits.carry (columnSum i L) 24=1 := by
    change (columnSum i L 23+DecimalDigits.carry (columnSum i L) 23)/10=1
    rw [hi23,hIl23]
  have hHl24 : DecimalDigits.carry (columnSum h L) 24=0 := by
    change (columnSum h L 23+DecimalDigits.carry (columnSum h L) 23)/10=0
    rw [hh23,hHl23]
  have hGl24 : DecimalDigits.carry (columnSum g L) 24=1 := by
    change (columnSum g L 23+DecimalDigits.carry (columnSum g L) 23)/10=1
    rw [hg23]
    omega
  have hIb25 := (eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I
  have hHb25 := (eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H
  have hGb25 := (eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G
  have hFb25 := (eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I (by omega)
  have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H (by omega)
  have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G (by omega)
  have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hIr24 hHr24 hGr24 hFr24
  rw [hIR24] at hIr24
  rw [hHR24] at hHr24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I (by omega) base.mode_I
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H (by omega) base.mode_H
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24
  rw [base.map_IH 24 (by omega),hIl24] at hIH24
  rw [base.map_HG 24 (by omega),hHl24] at hHG24
  rw [base.map_GF 24 (by omega),hGl24] at hGF24
  have next := row24_weight_restrictions
    (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
    (DecimalDigits.carry (columnSum i L) (L-25))
    (DecimalDigits.carry (columnSum h L) (L-25))
    (DecimalDigits.carry (columnSum g L) (L-25))
    (DecimalDigits.carry (columnSum f L) (L-25))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    hIb25 hHb25 hGb25 hFb25 hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24
  refine ⟨?_,?_,?_⟩
  · intro he
    exact next.1 (by omega)
  · intro he
    exact next.2.1 (by omega) (by omega)
  · intro he
    exact next.2.2 (by omega) (by omega)

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeRow24Refinement.original_sixteen_thirteen_seven_twenty_one_five_eleven_three_row24

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeRow24Refinement
