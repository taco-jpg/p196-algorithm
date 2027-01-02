import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveTwoExclusion
import P196.Actual196OriginalTwentyThreeTenThreeBufferObstruction

/-!
Refine only the SAME selected later k23/I23five/I24nine branch.
The complete f951 result and the complete chosen-k tuple remain first.
The local equations retain the genuine H24/G24/F24 source-nine row.
The original-time ten/three callback excludes E23one/E24zero, leaving
E23zero/E24nine and the four exact outgoing reverse ports.
All other I24 branches, I23six, k21 and the global question remain open.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNineRefinement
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

private theorem five_low_exit_ports
    (g f e b c d : Nat)
    (hb : b<2) (hc : c<2) (hd : d<2) (he : e≤1)
    (hg : g=SevenColumn.lowDigit 12 0+SevenColumn.lowDigit 12 b)
    (hf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (hfe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d) :
    g=4 ∧ f=10 ∧ b=0 ∧ c=1 ∧ d=e := by
  have hb01 : b=0 ∨ b=1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  have hd01 : d=0 ∨ d=1 := by omega
  rcases hb01 with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hg <;>
    subst g <;>
    rcases hc01 with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hf <;>
    subst f <;>
    rcases hd01 with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hfe <;>
    omega

private theorem five_nine_next_scalar
    (h g f e eps a b c d : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (ri : SevenColumn.carry 9 a=1)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=1)
    (rf : SevenColumn.carry f d=eps)
    (ih : h=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 9 a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    h=9 ∧ g=9 ∧ f=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧ d=eps ∧
    (eps=0 → e=9) ∧ (eps=1 → e=0) := by
  have ha1 : a=1 := by
    have ha01 : a=0 ∨ a=1 := by omega
    rcases ha01 with h0 | h1
    · rw [h0] at ri
      simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at ri <;> omega
    · exact h1
  subst a
  have hh9 : h=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
  subst h
  have hb0 : b=0 := by
    have hb01 : b=0 ∨ b=1 := by omega
    rcases hb01 with h0 | h1
    · exact h0
    · rw [h1] at rh
      simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at rh <;> omega
  subst b
  have hg9 : g=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  subst g
  have hc1 : c=1 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with h0 | h1
    · rw [h0] at rg
      simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at rg <;> omega
    · exact h1
  subst c
  have hf9 : f=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using gf
  subst f
  have hde : d=eps := by
    have hd01 : d=0 ∨ d=1 := by omega
    rcases hd01 with h0 | h1
    · rw [h0] at rf
      simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at rf <;> omega
    · rw [h1] at rf
      simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at rf <;> omega
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hde,?_,?_⟩
  · intro he0
    have hd0 : d=0 := by omega
    rw [hd0] at fe
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using fe
  · intro he1
    have hd1 : d=1 := by omega
    rw [hd1] at fe
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using fe

theorem original_sixteen_thirteen_seven_twenty_three_five_nine_refinement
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
((((((    ((((((((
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
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)))) ∧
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
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0))) ∧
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
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1))) ∧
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
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveTwoExclusion.original_sixteen_thirteen_seven_twenty_three_five_two_exclusion
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,nextFive,nextTwo,upper⟩ := old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,nextFive,nextTwo,upper,?_⟩
  intro hk hi23 hi24
  subst k
  have he23upper : columnSum e L 23≤1 := upper rfl hi23
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have h23L : 23<L := by omega
  have h24L : 24<L := by omega
  have rowFive :
      columnSum h L 23=12 ∧
      (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
      10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
      columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 := by
    rcases shape rfl with five | six
    · exact five.2
    · have h6 := six.1
      omega
  obtain ⟨hh23,_hg23,_hflo,_hfhi,_hehi,hIR24⟩ := rowFive
  have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have hHG23 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum h L) L 23 base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hHL,hh23] at hHG23
  have hGF23 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum g L) L 23 base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hGL] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum f L) L 23 base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hFL] at hFE23
  obtain ⟨hg23,hf23,hHR24,hGR24,hFR24⟩ := five_low_exit_ports
    (columnSum g L 23) (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    hHb24 hGb24 hFb24 he23upper hHG23 hGF23 hFE23
  have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
    change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=0
    simpa only [hi23,hIL] using (show SevenColumn.carry 5 1=0 from rfl)
  have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
    change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=1
    simpa only [hh23,hHL] using (show SevenColumn.carry 12 0=1 from rfl)
  have hGl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
    change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=0
    simpa only [hg23,hGL] using (show SevenColumn.carry 4 1=0 from rfl)
  have hFl24 : DecimalDigits.carry (columnSum f L) 24=1 := by
    change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=1
    simpa only [hf23,hFL] using (show SevenColumn.carry 10 0=1 from rfl)
  have hIb25 := (eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I
  have hHb25 := (eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H
  have hGb25 := (eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G
  have hFb25 := (eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F
  have hIr24 := (eThreeSevenFolded% reverse_frame)
    (columnSum i L) L 24 base.admissible_I h24L
  simp only [Nat.reduceAdd] at hIr24
  rw [hi24,hIR24] at hIr24
  have hHr24 := (eThreeSevenFolded% reverse_frame)
    (columnSum h L) L 24 base.admissible_H h24L
  simp only [Nat.reduceAdd] at hHr24
  rw [hHR24] at hHr24
  have hGr24 := (eThreeSevenFolded% reverse_frame)
    (columnSum g L) L 24 base.admissible_G h24L
  simp only [Nat.reduceAdd] at hGr24
  rw [hGR24] at hGr24
  have hFr24 := (eThreeSevenFolded% reverse_frame)
    (columnSum f L) L 24 base.admissible_F h24L
  simp only [Nat.reduceAdd] at hFr24
  rw [hFR24] at hFr24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum i L) L 24 base.admissible_I h24L base.mode_I
  simp only [Nat.reduceAdd] at hIH24
  rw [base.map_IH 24 h24L,hIl24,hi24] at hIH24
  have hHG24 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum h L) L 24 base.admissible_H h24L base.mode_H
  simp only [Nat.reduceAdd] at hHG24
  rw [base.map_HG 24 h24L,hHl24] at hHG24
  have hGF24 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum g L) L 24 base.admissible_G h24L base.mode_G
  simp only [Nat.reduceAdd] at hGF24
  rw [base.map_GF 24 h24L,hGl24] at hGF24
  have hFE24 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum f L) L 24 base.admissible_F h24L base.mode_F
  simp only [Nat.reduceAdd] at hFE24
  rw [base.map_FE 24 h24L,hFl24] at hFE24
  obtain ⟨hh24,hg24,hf24,hIR25,hHR25,hGR25,hFR25,he24nine,he24zero⟩ :=
    five_nine_next_scalar
      (columnSum h L 24) (columnSum g L 24) (columnSum f L 24) (columnSum e L 24)
      (columnSum e L 23)
      (DecimalDigits.carry (columnSum i L) (L-25))
      (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25))
      (DecimalDigits.carry (columnSum f L) (L-25))
      hIb25 hHb25 hGb25 hFb25 hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
  have he23zero : columnSum e L 23=0 := by
    by_cases h0 : columnSum e L 23=0
    · exact h0
    have he23one : columnSum e L 23=1 := by omega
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
    exact False.elim
      (Actual196OriginalTwentyThreeTenThreeBufferObstruction.original_twenty_three_five_one_zero_buffer_impossible
        tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
        segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 h24L interval hER he23one (he24zero he23one))
  exact ⟨he23zero,he24nine he23zero,hh24,hg24,hf24,hIR25,hHR25,hGR25,
    hFR25.trans he23zero⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNineRefinement

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNineRefinement.original_sixteen_thirteen_seven_twenty_three_five_nine_refinement
