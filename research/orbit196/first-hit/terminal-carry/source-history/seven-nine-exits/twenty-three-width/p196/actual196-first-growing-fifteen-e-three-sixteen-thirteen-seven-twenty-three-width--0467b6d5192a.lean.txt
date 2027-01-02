import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeZero

/-! The SAME later k=23 and positive-nine E23 branch forces width at least 49.
Every original history and selected witness is retained. No new carry or
checker definition is used. For widths 25..46 an actual reflected I-pair
has unequal required values; widths 47 and 48 contradict E24=0 by reflection.
No conclusion is claimed for the other later exit or for E23≠9. -/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeWidth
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
open Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation

private theorem reflected_width_lower
    (L : Nat) (I E : Nat → Nat)
    (hsI : ∀ m, m<L → I m=I (L-1-m))
    (hsE : ∀ m, m<L → E m=E (L-1-m))
    (hL : 24<L)
    (hi7 : I 7=11) (hi8 : I 8=8) (hi9 : I 9=7)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=7) (hi18 : I 18=7) (hi19 : I 19=13)
    (hi20 : I 20=9) (hi21 : I 21=9) (hi22 : I 22=9)
    (hi23 : I 23=4 ∨ I 23=5 ∨ I 23=6)
    (he22 : E 22=9) (he23 : E 23=9) (he24 : E 24=0) : 49≤L := by
  by_contra hlarge
  have widths : L=25 ∨ L=26 ∨ L=27 ∨ L=28 ∨ L=29 ∨ L=30 ∨ L=31 ∨ L=32 ∨ L=33 ∨ L=34 ∨ L=35 ∨ L=36 ∨ L=37 ∨ L=38 ∨ L=39 ∨ L=40 ∨ L=41 ∨ L=42 ∨ L=43 ∨ L=44 ∨ L=45 ∨ L=46 ∨ L=47 ∨ L=48 := by omega
  rcases widths with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=17 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=18 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=19 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=20 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=21 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=22 by omega] at hs
    omega
  · have hs := hsI 7 (by omega)
    rw [show L-1-7=23 by omega] at hs
    omega
  · have hs := hsI 8 (by omega)
    rw [show L-1-8=23 by omega] at hs
    omega
  · have hs := hsI 9 (by omega)
    rw [show L-1-9=23 by omega] at hs
    omega
  · have hs := hsI 12 (by omega)
    rw [show L-1-12=21 by omega] at hs
    omega
  · have hs := hsI 12 (by omega)
    rw [show L-1-12=22 by omega] at hs
    omega
  · have hs := hsI 12 (by omega)
    rw [show L-1-12=23 by omega] at hs
    omega
  · have hs := hsI 13 (by omega)
    rw [show L-1-13=23 by omega] at hs
    omega
  · have hs := hsI 16 (by omega)
    rw [show L-1-16=21 by omega] at hs
    omega
  · have hs := hsI 16 (by omega)
    rw [show L-1-16=22 by omega] at hs
    omega
  · have hs := hsI 16 (by omega)
    rw [show L-1-16=23 by omega] at hs
    omega
  · have hs := hsI 17 (by omega)
    rw [show L-1-17=23 by omega] at hs
    omega
  · have hs := hsI 18 (by omega)
    rw [show L-1-18=23 by omega] at hs
    omega
  · have hs := hsI 19 (by omega)
    rw [show L-1-19=23 by omega] at hs
    omega
  · have hs := hsI 20 (by omega)
    rw [show L-1-20=23 by omega] at hs
    omega
  · have hs := hsI 21 (by omega)
    rw [show L-1-21=23 by omega] at hs
    omega
  · have hs := hsI 22 (by omega)
    rw [show L-1-22=23 by omega] at hs
    omega
  · have hs := hsE 22 (by omega)
    rw [show L-1-22=24 by omega] at hs
    omega
  · have hs := hsE 23 (by omega)
    rw [show L-1-23=24 by omega] at hs
    omega

theorem original_sixteen_thirteen_seven_twenty_three_width
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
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
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0 ∧ 49≤L)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeZero.original_sixteen_thirteen_seven_twenty_three_zero
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,hzero⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,?_⟩
  intro hk he23
  have he24 := hzero hk he23
  refine ⟨he24,?_⟩
  have cont := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.actual_sixteen_thirteen_seven_nine_continuation
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  obtain ⟨hi18,_pH,_pG,_pF,_pE,tail18⟩ := cont.2 hi17 he17
  obtain ⟨_hH18,_hG18,_hF18,_rI,_rH,_rG,_rF,_rE,hi19⟩ := tail18 he18
  have hi20 := (run 20 (by decide) (by omega)).1
  have hi21 := (run 21 (by decide) (by omega)).1
  have hi22 := (run 22 (by decide) (by omega)).1
  have he22 := (run 22 (by decide) (by omega)).2.2.2.2
  have hi23 : columnSum i L 23=4 ∨ columnSum i L 23=5 ∨ columnSum i L 23=6 := by
    simpa only [hk] using hvalues
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  exact reflected_width_lower L (columnSum i L) (columnSum e L)
    base.admissible_I.2.2.2.1 base.admissible_E.2.2.2.1
    (by omega) hi7 hi8 hi9 hi12 hi13 hi16 hi17 hi18 hi19
    hi20 hi21 hi22 hi23 he22 he23 he24

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeWidth

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeWidth.original_sixteen_thirteen_seven_twenty_three_width
