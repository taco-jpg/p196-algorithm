import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeZero

/-!
The same original-time later exit23 with E23=9 has E24=0. Its exact
nongrowing successor is restricted to four complete paired row/port alternatives. The actual J growing
map removes the scalar rows with I24=2/3 in the I23=6 branch.
The entire preceding theorem and the same selected later witness are retained.
No global actual196 conclusion or new accepted-source replay is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases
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

private theorem six_exit_incoming_lower_bound
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h24S : 24<S)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=9) (hi22 : I 22=9) (hi23 : I 23=6) :
    4≤I 24 := by
  obtain ⟨hj20,hjl21⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 20 8 1 (DecimalDigits.carry j (S-19)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 hj) hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 21 1 8 (DecimalDigits.carry j (S-20)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 hj) hj20 hjl21 hi21
  obtain ⟨hj22,hjl23⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 22 8 1 (DecimalDigits.carry j (S-21)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 21 hj) hj21 hjl22 hi22
  obtain ⟨hj23,hjl24⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 23 1 5 (DecimalDigits.carry j (S-22)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 22 hj) hj22 hjl23 hi23
  have emission := (eThreeSevenFolded% growing_emission) j S 24 hj h24S (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 24 (by omega),hj23,hjl24] at emission
  have reverse := (eThreeSevenFolded% reverse_frame) j S 23 hj (by omega)
  simp only [Nat.reduceAdd] at reverse
  rw [hj23] at reverse
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    5 (DecimalDigits.carry j (S-23)) (I 24) (j 24) (DecimalDigits.carry j (S-24))
    ((eThreeSevenFolded% port_bit) j S 23 hj)
    ((eThreeSevenFolded% port_bit) j S 24 hj) reverse emission
  omega

private theorem zero_after_four
    (i h g f bi bh bg bf : Nat)
    (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 0=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=6 ∧ h=12 ∧ g=4 ∧ f=10 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=0) := by
  unfold SevenColumn.carry SevenColumn.lowDigit at *
  omega

private theorem zero_after_five
    (i h g f bi bh bg bf : Nat)
    (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : 0=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=11 ∧ h=2 ∧ g=5 ∧ f=10 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0) := by
  unfold SevenColumn.carry SevenColumn.lowDigit at *
  omega

private theorem zero_after_six_low
    (i h g f bi bh bg bf : Nat)
    (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : 0=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=2 ∧ h=4 ∧ g=9 ∧ f=9 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=1) ∨
    (i=3 ∧ h=6 ∧ g=14 ∧ f=9 ∧ bi=0 ∧ bh=1 ∧ bg=1 ∧ bf=1) ∨
    (i=4 ∧ h=9 ∧ g=9 ∧ f=9 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=1) := by
  have hfl : 9≤f := by unfold SevenColumn.carry at rf; omega
  have fl1 : SevenColumn.lowDigit f 1=f+1-10 := by
    unfold SevenColumn.lowDigit
    omega
  have hf9 : f=9 := by
    rw [fl1] at fe
    omega
  have hbf1 : bf=1 := by
    rw [hf9] at rf
    unfold SevenColumn.carry at rf
    omega
  have hgl : 9≤g := by unfold SevenColumn.carry at rg; omega
  have hgu : g+bg<20 := by unfold SevenColumn.carry at rg; omega
  have gCases : (g=9 ∧ bg=1) ∨ (g=14 ∧ bg=1) := by
    by_cases hg9 : g=9
    · left
      refine ⟨hg9,?_⟩
      rw [hg9] at rg
      unfold SevenColumn.carry at rg
      omega
    · have hg10 : 10≤g := by omega
      have gl0 : SevenColumn.lowDigit g 0=g-10 := by
        unfold SevenColumn.lowDigit
        omega
      have glb : SevenColumn.lowDigit g bg=g+bg-10 := by
        unfold SevenColumn.lowDigit
        omega
      rw [hf9,gl0,glb] at gf
      right
      constructor <;> omega
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hhb : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have il0 : SevenColumn.lowDigit i 0=i := Nat.mod_eq_of_lt (by omega)
  have ilb : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hib
  rw [il0,ilb] at ih
  have hIeq : h=2*i+bi := by omega
  by_cases hh9 : h=9
  · have hbh0 : bh=0 := by omega
    have hg9 : g=9 := by
      rw [hh9,hbh0] at hgEq
      exact hgEq
    have hbg1 : bg=1 := by
      rcases gCases with ⟨_,hb⟩ | ⟨hg14,_⟩ <;> omega
    right
    right
    refine ⟨?_,hh9,hg9,hf9,?_,hbh0,hbg1,hbf1⟩ <;> omega
  · have hh8 : h≤8 := by omega
    have hl1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt (by omega)
    have hlb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hhb
    rw [hl1,hlb] at hgEq
    rcases gCases with ⟨hg9,hbg1⟩ | ⟨hg14,hbg1⟩
    · left
      refine ⟨?_,?_,hg9,hf9,?_,?_,hbg1,hbf1⟩ <;> omega
    · right
      left
      refine ⟨?_,?_,hg14,hf9,?_,?_,hbg1,hbf1⟩ <;> omega

private theorem zero_after_six_high
    (i h g f bi bh bg bf : Nat)
    (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 0=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=15 ∧ h=11 ∧ g=4 ∧ f=10 ∧ bi=1 ∧ bh=1 ∧ bg=1 ∧ bf=0) := by
  unfold SevenColumn.carry SevenColumn.lowDigit at *
  omega

theorem original_sixteen_thirteen_seven_twenty_four_zero_cases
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
(    ((((((((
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
        (k=23 → columnSum e L 23=9 →
          columnSum e L 24=0 ∧
          ((columnSum i L 23=4 ∧ columnSum i L 24=6 ∧ columnSum h L 24=12 ∧ columnSum g L 24=4 ∧ columnSum f L 24=10 ∧ DecimalDigits.carry (columnSum i L) (L-25)=0 ∧ DecimalDigits.carry (columnSum h L) (L-25)=0 ∧ DecimalDigits.carry (columnSum g L) (L-25)=1 ∧ DecimalDigits.carry (columnSum f L) (L-25)=0) ∨
          (columnSum i L 23=5 ∧ columnSum i L 24=11 ∧ columnSum h L 24=2 ∧ columnSum g L 24=5 ∧ columnSum f L 24=10 ∧ DecimalDigits.carry (columnSum i L) (L-25)=0 ∧ DecimalDigits.carry (columnSum h L) (L-25)=0 ∧ DecimalDigits.carry (columnSum g L) (L-25)=0 ∧ DecimalDigits.carry (columnSum f L) (L-25)=0) ∨
          (columnSum i L 23=6 ∧ columnSum i L 24=4 ∧ columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧ DecimalDigits.carry (columnSum i L) (L-25)=1 ∧ DecimalDigits.carry (columnSum h L) (L-25)=0 ∧ DecimalDigits.carry (columnSum g L) (L-25)=1 ∧ DecimalDigits.carry (columnSum f L) (L-25)=1) ∨
          (columnSum i L 23=6 ∧ columnSum i L 24=15 ∧ columnSum h L 24=11 ∧ columnSum g L 24=4 ∧ columnSum f L 24=10 ∧ DecimalDigits.carry (columnSum i L) (L-25)=1 ∧ DecimalDigits.carry (columnSum h L) (L-25)=1 ∧ DecimalDigits.carry (columnSum g L) (L-25)=1 ∧ DecimalDigits.carry (columnSum f L) (L-25)=0)))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeZero.original_sixteen_thirteen_seven_twenty_three_zero
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,zero⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,?_⟩
  intro hk he23
  have he24 := zero hk he23
  refine ⟨he24,?_⟩
  subst k
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have h23L : 23<L := by omega
  have h24L : 24<L := by omega
  have incoming := ports.previous_incoming
  have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I h23L
  simp only [Nat.reduceAdd] at hIr23
  rw [hIR] at hIr23
  have hHr23 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23 base.admissible_H h23L
  simp only [Nat.reduceAdd] at hHr23
  rw [hHR] at hHr23
  have hGr23 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 23 base.admissible_G h23L
  simp only [Nat.reduceAdd] at hGr23
  rw [hGR] at hGr23
  have hFr23 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23 base.admissible_F h23L
  simp only [Nat.reduceAdd] at hFr23
  rw [hFR] at hFr23
  have hEr23 := (eThreeSevenFolded% reverse_frame) (columnSum e L) L 23 base.admissible_E h23L
  simp only [Nat.reduceAdd] at hEr23
  rw [hER,he23] at hEr23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23 base.admissible_I h23L base.mode_I
  simp only [Nat.reduceAdd] at hIH23
  rw [base.map_IH 23 h23L,hIL] at hIH23
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23 base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hHL] at hHG23
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23 base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hGL] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23 base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hFL,he23] at hFE23
  have rows23 := (sevenNineParityNext% next_nine_full_cases)
    (columnSum i L 23) (columnSum h L 23) (columnSum g L 23) (columnSum f L 23)
    (DecimalDigits.carry (columnSum i L) (L-24)) (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24)) (DecimalDigits.carry (columnSum f L) (L-24))
    (DecimalDigits.carry (columnSum e L) (L-24))
    ((eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I)
    ((eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H)
    ((eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G)
    ((eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F)
    hIr23 hHr23 hGr23 hFr23 hEr23 hIH23 hHG23 hGF23 hFE23
  rcases rows23 with rowFour | rowFive | rowSixLow | rowSixHigh | rowNine
  · obtain ⟨hi23,hh23,hg23,hf23,hIR24,hHR24,hGR24,hFR24,_hER24⟩ := rowFour
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=_
      rw [hi23,hIL]
      decide +kernel
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=0 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=_
      rw [hh23,hHL]
      decide +kernel
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=1 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=_
      rw [hg23,hGL]
      decide +kernel
    have hFl24 : DecimalDigits.carry (columnSum f L) 24=0 := by
      change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=_
      rw [hf23,hFL]
      decide +kernel
    have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
    simp only [Nat.reduceAdd] at hIr24
    rw [hIR24] at hIr24
    have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
    simp only [Nat.reduceAdd] at hHr24
    rw [hHR24] at hHr24
    have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
    simp only [Nat.reduceAdd] at hGr24
    rw [hGR24] at hGr24
    have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
    simp only [Nat.reduceAdd] at hFr24
    rw [hFR24] at hFr24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    simp only [Nat.reduceAdd] at hIH24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    simp only [Nat.reduceAdd] at hHG24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    simp only [Nat.reduceAdd] at hGF24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hFE24
    rw [base.map_FE 24 h24L,hFl24,he24] at hFE24
    have result := zero_after_four
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
      (DecimalDigits.carry (columnSum i L) (L-25)) (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25)) (DecimalDigits.carry (columnSum f L) (L-25))
      (by have hb := base.admissible_I.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_H.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_G.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_F.2.2.1 24 h24L; omega)
      ((eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I)
      ((eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H)
      ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
      ((eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F)
      hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
    exact Or.inl (⟨hi23,result⟩)
  · obtain ⟨hi23,hh23,hg23,hf23,hIR24,hHR24,hGR24,hFR24,_hER24⟩ := rowFive
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=_
      rw [hi23,hIL]
      decide +kernel
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=_
      rw [hh23,hHL]
      decide +kernel
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=_
      rw [hg23,hGL]
      decide +kernel
    have hFl24 : DecimalDigits.carry (columnSum f L) 24=0 := by
      change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=_
      rw [hf23,hFL]
      decide +kernel
    have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
    simp only [Nat.reduceAdd] at hIr24
    rw [hIR24] at hIr24
    have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
    simp only [Nat.reduceAdd] at hHr24
    rw [hHR24] at hHr24
    have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
    simp only [Nat.reduceAdd] at hGr24
    rw [hGR24] at hGr24
    have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
    simp only [Nat.reduceAdd] at hFr24
    rw [hFR24] at hFr24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    simp only [Nat.reduceAdd] at hIH24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    simp only [Nat.reduceAdd] at hHG24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    simp only [Nat.reduceAdd] at hGF24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hFE24
    rw [base.map_FE 24 h24L,hFl24,he24] at hFE24
    have result := zero_after_five
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
      (DecimalDigits.carry (columnSum i L) (L-25)) (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25)) (DecimalDigits.carry (columnSum f L) (L-25))
      (by have hb := base.admissible_I.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_H.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_G.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_F.2.2.1 24 h24L; omega)
      ((eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I)
      ((eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H)
      ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
      ((eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F)
      hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
    exact Or.inr (Or.inl (⟨hi23,result⟩))
  · obtain ⟨hi23,hh23,hg23,hf23,hIR24,hHR24,hGR24,hFR24,_hER24⟩ := rowSixLow
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=_
      rw [hi23,hIL]
      decide +kernel
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=_
      rw [hh23,hHL]
      decide +kernel
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=_
      rw [hg23,hGL]
      decide +kernel
    have hFl24 : DecimalDigits.carry (columnSum f L) 24=1 := by
      change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=_
      rw [hf23,hFL]
      decide +kernel
    have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
    simp only [Nat.reduceAdd] at hIr24
    rw [hIR24] at hIr24
    have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
    simp only [Nat.reduceAdd] at hHr24
    rw [hHR24] at hHr24
    have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
    simp only [Nat.reduceAdd] at hGr24
    rw [hGR24] at hGr24
    have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
    simp only [Nat.reduceAdd] at hFr24
    rw [hFR24] at hFr24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    simp only [Nat.reduceAdd] at hIH24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    simp only [Nat.reduceAdd] at hHG24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    simp only [Nat.reduceAdd] at hGF24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hFE24
    rw [base.map_FE 24 h24L,hFl24,he24] at hFE24
    have result := zero_after_six_low
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
      (DecimalDigits.carry (columnSum i L) (L-25)) (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25)) (DecimalDigits.carry (columnSum f L) (L-25))
      (by have hb := base.admissible_I.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_H.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_G.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_F.2.2.1 24 h24L; omega)
      ((eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I)
      ((eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H)
      ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
      ((eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F)
      hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
    have h25L : 25<L := by
      by_cases h25 : L=25
      · have hs := base.admissible_I.2.2.2.1 16 (by omega)
        have idx : L-1-16=8 := by omega
        rw [idx,hi16,hi8] at hs
        omega
      omega
    have hSL := incoming.width_ji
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
    obtain ⟨_h20S,hj19,hjl20⟩ := (sevenNineParityEntry% same_seven_incoming_eight_base)
      R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 hi17 hi18 hi19
    have bound := six_exit_incoming_lower_bound S L (columnSum j S) (columnSum i L)
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j (by omega)
      hj19 hjl20 (run 20 (by decide) (by decide)).1
      (run 21 (by decide) (by decide)).1 (run 22 (by decide) (by decide)).1 hi23
    rcases result with a | b | c
    · have bad := a.1; omega
    · have bad := b.1; omega
    · exact Or.inr (Or.inr (Or.inl (⟨hi23,c⟩)))
  · obtain ⟨hi23,hh23,hg23,hf23,hIR24,hHR24,hGR24,hFR24,_hER24⟩ := rowSixHigh
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=_
      rw [hi23,hIL]
      decide +kernel
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=_
      rw [hh23,hHL]
      decide +kernel
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=1 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=_
      rw [hg23,hGL]
      decide +kernel
    have hFl24 : DecimalDigits.carry (columnSum f L) 24=0 := by
      change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=_
      rw [hf23,hFL]
      decide +kernel
    have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
    simp only [Nat.reduceAdd] at hIr24
    rw [hIR24] at hIr24
    have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
    simp only [Nat.reduceAdd] at hHr24
    rw [hHR24] at hHr24
    have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
    simp only [Nat.reduceAdd] at hGr24
    rw [hGR24] at hGr24
    have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
    simp only [Nat.reduceAdd] at hFr24
    rw [hFR24] at hFr24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    simp only [Nat.reduceAdd] at hIH24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    simp only [Nat.reduceAdd] at hHG24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    simp only [Nat.reduceAdd] at hGF24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    have hFE24 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 24 base.admissible_F h24L base.mode_F
    simp only [Nat.reduceAdd] at hFE24
    rw [base.map_FE 24 h24L,hFl24,he24] at hFE24
    have result := zero_after_six_high
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
      (DecimalDigits.carry (columnSum i L) (L-25)) (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25)) (DecimalDigits.carry (columnSum f L) (L-25))
      (by have hb := base.admissible_I.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_H.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_G.2.2.1 24 h24L; omega)
      (by have hb := base.admissible_F.2.2.1 24 h24L; omega)
      ((eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I)
      ((eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H)
      ((eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G)
      ((eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F)
      hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hFE24
    exact Or.inr (Or.inr (Or.inr (⟨hi23,result⟩)))
  · have hi23 := rowNine.1
    rcases hvalues with h4 | h5 | h6 <;> omega

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyFourZeroCases.original_sixteen_thirteen_seven_twenty_four_zero_cases
