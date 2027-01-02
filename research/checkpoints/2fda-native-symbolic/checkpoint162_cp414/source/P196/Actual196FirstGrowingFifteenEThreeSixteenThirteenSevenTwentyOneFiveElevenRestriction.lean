import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveTenExclusion
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction

/-!
Retain the complete five-ten exclusion result and the SAME selected later k.
For k21/I21five/E21nine the remaining I22eleven predecessor forces width>25
and6<=I23<=17. The existing original-time nine-through22 contradiction
excludes E22nine, leaving E22<=8. If E22eight, its exact binary carry row
forces I23nine or ten and E23positive. No new history premise is introduced.
The FourSix buffer proof retains its original author and proof credit.
This source is a new uncompiled Lean draft; original native gates remain.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenRestriction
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

macro "fiveElevenNineBuffer%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction ++ n.getId)))

private theorem five_eleven_incoming_bounds
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h22L : 22<L)
    (hj0 : j 0=10) (hj1 : j 1=2)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=5) (hi22 : I 22=11) :
    25<L ∧ 6≤I 23 ∧ I 23≤17 := by
  obtain ⟨hj20,hjl21⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 20 8 1 (DecimalDigits.carry j (S-19)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 hj) hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 21 1 4 (DecimalDigits.carry j (S-20)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 hj) hj20 hjl21 hi21
  have h22S : 22<S := by
    by_cases hS : S=22
    · have reflected := hj.2.2.2.1 21 (by omega)
      simp only [hS,Nat.reduceSub] at reflected
      omega
    · omega
  obtain ⟨hj22,hjl23⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 22 4 7 (DecimalDigits.carry j (S-21)) j I
    hj hSL hmap hmode (by decide) h22S
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 21 hj) hj21 hjl22 hi22
  have hp := (eThreeSevenFolded% port_bit) j S 22 hj
  have hz := (eThreeSevenFolded% port_bit) j S 23 hj
  have mirror := hj.2.2.2.1 22 h22S
  have hne23 : S≠23 := by
    intro hs
    have hm := mirror
    simp only [hs,Nat.reduceSub] at hm
    omega
  have hne24 : S≠24 := by
    intro hs
    have hm := mirror
    simp only [hs,Nat.reduceSub] at hm
    omega
  have h24S : 24<S := by omega
  have emission := (eThreeSevenFolded% growing_emission) j S 23 hj (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 23 (by omega),hj22,hjl23] at emission
  have reverse := (eThreeSevenFolded% reverse_frame) j S 22 hj h22S
  simp only [Nat.reduceAdd] at reverse
  rw [hj22] at reverse
  have bound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    7 (DecimalDigits.carry j (S-22)) (I 23) (j 23) (DecimalDigits.carry j (S-23))
    hp hz reverse emission
  exact ⟨by omega,by omega,bound.2⟩

private theorem five_eleven_eight_next_rows
    (i h g f e bi bh bg bf : Nat)
    (hi : i≤17)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=9 ∨ i=10) ∧ 1≤e := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : h≤9 := by
    unfold SevenColumn.carry at rh
    omega
  have hg9 : g≤9 := by
    unfold SevenColumn.carry at rg
    omega
  have hf9 : f≤9 := by
    unfold SevenColumn.carry at rf
    omega
  have hhb : h+bh<10 := by
    unfold SevenColumn.carry at rh
    omega
  have hgb : g+bg<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hfb : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  have hhEq : h+20=2*i+1+bi := by
    unfold SevenColumn.lowDigit at ih
    have hib : 10≤i+bi := by
      unfold SevenColumn.carry at ri
      omega
    omega
  have hgEq : g=2*h+bh := by
    have h0 : SevenColumn.lowDigit h 0=h := Nat.mod_eq_of_lt (by omega)
    have hb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hhb
    rw [h0,hb] at hg
    omega
  have hfEq : f=2*g+bg := by
    have g0 : SevenColumn.lowDigit g 0=g := Nat.mod_eq_of_lt (by omega)
    have gb : SevenColumn.lowDigit g bg=g+bg := Nat.mod_eq_of_lt hgb
    rw [g0,gb] at gf
    omega
  have choices : i=9 ∨ i=10 := by omega
  refine ⟨choices,?_⟩
  by_cases hfIsNine : f=9
  · have hbf0 : bf=0 := by omega
    have he9 : e=9 := by
      simpa only [hfIsNine,hbf0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using fe
    omega
  · have f1 : SevenColumn.lowDigit f 1=f+1 := Nat.mod_eq_of_lt (by omega)
    have fb : SevenColumn.lowDigit f bf=f+bf := Nat.mod_eq_of_lt hfb
    rw [f1,fb] at fe
    omega

theorem original_sixteen_thirteen_seven_twenty_one_five_eleven_restriction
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
(((    (((((((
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
            1≤columnSum e L 23))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveTenExclusion.original_sixteen_thirteen_seven_twenty_one_five_ten_exclusion
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,onlyEleven⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,onlyEleven,?_⟩
  intro hk hi21 he21
  subst k
  have hi22 := onlyEleven rfl hi21 he21
  have choices := prior rfl hi21 he21
  have historyKept := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have incoming := ports.previous_incoming
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have rows :=
    (Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases.refine_sixteen_thirteen_seven_nine_next_cases
      R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2
      hi17 he17 he18 he19 he20
  have rowFive :
      columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧
      DecimalDigits.carry (columnSum i L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-22)=0 := by
    rcases rows.2 he21 with four | five | sixA | sixB | nine
    · have h4 := four.1
      omega
    · exact five.2
    · have h6 := sixA.1
      omega
    · have h6 := sixB.1
      omega
    · have h9 := nine.1
      omega
  obtain ⟨hh21,hg21,hf21,hIR22,hHR22,hGR22,hFR22,hER22⟩ := rowFive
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
  have hj0 : columnSum j S 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have h22L : 22<L := by omega
  have hj1 : columnSum j S 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) incoming.original_j_prefix
  obtain ⟨hwide,hlo,hupper⟩ := five_eleven_incoming_bounds S L (columnSum j S) (columnSum i L)
    incoming.j_admissible incoming.width_ji incoming.map_ji incoming.grow_j h22L hj0 hj1
    hj19 hjl20 (run 20 (by decide) (by decide)).1 hi21 hi22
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
  have hreverse := (eThreeSevenFolded% reverse_frame)
    (columnSum e L) L 22 base.admissible_E (by omega)
  simp only [Nat.reduceAdd,hER22] at hreverse
  have hEbound : columnSum e L 22≤9 := by
    have hquot := hreverse
    simp only [SevenColumn.carry] at hquot
    omega
  have hEnine : columnSum e L 22≠9 := by
    intro he22
    have hER23 : DecimalDigits.carry (columnSum e L) (L-23)=0 := by
      have hquot := hreverse
      simp only [he22,SevenColumn.carry] at hquot
      omega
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
      by_cases h20 : m=20
      · simpa only [h20] using he20
      by_cases h21 : m=21
      · simpa only [h21] using he21
      have h22 : m=22 := by omega
      simpa only [h22] using he22
    exact (fiveElevenNineBuffer% original_nine_through_twenty_two_impossible)
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 historyKept hi7 hi8 hi9 hi12 hi13 (by omega) interval hER23
  refine ⟨hwide,hlo,hupper,by omega,?_⟩
  intro he22
  obtain ⟨hhEq,hgEq,hfEq,heEq,high⟩ := choices.2.2 hi22
  have hIb23 := (eThreeSevenFolded% port_bit) (columnSum i L) L 23 base.admissible_I
  have hHb23 := (eThreeSevenFolded% port_bit) (columnSum h L) L 23 base.admissible_H
  have hGb23 := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have hFb23 := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  have hIR23 : DecimalDigits.carry (columnSum i L) (L-23)=1 := by omega
  obtain ⟨hHR23,hGR23,hf22,hEeq⟩ := high hIR23
  have hFR23 : DecimalDigits.carry (columnSum f L) (L-23)=0 := by omega
  have hh22 : columnSum h L 22=3 := by omega
  have hg22 : columnSum g L 22=7 := by omega
  have hIl22 : DecimalDigits.carry (columnSum i L) 22=0 := by
    change SevenColumn.carry (columnSum i L 21) (DecimalDigits.carry (columnSum i L) 21)=0
    simpa only [hi21,hIL] using (show SevenColumn.carry 5 1=0 from rfl)
  have hHl22 : DecimalDigits.carry (columnSum h L) 22=1 := by
    change SevenColumn.carry (columnSum h L 21) (DecimalDigits.carry (columnSum h L) 21)=1
    simpa only [hh21,hHL] using (show SevenColumn.carry 12 0=1 from rfl)
  have hGl22 : DecimalDigits.carry (columnSum g L) 22=0 := by
    change SevenColumn.carry (columnSum g L 21) (DecimalDigits.carry (columnSum g L) 21)=0
    simpa only [hg21,hGL] using (show SevenColumn.carry 4 1=0 from rfl)
  have hFl22 : DecimalDigits.carry (columnSum f L) 22=0 := by
    change SevenColumn.carry (columnSum f L 21) (DecimalDigits.carry (columnSum f L) 21)=0
    simpa only [hf21,hFL] using (show SevenColumn.carry 9 0=0 from rfl)
  have hIl23 : DecimalDigits.carry (columnSum i L) 23=1 := by
    change SevenColumn.carry (columnSum i L 22) (DecimalDigits.carry (columnSum i L) 22)=1
    simpa only [hi22,hIl22] using (show SevenColumn.carry 11 0=1 from rfl)
  have hHl23 : DecimalDigits.carry (columnSum h L) 23=0 := by
    change SevenColumn.carry (columnSum h L 22) (DecimalDigits.carry (columnSum h L) 22)=0
    simpa only [hh22,hHl22] using (show SevenColumn.carry 3 1=0 from rfl)
  have hGl23 : DecimalDigits.carry (columnSum g L) 23=0 := by
    change SevenColumn.carry (columnSum g L 22) (DecimalDigits.carry (columnSum g L) 22)=0
    simpa only [hg22,hGl22] using (show SevenColumn.carry 7 0=0 from rfl)
  have hFl23 : DecimalDigits.carry (columnSum f L) 23=1 := by
    change SevenColumn.carry (columnSum f L 22) (DecimalDigits.carry (columnSum f L) 22)=1
    simpa only [hf22,hFl22] using (show SevenColumn.carry 14 0=1 from rfl)
  have hIb24 := (eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I
  have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I (by omega)
  have hHr23 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 23 base.admissible_H (by omega)
  have hGr23 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 23 base.admissible_G (by omega)
  have hFr23 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 23 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hIr23 hHr23 hGr23 hFr23
  rw [hIR23] at hIr23
  rw [hHR23] at hHr23
  rw [hGR23] at hGr23
  rw [hFR23] at hFr23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 23 base.admissible_I (by omega) base.mode_I
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23 base.admissible_H (by omega) base.mode_H
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23 base.admissible_G (by omega) base.mode_G
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23 base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hIH23 hHG23 hGF23 hFE23
  rw [base.map_IH 23 (by omega),hIl23] at hIH23
  rw [base.map_HG 23 (by omega),hHl23] at hHG23
  rw [base.map_GF 23 (by omega),hGl23] at hGF23
  rw [base.map_FE 23 (by omega),hFl23] at hFE23
  have next := five_eleven_eight_next_rows
    (columnSum i L 23) (columnSum h L 23) (columnSum g L 23)
    (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum i L) (L-24))
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    hupper hIb24 hHb24 hGb24 hFb24 hIr23 hHr23 hGr23 hFr23
    hIH23 hHG23 hGF23 hFE23
  exact ⟨hh22,hg22,hf22,hIR23,hHR23,hGR23,hFR23,next.1,next.2⟩

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenRestriction.original_sixteen_thirteen_seven_twenty_one_five_eleven_restriction

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenRestriction
