import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenNext

/-!
Retain the complete SixLowThirteenNext result and its SAME original selected k.
Only the surviving k21/I21six/E21nine/I23thirteen/H23seven arm is strengthened.
The SAME actual growing predecessor gives I24<=13; reflection gives width>25.
The correlated original nongrowing maps force reverseH24=0, G23=15,
F23=10+reverseG24, E23=1+2*reverseG24+reverseF24<=4.
E23=4 additionally forces I24=13. All other original branches remain.
No global196 conclusion or native acceptance is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext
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

private theorem thirteen_seven_incoming_upper_bound
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h24S : 24<S)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=6) (hi22 : I 22=4) (hi23 : I 23=13) :
    I 24≤13 := by
  obtain ⟨hj20,hjl21⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 20 8 1 (DecimalDigits.carry j (S-19)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 hj) hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 21 1 5 (DecimalDigits.carry j (S-20)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 hj) hj20 hjl21 hi21
  have hp := (eThreeSevenFolded% port_bit) j S 21 hj
  have hz := (eThreeSevenFolded% port_bit) j S 22 hj
  have hj22Bound := hj.2.2.1 22 (by omega)
  have emission22 := (eThreeSevenFolded% growing_emission) j S 22 hj
    (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at emission22
  rw [hmap 22 (by omega),hi22,hj21,hjl22] at emission22
  have hp1 : DecimalDigits.carry j (S-21)=1 := by
    by_cases hp0 : DecimalDigits.carry j (S-21)=0
    · rw [hp0] at emission22
      unfold SevenColumn.lowDigit at emission22
      omega
    · omega
  have hz0 : DecimalDigits.carry j (S-22)=0 := by
    rw [hp1] at emission22
    unfold SevenColumn.lowDigit at emission22
    omega
  have hj22nine : j 22=9 := by
    rw [hp1,hz0] at emission22
    unfold SevenColumn.lowDigit at emission22
    omega
  have hjl23 : DecimalDigits.carry j 23=1 := by
    change SevenColumn.carry (j 22) (DecimalDigits.carry j 22)=1
    simpa only [hj22nine,hjl22,hp1] using (show SevenColumn.carry 9 1=1 from rfl)
  have reverse22 := (eThreeSevenFolded% reverse_frame) j S 22 hj (by omega)
  simp only [Nat.reduceAdd] at reverse22
  rw [hj22nine,hz0] at reverse22
  have hjr23 : DecimalDigits.carry j (S-23)=0 := by
    unfold SevenColumn.carry at reverse22
    omega
  have emission23 := (eThreeSevenFolded% growing_emission) j S 23 hj
    (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at emission23
  rw [hmap 23 (by omega),hi23,hj22nine,hjl23,hjr23] at emission23
  have reverse23 := (eThreeSevenFolded% reverse_frame) j S 23 hj (by omega)
  simp only [Nat.reduceAdd] at reverse23
  rw [hjr23] at reverse23
  have hj23Small : j 23≤9 := by
    have hc := reverse23
    unfold SevenColumn.carry at hc
    omega
  have hj23three : j 23=3 := by
    unfold SevenColumn.lowDigit at emission23
    omega
  have hjl24 : DecimalDigits.carry j 24=0 := by
    change SevenColumn.carry (j 23) (DecimalDigits.carry j 23)=0
    simpa only [hj23three,hjl23] using (show SevenColumn.carry 3 1=0 from rfl)
  have hz24 := (eThreeSevenFolded% port_bit) j S 24 hj
  have emission24 := (eThreeSevenFolded% growing_emission) j S 24 hj h24S
    (by decide) hmode
  simp only [Nat.reduceSub] at emission24
  rw [hmap 24 (by omega),hj23three,hjl24] at emission24
  rw [hj23three] at reverse23
  exact (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    3 0 (I 24) (j 24) (DecimalDigits.carry j (S-24))
    (by decide) hz24 reverse23 emission24).2

private theorem thirteen_seven_next_output_bound
    (i h g f e b c d bi bh bg bf : Nat)
    (hi : i≤13) (hc : c<2) (hd : d<2)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=b)
    (rg : SevenColumn.carry g bg=c)
    (rf : SevenColumn.carry f bf=d)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (he : e=1+4*b+2*c+d) :
    b=0 ∧ e≤4 ∧ (e=4 → i=13) := by
  have hi9 : 9≤i := by
    have hr := ri
    unfold SevenColumn.carry at hr
    omega
  have hh8 : h≤8 := by
    by_cases hiNine : i=9
    · have hbi1 : bi=1 := by
        rw [hiNine] at ri
        unfold SevenColumn.carry at ri
        omega
      have hh0 : h=0 := by
        rw [hiNine,hbi1] at ih
        exact ih
      omega
    · have hi10 : 10≤i := by omega
      have hlin : h+20=2*i+1+bi := by
        unfold SevenColumn.lowDigit at ih
        omega
      omega
  have hb0 : b=0 := by
    unfold SevenColumn.carry at rh
    omega
  have he4 : e≤4 := by omega
  refine ⟨hb0,he4,?_⟩
  intro heFour
  have hc1 : c=1 := by omega
  have hd1 : d=1 := by omega
  have hgn9 : g≠9 := by
    intro hg9
    have hbg1 : bg=1 := by
      rw [hg9,hc1] at rg
      unfold SevenColumn.carry at rg
      omega
    have hf0 : f=0 := by
      rw [hg9,hbg1] at gf
      exact gf
    rw [hf0,hd1] at rf
    unfold SevenColumn.carry at rf
    omega
  have hg10 : 10≤g := by
    have hr := rg
    rw [hc1] at hr
    unfold SevenColumn.carry at hr
    omega
  have hgLinear : g=2*h+bh := by
    unfold SevenColumn.lowDigit at hgEq
    omega
  have hg17 : g≤17 := by omega
  have hfLinear : f+20=2*g+1+bg := by
    unfold SevenColumn.lowDigit at gf
    omega
  have hf9 : 9≤f := by
    have hr := rf
    rw [hd1] at hr
    unfold SevenColumn.carry at hr
    omega
  have hh7 : 7≤h := by omega
  have hi10 : 10≤i := by
    by_cases hiNine : i=9
    · have hbi1 : bi=1 := by
        rw [hiNine] at ri
        unfold SevenColumn.carry at ri
        omega
      have hh0 : h=0 := by
        rw [hiNine,hbi1] at ih
        exact ih
      omega
    · omega
  have hiLinear : h+20=2*i+1+bi := by
    unfold SevenColumn.lowDigit at ih
    omega
  omega

theorem original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_seven_next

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
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,prior,adjacent,thirteenSix⟩ := old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,prior,adjacent,thirteenSix,?_⟩
  intro hk hi21 he21 hi23 hh23
  subst k
  have hi22four := (thirteenSix rfl hi21 he21).1
  have rows := (adjacent rfl hi21 he21 hi22four).2.2
  have selected :
      columnSum g L 23=15+DecimalDigits.carry (columnSum h L) (L-24) ∧
      columnSum f L 23=10+2*DecimalDigits.carry (columnSum h L) (L-24)+
        DecimalDigits.carry (columnSum g L) (L-24) ∧
      columnSum e L 23=1+4*DecimalDigits.carry (columnSum h L) (L-24)+
        2*DecimalDigits.carry (columnSum g L) (L-24)+
        DecimalDigits.carry (columnSum f L) (L-24) ∧
      DecimalDigits.carry (columnSum i L) (L-24)=1 := by
    rcases rows with row1 | row2 | row3 | row4 | row5 | row6
    · have hrow := row1.1
      omega
    · have hrow := row2.1
      omega
    · have hrow := row3.2.1
      omega
    · exact row4.2.2
    · have hrow := row5.1
      omega
    · have hrow := row6.1
      omega
  obtain ⟨hg23,hf23,he23,hIR24⟩ := selected
  rcases prior rfl hi21 he21 with low | high
  · obtain ⟨hh21,hg21,_hf21,h24L,_hi22,hh22,hg22,_hf22,_he22,
      _hIR23,_hHR23,_hGR23,_hFR23,_hI23lower⟩ := low
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
    have base := ports.previous_remaining.previous.previous.1
    have incoming := ports.previous_incoming
    have hSL := incoming.width_ji
    have h25L : 25<L := by
      by_cases h25 : L=25
      · have reflected := base.admissible_I.2.2.2.1 16 (by omega)
        have idx : L-1-16=8 := by omega
        rw [idx,hi16,hi8] at reflected
        omega
      · omega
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
    have hi24upper := thirteen_seven_incoming_upper_bound
      S L (columnSum j S) (columnSum i L)
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j (by omega)
      hj19 hjl20 (run 20 (by decide) (by decide)).1 hi21 hi22four hi23
    have hIl22 : DecimalDigits.carry (columnSum i L) 22=0 := by
      change SevenColumn.carry (columnSum i L 21) (DecimalDigits.carry (columnSum i L) 21)=0
      simpa only [hi21,hIL] using (show SevenColumn.carry 6 1=0 from rfl)
    have hHl22 : DecimalDigits.carry (columnSum h L) 22=1 := by
      change SevenColumn.carry (columnSum h L 21) (DecimalDigits.carry (columnSum h L) 21)=1
      simpa only [hh21,hHL] using (show SevenColumn.carry 13 0=1 from rfl)
    have hGl22 : DecimalDigits.carry (columnSum g L) 22=0 := by
      change SevenColumn.carry (columnSum g L 21) (DecimalDigits.carry (columnSum g L) 21)=0
      simpa only [hg21,hGL] using (show SevenColumn.carry 6 1=0 from rfl)
    have hIl23 : DecimalDigits.carry (columnSum i L) 23=0 := by
      change SevenColumn.carry (columnSum i L 22) (DecimalDigits.carry (columnSum i L) 22)=0
      simpa only [hi22four,hIl22] using (show SevenColumn.carry 4 0=0 from rfl)
    have hHl23 : DecimalDigits.carry (columnSum h L) 23=1 := by
      change SevenColumn.carry (columnSum h L 22) (DecimalDigits.carry (columnSum h L) 22)=1
      simpa only [hh22,hHl22] using (show SevenColumn.carry 9 1=1 from rfl)
    have hGl23 : DecimalDigits.carry (columnSum g L) 23=0 := by
      change SevenColumn.carry (columnSum g L 22) (DecimalDigits.carry (columnSum g L) 22)=0
      simpa only [hg22,hGl22] using (show SevenColumn.carry 9 0=0 from rfl)
    have hIl24 : DecimalDigits.carry (columnSum i L) 24=1 := by
      change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=1
      simpa only [hi23,hIl23] using (show SevenColumn.carry 13 0=1 from rfl)
    have hHl24 : DecimalDigits.carry (columnSum h L) 24=0 := by
      change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=0
      simpa only [hh23,hHl23] using (show SevenColumn.carry 7 1=0 from rfl)
    have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
    have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
    have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
    have hGl24 : DecimalDigits.carry (columnSum g L) 24=1 := by
      change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=1
      rw [hg23,hGl23]
      unfold SevenColumn.carry
      omega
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
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
    have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
    simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24
    rw [base.map_IH 24 h24L,hIl24] at hIH24
    rw [base.map_HG 24 h24L,hHl24] at hHG24
    rw [base.map_GF 24 h24L,hGl24] at hGF24
    have refined := thirteen_seven_next_output_bound
      (columnSum i L 24) (columnSum h L 24) (columnSum g L 24)
      (columnSum f L 24) (columnSum e L 23)
      (DecimalDigits.carry (columnSum h L) (L-24))
      (DecimalDigits.carry (columnSum g L) (L-24))
      (DecimalDigits.carry (columnSum f L) (L-24))
      (DecimalDigits.carry (columnSum i L) (L-25))
      (DecimalDigits.carry (columnSum h L) (L-25))
      (DecimalDigits.carry (columnSum g L) (L-25))
      (DecimalDigits.carry (columnSum f L) (L-25))
      hi24upper hGb24 hFb24 hIb25 hHb25 hGb25 hFb25
      hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 he23
    have hi24lower : 9≤columnSum i L 24 := by
      unfold SevenColumn.carry at hIr24
      omega
    obtain ⟨hHR24zero,he23upper,he23four⟩ := refined
    refine ⟨h25L,hi24lower,hi24upper,hHR24zero,?_,?_,?_,he23upper,he23four⟩
    · omega
    · omega
    · omega
  · have hi15 := high.2.2.2.1
    omega

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixLowThirteenSevenNext.original_sixteen_thirteen_seven_twenty_one_six_low_thirteen_seven_next
