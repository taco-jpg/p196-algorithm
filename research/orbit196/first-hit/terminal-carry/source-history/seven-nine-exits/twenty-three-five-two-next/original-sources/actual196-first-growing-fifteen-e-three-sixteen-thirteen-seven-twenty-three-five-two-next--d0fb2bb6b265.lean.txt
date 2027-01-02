import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Continue the SAME original selected k23/I23five/E23two survivor.
The original incoming growing chain at its next column bounds I25 by15.
At the maximum15 the accepted finite-tail theorem forces reverseI26zero.
The actual H/G/F successor rows then force both reverseG25 and reverseF25zero,
hence F24zero and E24one, with I25 in9/14/15.
The full parent result and the exact SAME selected witness are retained.
This conditional refinement is not a global196 conclusion.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveTwoNext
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

private theorem five_two_incoming_upper_bound
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hI : Admissible L I) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h25S : 25<S)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=9) (hi22 : I 22=9)
    (hi23 : I 23=5) (hi24 : I 24=9) :
    I 25≤15 ∧ (I 25=15 → DecimalDigits.carry I (L-26)=0) := by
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
    S L 23 1 4 (DecimalDigits.carry j (S-22)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 22 hj) hj22 hjl23 hi23
  obtain ⟨hj24,hjl25⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 24 4 5 (DecimalDigits.carry j (S-23)) j I
    hj hSL hmap hmode (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 23 hj) hj23 hjl24 hi24
  have emission := (eThreeSevenFolded% growing_emission) j S 25 hj h25S (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 25 (by omega),hj24,hjl25] at emission
  have reverse := (eThreeSevenFolded% reverse_frame) j S 24 hj (by omega)
  simp only [Nat.reduceAdd] at reverse
  rw [hj24] at reverse
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    5 (DecimalDigits.carry j (S-24)) (I 25) (j 25) (DecimalDigits.carry j (S-25))
    ((eThreeSevenFolded% port_bit) j S 24 hj)
    ((eThreeSevenFolded% port_bit) j S 25 hj) reverse emission
  refine ⟨by omega,?_⟩
  intro hi15
  have hp := (eThreeSevenFolded% port_bit) j S 24 hj
  have hz := (eThreeSevenFolded% port_bit) j S 25 hj
  have hw := (eThreeSevenFolded% port_bit) j S 26 hj
  have hj25u := hj.2.2.1 25 h25S
  have he15 := emission
  rw [hi15] at he15
  have hp0 : DecimalDigits.carry j (S-24)=0 := by
    by_cases hp0 : DecimalDigits.carry j (S-24)=0
    · exact hp0
    · have hp1 : DecimalDigits.carry j (S-24)=1 := by omega
      rw [hp1] at he15
      unfold SevenColumn.lowDigit at he15
      omega
  have hj25nine : j 25=9 := by
    rw [hp0] at he15
    unfold SevenColumn.lowDigit at he15
    omega
  have hz1 : DecimalDigits.carry j (S-25)=1 := by
    rw [hp0,hj25nine] at he15
    unfold SevenColumn.lowDigit at he15
    omega
  have nextReverse := (eThreeSevenFolded% reverse_frame) j S 25 hj h25S
  simp only [Nat.reduceAdd] at nextReverse
  rw [hj25nine,hz1] at nextReverse
  have hw1 : DecimalDigits.carry j (S-26)=1 := by
    unfold SevenColumn.carry at nextReverse
    omega
  have hlow26 : DecimalDigits.carry j 26=0 := by
    change SevenColumn.carry (j 25) (DecimalDigits.carry j 25)=0
    simpa only [hj25nine,hjl25,hp0] using (show SevenColumn.carry 9 0=0 from rfl)
  exact P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
    j I S L 25 hj hI hSL.symm h25S hmode hmap hj25nine hlow26 hw1

private theorem five_two_next_scalar
    (i h g f b c bi bh bg bf : Nat)
    (hi : i≤15) (hmax : i=15 → bi=0)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=b)
    (rf : SevenColumn.carry f bf=c)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg) :
    (i=9 ∨ i=14 ∨ i=15) ∧ b=0 ∧ c=0 := by
  have ilow : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  by_cases hi9 : i=9
  · have hbi1 : bi=1 := by
      rw [hi9] at ri
      unfold SevenColumn.carry at ri
      omega
    have hh9 : h=9 := by
      rw [hi9,hbi1] at ih
      exact ih
    have hbh1 : bh=1 := by
      rw [hh9] at rh
      unfold SevenColumn.carry at rh
      omega
    have hg0 : g=0 := by
      rw [hh9,hbh1] at hgEq
      exact hgEq
    have hfbg : f=bg := by
      rw [hg0] at gf
      unfold SevenColumn.lowDigit at gf
      omega
    have hb0 : b=0 := by
      rw [hg0] at rg
      unfold SevenColumn.carry at rg
      omega
    have hc0 : c=0 := by
      rw [hfbg] at rf
      unfold SevenColumn.carry at rf
      omega
    exact ⟨Or.inl hi9,hb0,hc0⟩
  by_cases hi14 : i=14
  · have hh : h=8+bi := by
      rw [hi14] at ih
      unfold SevenColumn.lowDigit at ih
      omega
    have bits : bi=1 ∧ bh=1 := by
      rw [hh] at rh
      unfold SevenColumn.carry at rh
      omega
    have hh9 : h=9 := by omega
    have hg0 : g=0 := by
      rw [hh9,bits.2] at hgEq
      exact hgEq
    have hfbg : f=bg := by
      rw [hg0] at gf
      unfold SevenColumn.lowDigit at gf
      omega
    have hb0 : b=0 := by
      rw [hg0] at rg
      unfold SevenColumn.carry at rg
      omega
    have hc0 : c=0 := by
      rw [hfbg] at rf
      unfold SevenColumn.carry at rf
      omega
    exact ⟨Or.inr (Or.inl hi14),hb0,hc0⟩
  by_cases hi15 : i=15
  · have hbi0 := hmax hi15
    have hh10 : h=10 := by
      rw [hi15,hbi0] at ih
      exact ih
    have hg : g=1+bh := by
      rw [hh10] at hgEq
      unfold SevenColumn.lowDigit at hgEq
      omega
    have hgu : g≤2 := by omega
    have hfu : f≤5 := by
      unfold SevenColumn.lowDigit at gf
      omega
    have hb0 : b=0 := by
      unfold SevenColumn.carry at rg
      omega
    have hc0 : c=0 := by
      unfold SevenColumn.carry at rf
      omega
    exact ⟨Or.inr (Or.inr hi15),hb0,hc0⟩
  have i10 : 10≤i := by omega
  have i13 : i≤13 := by omega
  have hsmall : h≤7 := by
    unfold SevenColumn.lowDigit at ih
    omega
  unfold SevenColumn.carry at rh
  omega

theorem original_sixteen_thirteen_seven_twenty_three_five_two_next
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
((((    ((((((((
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
          DecimalDigits.carry (columnSum f L) (L-25)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext.original_sixteen_thirteen_seven_twenty_three_five_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,nextFive⟩ := old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,nextFive,?_⟩
  intro hk hi23 he23
  subst k
  have hi24 : columnSum i L 24=9 := (nextFive rfl hi23).2.2.2 he23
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
  have incoming := ports.previous_incoming
  have h23L : 23<L := by omega
  have h24L : 24<L := by omega
  have h25L : 25<L := by
    by_cases h25 : L=25
    · have hs := base.admissible_I.2.2.2.1 16 (by omega)
      have idx : L-1-16=8 := by omega
      rw [idx,hi16,hi8] at hs
      omega
    omega
  have h26L : 26<L := by
    by_cases h26 : L=26
    · have hs := base.admissible_I.2.2.2.1 17 (by omega)
      have idx : L-1-17=8 := by omega
      rw [idx,hi17,hi8] at hs
      omega
    omega
  have rowFive :
      columnSum h L 23=12 ∧
      (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
      10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
      columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1 := by
    rcases shape rfl with five | six
    · exact five.2
    · have h6 := six.1
      omega
  obtain ⟨hh23,hg23,hflo,_hfhi,_hehi,hIR24⟩ := rowFive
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
  have hSL := incoming.width_ji
  have bound25 := five_two_incoming_upper_bound
    S L (columnSum j S) (columnSum i L)
    incoming.j_admissible base.admissible_I hSL incoming.map_ji incoming.grow_j (by omega)
    hj19 hjl20 (run 20 (by decide) (by decide)).1
    (run 21 (by decide) (by decide)).1 (run 22 (by decide) (by decide)).1 hi23 hi24
  have hIl24 : DecimalDigits.carry (columnSum i L) 24=0 := by
    change SevenColumn.carry (columnSum i L 23) (DecimalDigits.carry (columnSum i L) 23)=0
    simpa only [hi23,hIL] using (show SevenColumn.carry 5 1=0 from rfl)
  have hHl24 : DecimalDigits.carry (columnSum h L) 24=1 := by
    change SevenColumn.carry (columnSum h L 23) (DecimalDigits.carry (columnSum h L) 23)=1
    simpa only [hh23,hHL] using (show SevenColumn.carry 12 0=1 from rfl)
  have hGl24 : DecimalDigits.carry (columnSum g L) 24=0 := by
    change SevenColumn.carry (columnSum g L 23) (DecimalDigits.carry (columnSum g L) 23)=0
    rcases hg23 with h4 | h5
    · simpa only [h4,hGL] using (show SevenColumn.carry 4 1=0 from rfl)
    · simpa only [h5,hGL] using (show SevenColumn.carry 5 1=0 from rfl)
  have hIb25 := (eThreeSevenFolded% port_bit) (columnSum i L) L 25 base.admissible_I
  have hIr24 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 24 base.admissible_I h24L
  simp only [Nat.reduceAdd] at hIr24
  have hHb25 := (eThreeSevenFolded% port_bit) (columnSum h L) L 25 base.admissible_H
  have hHr24 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 24 base.admissible_H h24L
  simp only [Nat.reduceAdd] at hHr24
  have hGb25 := (eThreeSevenFolded% port_bit) (columnSum g L) L 25 base.admissible_G
  have hGr24 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 24 base.admissible_G h24L
  simp only [Nat.reduceAdd] at hGr24
  have hFb25 := (eThreeSevenFolded% port_bit) (columnSum f L) L 25 base.admissible_F
  have hFr24 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 24 base.admissible_F h24L
  simp only [Nat.reduceAdd] at hFr24
  rw [hIR24] at hIr24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 24 base.admissible_I h24L base.mode_I
  simp only [Nat.reduceAdd] at hIH24
  rw [base.map_IH 24 h24L,hIl24] at hIH24
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 24 base.admissible_H h24L base.mode_H
  simp only [Nat.reduceAdd] at hHG24
  rw [base.map_HG 24 h24L,hHl24] at hHG24
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 24 base.admissible_G h24L base.mode_G
  simp only [Nat.reduceAdd] at hGF24
  rw [base.map_GF 24 h24L,hGl24] at hGF24
  have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 23 base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hHL] at hHG23
  have hGb24 := (eThreeSevenFolded% port_bit) (columnSum g L) L 24 base.admissible_G
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 23 base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hGL] at hGF23
  have hFb24 := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 23 base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hFL] at hFE23
  have hgFormula : columnSum g L 23=4+DecimalDigits.carry (columnSum h L) (L-24) := by
    rw [hh23] at hHG23
    unfold SevenColumn.lowDigit at hHG23
    omega
  have hfFormula : columnSum f L 23=
      9+2*DecimalDigits.carry (columnSum h L) (L-24)+
        DecimalDigits.carry (columnSum g L) (L-24) := by
    rw [hgFormula] at hGF23
    unfold SevenColumn.lowDigit at hGF23
    omega
  have hIb25one : DecimalDigits.carry (columnSum i L) (L-25)=1 := by
    rw [hi24] at hIr24
    unfold SevenColumn.carry at hIr24
    omega
  have hh24 : columnSum h L 24=9 := by
    rw [hi24,hIb25one] at hIH24
    exact hIH24
  have hHb24one : DecimalDigits.carry (columnSum h L) (L-24)=1 := by
    by_cases hb0 : DecimalDigits.carry (columnSum h L) (L-24)=0
    · have hf10 : columnSum f L 23=10 := by omega
      rw [hf10,he23] at hFE23
      unfold SevenColumn.lowDigit at hFE23
      omega
    omega
  have hHb25one : DecimalDigits.carry (columnSum h L) (L-25)=1 := by
    rw [hh24,hHb24one] at hHr24
    unfold SevenColumn.carry at hHr24
    omega
  have hg24 : columnSum g L 24=0 := by
    rw [hh24,hHb25one] at hHG24
    exact hHG24
  have hGb24zero : DecimalDigits.carry (columnSum g L) (L-24)=0 := by
    rw [hg24] at hGr24
    unfold SevenColumn.carry at hGr24
    omega
  have hf24Formula : columnSum f L 24=DecimalDigits.carry (columnSum g L) (L-25) := by
    rw [hg24] at hGF24
    unfold SevenColumn.lowDigit at hGF24
    omega
  have hFb24zero : DecimalDigits.carry (columnSum f L) (L-24)=0 := by
    rw [hf24Formula] at hFr24
    unfold SevenColumn.carry at hFr24
    omega
  have hf23 : columnSum f L 23=11 := by omega
  have hFl24 : DecimalDigits.carry (columnSum f L) 24=1 := by
    change SevenColumn.carry (columnSum f L 23) (DecimalDigits.carry (columnSum f L) 23)=1
    simpa only [hf23,hFL] using (show SevenColumn.carry 11 0=1 from rfl)
  have hIl25 : DecimalDigits.carry (columnSum i L) 25=0 := by
    change SevenColumn.carry (columnSum i L 24) (DecimalDigits.carry (columnSum i L) 24)=0
    simpa only [hi24,hIl24] using (show SevenColumn.carry 9 0=0 from rfl)
  have hHl25 : DecimalDigits.carry (columnSum h L) 25=1 := by
    change SevenColumn.carry (columnSum h L 24) (DecimalDigits.carry (columnSum h L) 24)=1
    simpa only [hh24,hHl24] using (show SevenColumn.carry 9 1=1 from rfl)
  have hGl25 : DecimalDigits.carry (columnSum g L) 25=0 := by
    change SevenColumn.carry (columnSum g L 24) (DecimalDigits.carry (columnSum g L) 24)=0
    simpa only [hg24,hGl24] using (show SevenColumn.carry 0 0=0 from rfl)
  have hIb26 := (eThreeSevenFolded% port_bit) (columnSum i L) L 26 base.admissible_I
  have hIr25 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 25 base.admissible_I h25L
  simp only [Nat.reduceAdd] at hIr25
  have hHb26 := (eThreeSevenFolded% port_bit) (columnSum h L) L 26 base.admissible_H
  have hHr25 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 25 base.admissible_H h25L
  simp only [Nat.reduceAdd] at hHr25
  have hGb26 := (eThreeSevenFolded% port_bit) (columnSum g L) L 26 base.admissible_G
  have hGr25 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 25 base.admissible_G h25L
  simp only [Nat.reduceAdd] at hGr25
  have hFb26 := (eThreeSevenFolded% port_bit) (columnSum f L) L 26 base.admissible_F
  have hFr25 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 25 base.admissible_F h25L
  simp only [Nat.reduceAdd] at hFr25
  rw [hIb25one] at hIr25
  rw [hHb25one] at hHr25
  have hIH25 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 25 base.admissible_I h25L base.mode_I
  simp only [Nat.reduceAdd] at hIH25
  rw [base.map_IH 25 h25L,hIl25] at hIH25
  have hHG25 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 25 base.admissible_H h25L base.mode_H
  simp only [Nat.reduceAdd] at hHG25
  rw [base.map_HG 25 h25L,hHl25] at hHG25
  have hGF25 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 25 base.admissible_G h25L base.mode_G
  simp only [Nat.reduceAdd] at hGF25
  rw [base.map_GF 25 h25L,hGl25] at hGF25
  obtain ⟨nextChoices,hGb25zero,hFb25zero⟩ := five_two_next_scalar
    (columnSum i L 25) (columnSum h L 25) (columnSum g L 25) (columnSum f L 25)
    (DecimalDigits.carry (columnSum g L) (L-25))
    (DecimalDigits.carry (columnSum f L) (L-25))
    (DecimalDigits.carry (columnSum i L) (L-26))
    (DecimalDigits.carry (columnSum h L) (L-26))
    (DecimalDigits.carry (columnSum g L) (L-26))
    (DecimalDigits.carry (columnSum f L) (L-26))
    bound25.1 bound25.2 hIb26 hHb26 hGb26 hFb26
    hIr25 hHr25 hGr25 hFr25 hIH25 hHG25 hGF25
  have hf24 : columnSum f L 24=0 := hf24Formula.trans hGb25zero
  have hFE24 := (eThreeSevenFolded% nongrowing_emission)
    (columnSum f L) L 24 base.admissible_F h24L base.mode_F
  simp only [Nat.reduceAdd] at hFE24
  rw [base.map_FE 24 h24L,hFl24,hf24,hFb25zero] at hFE24
  have he24 : columnSum e L 24=1 := hFE24
  exact ⟨hi24,hh24,hg24,hf24,he24,nextChoices,bound25.2,hIb25one,hHb25one,hGb25zero,hFb25zero⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveTwoNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveTwoNext.original_sixteen_thirteen_seven_twenty_three_five_two_next
