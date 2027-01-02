import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeNonNine
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Refine the SAME original selected k23/I23=5 branch.
The actual incoming growing history gives I24<=14. The retained14 case has reverseI25=0
by the accepted finite neutral-nine tail theorem. Its reverse carry
and the coupled H/G rows exclude I24=10/11, leaving exactly9/12/13/14.
The same original F/E emission then gives E23<=2; E23=2 forces I24=9.
All original hypotheses, the complete older result and SAME k are retained.
The k21 and I23=6 alternatives remain; no global196 conclusion is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext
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

private theorem five_exit_incoming_upper_bound
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hI : Admissible L I) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h24S : 24<S)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=9) (hi22 : I 22=9) (hi23 : I 23=5) :
    I 24≤14 ∧ (I 24=14 → DecimalDigits.carry I (L-25)=0) := by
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
  have emission := (eThreeSevenFolded% growing_emission) j S 24 hj h24S (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 24 (by omega),hj23,hjl24] at emission
  have reverse := (eThreeSevenFolded% reverse_frame) j S 23 hj (by omega)
  simp only [Nat.reduceAdd] at reverse
  rw [hj23] at reverse
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    4 (DecimalDigits.carry j (S-23)) (I 24) (j 24) (DecimalDigits.carry j (S-24))
    ((eThreeSevenFolded% port_bit) j S 23 hj)
    ((eThreeSevenFolded% port_bit) j S 24 hj) reverse emission
  refine ⟨by omega,?_⟩
  intro hi14
  have hp := (eThreeSevenFolded% port_bit) j S 23 hj
  have hz := (eThreeSevenFolded% port_bit) j S 24 hj
  have hw := (eThreeSevenFolded% port_bit) j S 25 hj
  have hj24u := hj.2.2.1 24 h24S
  have he14 := emission
  rw [hi14] at he14
  have hp0 : DecimalDigits.carry j (S-23)=0 := by
    by_cases hp0 : DecimalDigits.carry j (S-23)=0
    · exact hp0
    · have hp1 : DecimalDigits.carry j (S-23)=1 := by omega
      rw [hp1] at he14
      unfold SevenColumn.lowDigit at he14
      omega
  have hj24nine : j 24=9 := by
    rw [hp0] at he14
    unfold SevenColumn.lowDigit at he14
    omega
  have hz1 : DecimalDigits.carry j (S-24)=1 := by
    rw [hp0,hj24nine] at he14
    unfold SevenColumn.lowDigit at he14
    omega
  have nextReverse := (eThreeSevenFolded% reverse_frame) j S 24 hj h24S
  simp only [Nat.reduceAdd] at nextReverse
  rw [hj24nine,hz1] at nextReverse
  have hw1 : DecimalDigits.carry j (S-25)=1 := by
    unfold SevenColumn.carry at nextReverse
    omega
  have hlow25 : DecimalDigits.carry j 25=0 := by
    change SevenColumn.carry (j 24) (DecimalDigits.carry j 24)=0
    simpa only [hj24nine,hjl24,hp0] using (show SevenColumn.carry 9 0=0 from rfl)
  exact P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
    j I S L 24 hj hI hSL.symm h24S hmode hmap hj24nine hlow25 hw1

private theorem five_next_choices
    (i h g f b c bi bh bg : Nat)
    (hi : i≤14) (hf : 10≤f)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=b)
    (rg : SevenColumn.carry g bg=c)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (hfEq : f=9+2*b+c) :
    i=9 ∨ i=12 ∨ i=13 ∨ i=14 := by
  have hilow : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  by_cases hi9 : i=9
  · exact Or.inl hi9
  by_cases hi12 : i=12
  · exact Or.inr (Or.inl hi12)
  by_cases hi13 : i=13
  · exact Or.inr (Or.inr (Or.inl hi13))
  by_cases hi14 : i=14
  · exact Or.inr (Or.inr (Or.inr hi14))
  have hil : 10≤i := by omega
  have hiu : i≤11 := by omega
  have il0 : SevenColumn.lowDigit i 0=i-10 := by
    unfold SevenColumn.lowDigit
    omega
  have ilb : SevenColumn.lowDigit i bi=i+bi-10 := by
    unfold SevenColumn.lowDigit
    omega
  rw [il0,ilb] at ih
  have hhu : h≤3 := by omega
  have hl1 : SevenColumn.lowDigit h 1=h+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlb : SevenColumn.lowDigit h bh=h+bh :=
    Nat.mod_eq_of_lt (by omega)
  rw [hl1,hlb] at hgEq
  have hgu : g≤8 := by omega
  have hb0 : b=0 := by
    unfold SevenColumn.carry at rh
    omega
  have hc0 : c=0 := by
    unfold SevenColumn.carry at rg
    omega
  omega

private theorem five_exit_output_bound
    (i h g nextf f e b c d bi bh bg bf : Nat)
    (hi : i=9 ∨ i=12 ∨ i=13 ∨ i=14) (hfourteen : i=14 → bi=0)
    (hf : 10≤f)
    (hb : b<2) (hc : c<2) (hd : d<2)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=b)
    (rg : SevenColumn.carry g bg=c)
    (rf : SevenColumn.carry nextf bf=d)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : nextf=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (hfEq : f=9+2*b+c)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d) :
    e≤2 ∧ (e=2 → i=9) := by
  by_cases hb0 : b=0
  · have hf10 : f=10 := by omega
    have he1 : e≤1 := by
      rw [hf10] at fe
      unfold SevenColumn.lowDigit at fe
      omega
    constructor
    · omega
    · intro he2
      omega
  · have hb1 : b=1 := by omega
    have hi9 : i=9 := by
      rcases hi with hi9 | hi12 | hi13 | hi14
      · exact hi9
      · rw [hi12] at ih
        unfold SevenColumn.lowDigit at ih
        unfold SevenColumn.carry at rh
        omega
      · rw [hi13] at ih
        unfold SevenColumn.lowDigit at ih
        unfold SevenColumn.carry at rh
        omega
      · have hbi0 := hfourteen hi14
        rw [hi14,hbi0] at ih
        unfold SevenColumn.lowDigit at ih
        unfold SevenColumn.carry at rh
        omega
    have hbi1 : bi=1 := by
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
    have hc0 : c=0 := by
      rw [hg0] at rg
      unfold SevenColumn.carry at rg
      omega
    have hnextf : nextf=bg := by
      rw [hg0] at gf
      unfold SevenColumn.lowDigit at gf
      omega
    have hd0 : d=0 := by
      rw [hnextf] at rf
      unfold SevenColumn.carry at rf
      omega
    have hf11 : f=11 := by omega
    have he2 : e=2 := by
      rw [hf11,hd0] at fe
      exact fe
    exact ⟨by omega,fun _ => hi9⟩

theorem original_sixteen_thirteen_seven_twenty_three_five_next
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
(((    ((((((((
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
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeNonNine.original_sixteen_thirteen_seven_twenty_three_non_nine
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape⟩ := old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,
    run,positions,zero,noNine,shape,?_⟩
  intro hk hi23
  subst k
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
  have bound := five_exit_incoming_upper_bound
    S L (columnSum j S) (columnSum i L)
    incoming.j_admissible base.admissible_I hSL incoming.map_ji incoming.grow_j (by omega)
    hj19 hjl20 (run 20 (by decide) (by decide)).1
    (run 21 (by decide) (by decide)).1 (run 22 (by decide) (by decide)).1 hi23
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
  have nextChoices := five_next_choices
    (columnSum i L 24) (columnSum h L 24) (columnSum g L 24)
    (columnSum f L 23)
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum i L) (L-25))
    (DecimalDigits.carry (columnSum h L) (L-25))
    (DecimalDigits.carry (columnSum g L) (L-25))
    bound.1 hflo hIb25 hHb25 hGb25 hIr24 hHr24 hGr24 hIH24 hHG24 hfFormula
  have outputBound := five_exit_output_bound
    (columnSum i L 24) (columnSum h L 24) (columnSum g L 24) (columnSum f L 24)
    (columnSum f L 23) (columnSum e L 23)
    (DecimalDigits.carry (columnSum h L) (L-24))
    (DecimalDigits.carry (columnSum g L) (L-24))
    (DecimalDigits.carry (columnSum f L) (L-24))
    (DecimalDigits.carry (columnSum i L) (L-25))
    (DecimalDigits.carry (columnSum h L) (L-25))
    (DecimalDigits.carry (columnSum g L) (L-25))
    (DecimalDigits.carry (columnSum f L) (L-25))
    nextChoices bound.2 hflo hHb24 hGb24 hFb24 hIb25 hHb25 hGb25 hFb25
    hIr24 hHr24 hGr24 hFr24 hIH24 hHG24 hGF24 hfFormula hFE23
  exact ⟨nextChoices,bound.2,outputBound⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext.original_sixteen_thirteen_seven_twenty_three_five_next
