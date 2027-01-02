import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineExitPositions

/-!
Retain the complete ORIGINAL seven/nine exit theorem and its SAME selected k.
Only the k=21, I21=5, E21=9 arm is strengthened. The accepted actual incoming
growing history bounds I22 by14; the exact five outgoing/reverse ports then
force I22=10 or11. The ten branch has the full next row (10,1,4,9,9) and
reverse23 ports (1,1,1,1,0); the eleven branch retains its exact free bits.
The k23, other I21 and E21-not-nine alternatives remain. No global196
conclusion or native acceptance is claimed by this source-only draft.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveNineNext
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

private theorem five_nine_incoming_upper_bound
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h22L : 22<L)
    (hj0 : j 0=10)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=5) :
    I 22≤14 := by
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
      have bit := (eThreeSevenFolded% port_bit) j S 21 hj
      omega
    · omega
  have emission := (eThreeSevenFolded% growing_emission) j S 22 hj h22S (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 22 h22L,hj21,hjl22] at emission
  have reverse := (eThreeSevenFolded% reverse_frame) j S 21 hj (by omega)
  simp only [Nat.reduceAdd] at reverse
  rw [hj21] at reverse
  have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    4 (DecimalDigits.carry j (S-21)) (I 22) (j 22) (DecimalDigits.carry j (S-22))
    ((eThreeSevenFolded% port_bit) j S 21 hj)
    ((eThreeSevenFolded% port_bit) j S 22 hj) reverse emission
  omega

private theorem five_nine_next_rows
    (i h g f e bi bh bg bf be : Nat)
    (hi : i≤14)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=10 ∨ i=11) ∧
    (i=10 → h=1 ∧ g=4 ∧ f=9 ∧ e=9 ∧ bi=1 ∧ bh=1 ∧ bg=1 ∧ bf=1 ∧ be=0) ∧
    (i=11 → h=2+bi ∧ g=5+2*bi+bh ∧ f=10+4*bi+2*bh+bg ∧
      e=8*bi+4*bh+2*bg+bf ∧
      (bi=1 → bh=0 ∧ bg=0 ∧ f=14 ∧ e=8+bf)) := by
  have hgNotNine : g≠9 := by
    intro hg9
    have hbg0 : bg=0 := by
      rw [hg9] at rg
      unfold SevenColumn.carry at rg
      omega
    have hf18 : f=18 := by
      rw [hg9,hbg0] at gf
      exact gf
    rw [hf18] at fe
    unfold SevenColumn.lowDigit at fe
    unfold SevenColumn.carry at re
    omega
  have hhu9 : h≤9 := by
    unfold SevenColumn.carry at rh
    omega
  have hhNotNine : h≠9 := by
    intro hh9
    have hbh0 : bh=0 := by
      rw [hh9] at rh
      unfold SevenColumn.carry at rh
      omega
    have hg9 : g=9 := by
      rw [hh9,hbh0] at hg
      exact hg
    exact hgNotNine hg9
  have hhu : h≤8 := by omega
  have hl1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt (by omega)
  have hlb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt (by omega)
  have hgh : g=2*h+1+bh := by
    rw [hl1,hlb] at hg
    omega
  have hgu : g≤8 := by
    unfold SevenColumn.carry at rg
    omega
  have gl0 : SevenColumn.lowDigit g 0=g := Nat.mod_eq_of_lt (by omega)
  have glb : SevenColumn.lowDigit g bg=g+bg := Nat.mod_eq_of_lt (by omega)
  have hfg : f=2*g+bg := by
    rw [gl0,glb] at gf
    omega
  have hfu : f≤17 := by omega
  have hfl : 9≤f := by
    unfold SevenColumn.carry at rf
    omega
  have hf14 : f≤14 := by
    by_cases hf9 : f=9
    · omega
    · have hf10 : 10≤f := by omega
      have fl0 : SevenColumn.lowDigit f 0=f-10 := by
        unfold SevenColumn.lowDigit
        omega
      have flb : SevenColumn.lowDigit f bf=f+bf-10 := by
        unfold SevenColumn.lowDigit
        omega
      rw [fl0,flb] at fe
      unfold SevenColumn.carry at re
      omega
  have hhrange : 1≤h ∧ h≤3 := by omega
  have hilow : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hiNotNine : i≠9 := by
    intro hi9
    have hbi1 : bi=1 := by
      rw [hi9] at ri
      unfold SevenColumn.carry at ri
      omega
    have hh9 : h=9 := by
      rw [hi9,hbi1] at ih
      exact ih
    exact hhNotNine hh9
  have hil : 10≤i := by omega
  have il0 : SevenColumn.lowDigit i 0=i-10 := by
    unfold SevenColumn.lowDigit
    omega
  have ilb : SevenColumn.lowDigit i bi=i+bi-10 := by
    unfold SevenColumn.lowDigit
    omega
  rw [il0,ilb] at ih
  have choices : i=10 ∨ i=11 := by omega
  refine ⟨choices,?_,?_⟩
  · intro hi10
    have hbi1 : bi=1 := by omega
    have hh1 : h=1 := by omega
    have hbh1 : bh=1 := by omega
    have hg4 : g=4 := by omega
    have hbg1 : bg=1 := by omega
    have hf9 : f=9 := by omega
    have hbf1 : bf=1 := by
      rw [hf9] at rf
      unfold SevenColumn.carry at rf
      omega
    have he9 : e=9 := by
      rw [hf9,hbf1] at fe
      exact fe
    have hbe0 : be=0 := by
      rw [he9] at re
      unfold SevenColumn.carry at re
      omega
    exact ⟨hh1,hg4,hf9,he9,hbi1,hbh1,hbg1,hbf1,hbe0⟩
  · intro hi11
    have hhEq : h=2+bi := by omega
    have hgEq : g=5+2*bi+bh := by omega
    have hfEq : f=10+4*bi+2*bh+bg := by omega
    have hf10 : 10≤f := by omega
    have fl0 : SevenColumn.lowDigit f 0=f-10 := by
      unfold SevenColumn.lowDigit
      omega
    have flb : SevenColumn.lowDigit f bf=f+bf-10 := by
      unfold SevenColumn.lowDigit
      omega
    have heEq : e=8*bi+4*bh+2*bg+bf := by
      rw [fl0,flb] at fe
      omega
    refine ⟨hhEq,hgEq,hfEq,heEq,?_⟩
    intro hbi1
    have he9 : e≤9 := by
      unfold SevenColumn.carry at re
      omega
    have hbh0 : bh=0 := by omega
    have hbg0 : bg=0 := by omega
    exact ⟨hbh0,hbg0,by omega,by omega⟩

theorem original_sixteen_thirteen_seven_twenty_one_five_nine_next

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
(    (((((((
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
              columnSum e L 22=8+DecimalDigits.carry (columnSum f L) (L-23))))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineExitPositions.original_sixteen_thirteen_seven_nine_exit_positions
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,?_⟩
  intro hk hi21 he21
  subst k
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
  have bound := five_nine_incoming_upper_bound S L (columnSum j S) (columnSum i L)
    incoming.j_admissible incoming.width_ji incoming.map_ji incoming.grow_j h22L hj0
    hj19 hjl20 (run 20 (by decide) (by decide)).1 hi21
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
  have hIb23 := (eThreeSevenFolded% port_bit) (columnSum i L) L 23 base.admissible_I
  have hHb23 := (eThreeSevenFolded% port_bit) (columnSum h L) L 23 base.admissible_H
  have hGb23 := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have hFb23 := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  have hIr22 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 22 base.admissible_I h22L
  have hHr22 := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 22 base.admissible_H h22L
  have hGr22 := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 22 base.admissible_G h22L
  have hFr22 := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 22 base.admissible_F h22L
  have hEr22 := (eThreeSevenFolded% reverse_frame) (columnSum e L) L 22 base.admissible_E h22L
  simp only [Nat.reduceAdd] at hIr22 hHr22 hGr22 hFr22 hEr22
  rw [hIR22] at hIr22
  rw [hHR22] at hHr22
  rw [hGR22] at hGr22
  rw [hFR22] at hFr22
  rw [hER22] at hEr22
  have hIH22 := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 22 base.admissible_I h22L base.mode_I
  have hHG22 := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 22 base.admissible_H h22L base.mode_H
  have hGF22 := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 22 base.admissible_G h22L base.mode_G
  have hFE22 := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 22 base.admissible_F h22L base.mode_F
  simp only [Nat.reduceAdd] at hIH22 hHG22 hGF22 hFE22
  rw [base.map_IH 22 h22L,hIl22] at hIH22
  rw [base.map_HG 22 h22L,hHl22] at hHG22
  rw [base.map_GF 22 h22L,hGl22] at hGF22
  rw [base.map_FE 22 h22L,hFl22] at hFE22
  exact five_nine_next_rows
    (columnSum i L 22) (columnSum h L 22) (columnSum g L 22)
    (columnSum f L 22) (columnSum e L 22)
    (DecimalDigits.carry (columnSum i L) (L-23))
    (DecimalDigits.carry (columnSum h L) (L-23))
    (DecimalDigits.carry (columnSum g L) (L-23))
    (DecimalDigits.carry (columnSum f L) (L-23))
    (DecimalDigits.carry (columnSum e L) (L-23))
    bound hIb23 hHb23 hGb23 hFb23 hIr22 hHr22 hGr22 hFr22 hEr22
    hIH22 hHG22 hGF22 hFE22

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveNineNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveNineNext.original_sixteen_thirteen_seven_twenty_one_five_nine_next
