import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixNineNext

/-!
The SAME I21six/E21nine history cannot take I22fifteen. Its maximal growing
output forces J22nine, forwardJ23zero and reverseJ23one, hence I23<=9.
The retained I/H reverse ports force I23nine and then H23zero, contradicting
reverseH23one. The complete previous result and SAME selected k remain;
only the high alternative is removed, leaving I22four/E22zero/I23>=9.
New uncompiled Lean source; independent source/API and native gates remain.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixFifteenExclusion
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

private theorem six_fifteen_incoming_upper
    (S L : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1) (h22L : 22<L)
    (hj0 : j 0=10)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (hi20 : I 20=9) (hi21 : I 21=6) (hi22 : I 22=15) :
    24<L ∧ I 23≤9 := by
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
  have h22S : 22<S := by
    by_cases hS : S=22
    · have reflected := hj.2.2.2.1 21 (by omega)
      simp only [hS,Nat.reduceSub] at reflected
      omega
    · omega
  have emission := (eThreeSevenFolded% growing_emission) j S 22 hj h22S (by decide) hmode
  simp only [Nat.reduceSub] at emission
  rw [hmap 22 h22L,hj21,hjl22] at emission
  have hj22Bound := hj.2.2.1 22 h22S
  rw [hi22] at emission
  have hp0 : DecimalDigits.carry j (S-21)=0 := by
    by_cases hp0 : DecimalDigits.carry j (S-21)=0
    · exact hp0
    · have hp1 : DecimalDigits.carry j (S-21)=1 := by omega
      have he15 := emission
      rw [hp1] at he15
      unfold SevenColumn.lowDigit at he15
      omega
  have hz1 : DecimalDigits.carry j (S-22)=1 := by
    have he15 := emission
    rw [hp0] at he15
    unfold SevenColumn.lowDigit at he15
    omega
  have hj22nine : j 22=9 := by
    have he15 := emission
    rw [hp0,hz1] at he15
    unfold SevenColumn.lowDigit at he15
    omega
  have h23S : 23<S := by
    by_cases hS : S=23
    · have reflected := hj.2.2.2.1 22 (by omega)
      simp only [hS,Nat.reduceSub] at reflected
      rw [hj22nine,hj0] at reflected
      omega
    · omega
  have hjl23 : DecimalDigits.carry j 23=0 := by
    change SevenColumn.carry (j 22) (DecimalDigits.carry j 22)=0
    simpa only [hj22nine,hjl22,hp0] using (show SevenColumn.carry 9 0=0 from rfl)
  have reverse22 := (eThreeSevenFolded% reverse_frame) j S 22 hj h22S
  simp only [Nat.reduceAdd] at reverse22
  rw [hj22nine,hz1] at reverse22
  have hw := (eThreeSevenFolded% port_bit) j S 23 hj
  have hw1 : DecimalDigits.carry j (S-23)=1 := by
    unfold SevenColumn.carry at reverse22
    omega
  have following := (eThreeSevenFolded% growing_emission) j S 23 hj h23S (by decide) hmode
  simp only [Nat.reduceSub] at following
  rw [hmap 23 (by omega),hj22nine,hjl23,hw1] at following
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at following
  exact ⟨by omega,by omega⟩

theorem original_sixteen_thirteen_seven_twenty_one_six_fifteen_exclusion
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
          columnSum i L 22=4 ∧ columnSum e L 22=0 ∧ 9≤columnSum i L 23)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixNineNext.original_sixteen_thirteen_seven_twenty_one_six_nine_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior⟩ :=
    old.2 hi17 he17 he18 he19 he20
  refine ⟨k,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,positions,prior,?_⟩
  intro hk hi21 he21
  subst k
  rcases prior rfl hi21 he21 with low | high
  · obtain ⟨_hh21,_hg21,_hf21,_hwide,hi22,_hh22,_hg22,_hf22,he22,
      _hIR23,_hHR23,_hGR23,_hFR23,hlo⟩ := low
    exact ⟨hi22,he22,hlo⟩
  · exfalso
    obtain ⟨_hh21,_hg21,_hf21,hi22,_hh22,_hg22,hIR23,hHR23,_remaining⟩ := high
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
    obtain ⟨hwide,hupper⟩ := six_fifteen_incoming_upper S L (columnSum j S) (columnSum i L)
      incoming.j_admissible incoming.width_ji incoming.map_ji incoming.grow_j h22L hj0
      hj19 hjl20 (run 20 (by decide) (by decide)).1 hi21 hi22
    have hIl22 : DecimalDigits.carry (columnSum i L) 22=0 := by
      change SevenColumn.carry (columnSum i L 21) (DecimalDigits.carry (columnSum i L) 21)=0
      simpa only [hi21,hIL] using (show SevenColumn.carry 6 1=0 from rfl)
    have hIl23 : DecimalDigits.carry (columnSum i L) 23=1 := by
      change SevenColumn.carry (columnSum i L 22) (DecimalDigits.carry (columnSum i L) 22)=1
      simpa only [hi22,hIl22] using (show SevenColumn.carry 15 0=1 from rfl)
    have hIb24 := (eThreeSevenFolded% port_bit) (columnSum i L) L 24 base.admissible_I
    have hHb24 := (eThreeSevenFolded% port_bit) (columnSum h L) L 24 base.admissible_H
    have hIr23 := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23 base.admissible_I (by omega)
    simp only [Nat.reduceAdd,hIR23] at hIr23
    have hi23 : columnSum i L 23=9 := by
      have hquot := hIr23
      simp only [SevenColumn.carry] at hquot
      omega
    have hIR24 : DecimalDigits.carry (columnSum i L) (L-24)=1 := by
      have hquot := hIr23
      simp only [hi23,SevenColumn.carry] at hquot
      omega
    have hIH23 := (eThreeSevenFolded% nongrowing_emission)
      (columnSum i L) L 23 base.admissible_I (by omega) base.mode_I
    simp only [Nat.reduceAdd] at hIH23
    rw [base.map_IH 23 (by omega),hIl23,hi23,hIR24] at hIH23
    have hh23 : columnSum h L 23=0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH23
    have hHr23 := (eThreeSevenFolded% reverse_frame)
      (columnSum h L) L 23 base.admissible_H (by omega)
    simp only [Nat.reduceAdd,hHR23,hh23,SevenColumn.carry] at hHr23
    omega

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixFifteenExclusion.original_sixteen_thirteen_seven_twenty_one_six_fifteen_exclusion

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneSixFifteenExclusion
