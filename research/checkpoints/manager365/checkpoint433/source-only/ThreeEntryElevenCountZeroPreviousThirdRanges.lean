import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroSevenThirdBound

/- SOURCE_ONLY_UNCOMPILED.
Refine both existing original count0 predecessor alternatives using
the SAME7/9-row third bound. Whole parent/raw16 result remains first.
No additional raw premise, new witness selection, or global exclusion. -/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroPreviousThirdRanges

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenThirdBound
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem flat_three_nine_small_third
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=3) (second : q 1=9)
    (imageHead : nextColumns q K 0=7)
    (imageThird : nextColumns q K 2≤8) :
    10≤q 2 ∧ q 2≤14 ∧ (q 2=14 → carry q (K-3)=0) := by
  have bits := carry_bounded q K ad.2.2.1
  have refHead := (folded_carry_transition q K 0 ad.1 ad.2.2.2.1).2
  simp only [Nat.sub_zero,head] at refHead
  have bitOne := bits (K-1) (by omega)
  have flat : carry q K=0 := by omega
  have lowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
    decide
  have lowTwo : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,lowOne]
    decide
  have zero := folded_emission_no_overflow q K 0 ad.1 ad.2.2.2.1 flat
  have initial : carry q 0=0 := rfl
  simp only [Nat.sub_zero,head,initial,imageHead] at zero
  have farOne : carry q (K-1)=1 := by omega
  have cutsOne := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
  rw [show K-1-1=K-2 by omega,second,farOne] at cutsOne
  have bitTwo := bits (K-2) (by omega)
  have farTwo : carry q (K-2)=1 := by omega
  have cutsTwo := folded_carry_transition q K 2 (by omega) ad.2.2.2.1
  have emitted := folded_emission_no_overflow q K 2 (by omega) ad.2.2.2.1 flat
  rw [show K-1-2=K-3 by omega] at cutsTwo emitted
  have reflected := cutsTwo.2
  rw [farTwo] at reflected
  rw [lowTwo] at emitted
  have thirdBound := ad.2.2.1 2 (by omega)
  have bitThree := bits (K-3) (by omega)
  omega

theorem growing_sixteen_eleven_small_third
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=16) (second : q 1=11)
    (imageThird : nextColumns q K 2≤8) :
    q 2≠7 ∧ q 2≠8 := by
  have bits := carry_bounded q K ad.2.2.1
  have refHead := (folded_carry_transition q K 0 ad.1 ad.2.2.2.1).2
  simp only [Nat.sub_zero,head] at refHead
  have bitOne := bits (K-1) (by omega)
  have growing : carry q K=1 := by omega
  have lowOne : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
    decide
  have lowTwo : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [second,lowOne]
    decide
  have delayed := folded_delay_update q K 1 (by omega) ad.2.2.2.1
  rw [show K-1-1=K-2 by omega,second] at delayed
  have cutsTwo := folded_carry_transition q K 2 (by omega) ad.2.2.2.1
  rw [show K-1-2=K-3 by omega] at cutsTwo
  have emitted := folded_emission_overflow q K 2 (by omega) growing
  rw [lowTwo] at emitted
  have bitThree := bits (K-3) (by omega)
  constructor
  · intro seven
    have farTwo : carry q (K-2)=0 := by
      have reflected := cutsTwo.2
      rw [seven] at reflected
      omega
    rw [farTwo] at delayed
    rw [seven,delayed] at emitted
    omega
  · intro eight
    have farTwo : carry q (K-2)=0 := by
      have reflected := cutsTwo.2
      rw [eight] at reflected
      omega
    rw [farTwo] at delayed
    rw [eight,delayed] at emitted
    omega

theorem original16_same_previous_third_ranges
    (t L : Nat) (d : Nat → Nat)
    (ht : 110≤t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L=0)
    (hlow : ∀ i,i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hcarry : carry (columnSum g W) W=1)
    (hlater : ∀ u,t-3<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (hentry : IncomingEntryProfiledRun t L 3 W d e g) :
    ((IncomingEntryProfiledRun t L 3 W d e g ∧
      (∀ r count : Nat,t-3=r+3*count → count=0 →
        ∀ s : Nat,r=s+2 → ∀ (p : Nat → Nat) (K : Nat),
          Canonical (orbit 196 s) p K →
          columnSum p K 0=14 → columnSum p K 1=18 →
            columnSum p K 2≠18)) ∧
    (∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ∀ (p : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) p K →
        columnSum p K 0=14 → columnSum p K 1=18 →
        ∀ (w : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (s-1)) w J →
          columnSum w J 0=7 → columnSum w J 1=9 →
          columnSum w J 2≤8)) ∧
    (∀ r count : Nat,t-3=r+3*count → count=0 →
      ∀ s : Nat,r=s+2 → ∀ (p : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) p K →
        columnSum p K 0=14 → columnSum p K 1=18 →
        ∀ (w : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (s-1)) w J →
          columnSum w J 0=7 → columnSum w J 1=9 →
          ∀ (z : Nat → Nat) (R : Nat),
            Canonical (orbit 196 (s-2)) z R →
            ((columnSum z R 0=3 → columnSum z R 1=9 →
                10≤columnSum z R 2 ∧ columnSum z R 2≤14 ∧
                  (columnSum z R 2=14 → carry (columnSum z R) (R-3)=0)) ∧
             (columnSum z R 0=16 → columnSum z R 1=11 →
                columnSum z R 2≠7 ∧ columnSum z R 2≠8))) := by
  have previous := original16_same_previous_seven_third_le_eight t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
  refine ⟨previous,?_⟩
  intro r count clock zero s entryClock p K pCan pHead pSecond w J wCan wHead wSecond z R zCan
  have bound := previous.2 r count clock zero s entryClock p K pCan pHead pSecond
    w J wCan wHead wSecond
  have sourceRoom := (late_prefix_mem (s-2) R z zCan (show 100≤s-2 by omega)).1
  have targetRoom := (late_prefix_mem (s-1) J w wCan (show 100≤s-1 by omega)).1
  have stepClock : step (orbit 196 (s-2))=orbit 196 (s-1) := by
    change orbit 196 ((s-2)+1)=orbit 196 (s-1)
    rw [show (s-2)+1=s-1 by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-2)) (orbit 196 (s-1)) R J z w zCan wCan stepClock
  have imageHead : nextColumns (columnSum z R) R 0=7 :=
    (edge.columns 0 (by omega)).trans wHead
  have imageThird : nextColumns (columnSum z R) R 2≤8 := by
    rw [edge.columns 2 (by omega)]
    exact bound
  have admissible := NormalizationBridge.canonical_admissible _ _ _ zCan
  constructor
  · intro head second
    exact flat_three_nine_small_third (columnSum z R) R admissible sourceRoom
      head second imageHead imageThird
  · intro head second
    exact growing_sixteen_eleven_small_third (columnSum z R) R admissible sourceRoom
      head second imageThird

#print axioms flat_three_nine_small_third
#print axioms growing_sixteen_eleven_small_third
#print axioms original16_same_previous_third_ranges

end Direct196Nongrowth.ThreeEntryElevenCountZeroPreviousThirdRanges
