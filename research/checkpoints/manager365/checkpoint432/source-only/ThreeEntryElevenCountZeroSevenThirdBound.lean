import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroEighteenTerminal

/- SOURCE_ONLY_UNCOMPILED.
Apply the exact terminal141818 exclusion to the SAME canonical predecessor
of a supplied1418 row. The entire earlier original16 conclusion remains
first. No new incoming premise, selected clock, or global closure. -/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroSevenThirdBound

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenCountZeroEighteenTerminal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem flat_seven_nine_second_eighteen
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=7) (second : q 1=9)
    (imageSecond : nextColumns q K 1=18) :
    q 2≤9 ∧ (q 2=9 → nextColumns q K 2=18) := by
  have bits := carry_bounded q K ad.2.2.1
  have headReflected := (folded_carry_transition q K 0 ad.1 ad.2.2.2.1).2
  simp only [Nat.sub_zero,head] at headReflected
  have firstBit := bits (K-1) (by omega)
  have flat : carry q K=0 := by omega
  have lowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
    decide
  have lowTwo : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,lowOne]
    decide
  have one := folded_emission_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
  rw [show K-1-1=K-2 by omega,second,lowOne,imageSecond] at one
  have secondBit := bits (K-2) (by omega)
  have farTwo : carry q (K-2)=0 := by omega
  have cutsTwo := folded_carry_transition q K 2 (by omega) ad.2.2.2.1
  have two := folded_emission_no_overflow q K 2 (by omega) ad.2.2.2.1 flat
  rw [show K-1-2=K-3 by omega] at cutsTwo two
  have reflected := cutsTwo.2
  rw [farTwo] at reflected
  have bound : q 2≤9 := by omega
  refine ⟨bound,?_⟩
  intro nine
  have farThree : carry q (K-3)=0 := by
    rw [nine] at reflected
    omega
  rw [nine,lowTwo,farThree] at two
  omega

theorem original16_same_previous_seven_third_le_eight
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
    (IncomingEntryProfiledRun t L 3 W d e g ∧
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
          columnSum w J 2≤8) := by
  have previous := original16_three_entry_no_141818 t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
  refine ⟨previous,?_⟩
  intro r count clock zero s entryClock p K pCan pHead pSecond w J wCan wHead wSecond
  have time : 100≤s-1 := by omega
  have sourceRoom := (late_prefix_mem (s-1) J w wCan time).1
  have targetRoom := (late_prefix_mem s K p pCan (show 100≤s by omega)).1
  have stepClock : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 ((s-1)+1)=orbit 196 s
    rw [show (s-1)+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w p wCan pCan stepClock
  have emittedSecond : nextColumns (columnSum w J) J 1=18 :=
    (edge.columns 1 (by omega)).trans pSecond
  have restriction := flat_seven_nine_second_eighteen (columnSum w J) J
    (NormalizationBridge.canonical_admissible _ _ _ wCan)
    sourceRoom wHead wSecond emittedSecond
  have notNine : columnSum w J 2≠9 := by
    intro nine
    have third : columnSum p K 2=18 :=
      (edge.columns 2 (by omega)).symm.trans (restriction.2 nine)
    exact previous.2 r count clock zero s entryClock p K pCan pHead pSecond third
  omega

#print axioms flat_seven_nine_second_eighteen
#print axioms original16_same_previous_seven_third_le_eight

end Direct196Nongrowth.ThreeEntryElevenCountZeroSevenThirdBound
