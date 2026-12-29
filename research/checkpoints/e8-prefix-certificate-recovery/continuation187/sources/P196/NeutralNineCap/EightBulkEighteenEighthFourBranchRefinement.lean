import P196.NeutralNineCap.EightBulkEighteenFourBranchRefinement
import P196.NeutralNineCap.EightBulkEighteenEighthCarryRefinement

/-! Correlated seventh/eighth restrictions on the SAME returning trace.
This module only composes the exact prospective four-branch theorem with
the unchanged eighth-carry profile. It introduces no finite enumeration,
new row transport, accepted-provider replay, or realizability assertion.
Width at least eight and the complete supplied phase-nine last six remain
explicit. The first endpoint keeps fifth-low12=0 explicit; the second
uses the four-branch provider's Q13 discharge.
SOURCE_ONLY_UNCOMPILED. Every pending provider remains prospective.
-/
namespace NeutralNineCap.EightBulkEighteenEighthFourBranchRefinement

open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineSeventhProfile
open NeutralNineCap.EightBulkEighteenSeventhRefinement
open NeutralNineCap.EightBulkEighteenFourBranchRefinement
open NeutralNineCap.EightBulkEighteenEighthCarryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- p,ell are the actual phase-nine seventh cell and low inlet.
C,s are the actual phase-eleven sixth cell and low inlet.
q,a,b,c are the actual phase-nine eighth cell, eighth low9/10,
and seventh low11. No listed branch is asserted realizable. -/
def EighteenEighthFourBranchProfile
    (p ell C s q a b c : Nat) : Prop :=
  q≤18 ∧ a≤1 ∧ b≤1 ∧ c≤1 ∧
  ((p=0 ∧ ell=1 ∧ C=10 ∧
      (q=9 → b=1 ∨ c=1) ∧
      (q=14 → a=0 ∨ b=1 ∨ c=1)) ∨
   (p=1 ∧ ell=1 ∧ C=12 ∧ s=1 ∧ TwelveOneEighthProfile q a b c) ∨
   (p=5 ∧ ell=0 ∧ C=10 ∧ (q=9 → c=1)) ∨
   (p=6 ∧ ell=0 ∧ C=12 ∧ s=1 ∧ TwelveSixEighthProfile q a))

private theorem combine_profiles
    (p ell C s q a b c : Nat)
    (four : EighteenFourBranchProfile p ell C s)
    (eighth : EighthCarryProfile p ell q a b c s) :
    EighteenEighthFourBranchProfile p ell C s q a b c := by
  rcases eighth with ⟨hq,ha,hb,hc,r1,r6,r0,r5⟩
  refine ⟨hq,ha,hb,hc,?_⟩
  rcases four with h0 | h1 | h5 | h6
  · rcases h0 with ⟨hp,hell,hC⟩
    rcases r0 ⟨hp,hell⟩ with ⟨q9,q14⟩
    exact Or.inl ⟨hp,hell,hC,q9,q14⟩
  · rcases h1 with ⟨hp,hell,hC,hs⟩
    rcases r1 ⟨hp,hell⟩ with ⟨_,_,_,_,sharp⟩
    exact Or.inr (Or.inl ⟨hp,hell,hC,hs,sharp hs⟩)
  · rcases h5 with ⟨hp,hell,hC⟩
    exact Or.inr (Or.inr (Or.inl ⟨hp,hell,hC,r5 ⟨hp,hell⟩⟩))
  · rcases h6 with ⟨hp,hell,hC,hs⟩
    rcases r6 ⟨hp,hell⟩ with ⟨_,_,_,sharp⟩
    exact Or.inr (Or.inr (Or.inr ⟨hp,hell,hC,hs,sharp hs⟩))

/-- The complete four-branch/eighth profile with actual fifth-low12=0
retained as an explicit premise. -/
theorem returning_phase_nine_eighteen_eighth_four_branches_of_zero_next
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (hzero : fifthLastLowAtTwelveQ18 k R=0) :
    EighteenEighthFourBranchProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R)
      (capCell k R 9 8) (eighthLastLowAtNine k R)
      (eighthLastLowAtTen k R) (seventhLastLowAtEleven k R) := by
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤8) hw
  have four := returning_phase_nine_ten_eighteen_four_branches_of_zero_next
    k R hk h hw7 ha hb hc hd hy hq hzero
  have eighth := returning_phase_nine_eighteen_eighth_carry_restrictions
    k R hk h hw ha hb hc hd hy hq
  exact combine_profiles _ _ _ _ _ _ _ _ four eighth

/-- The prospective Q13 discharge in the four-branch provider supplies
the SAME actual fifth-low12-zero fact and the complete eighth profile. -/
theorem returning_phase_nine_eighteen_eighth_four_branches
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    fifthLastLowAtTwelveQ18 k R=0 ∧
    EighteenEighthFourBranchProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R)
      (capCell k R 9 8) (eighthLastLowAtNine k R)
      (eighthLastLowAtTen k R) (seventhLastLowAtEleven k R) := by
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤8) hw
  rcases returning_phase_nine_ten_eighteen_four_branches
      k R hk h hw7 ha hb hc hd hy hq with ⟨hzero,four⟩
  have eighth := returning_phase_nine_eighteen_eighth_carry_restrictions
    k R hk h hw ha hb hc hd hy hq
  exact ⟨hzero,combine_profiles _ _ _ _ _ _ _ _ four eighth⟩

#print axioms returning_phase_nine_eighteen_eighth_four_branches_of_zero_next
#print axioms returning_phase_nine_eighteen_eighth_four_branches
end NeutralNineCap.EightBulkEighteenEighthFourBranchRefinement
