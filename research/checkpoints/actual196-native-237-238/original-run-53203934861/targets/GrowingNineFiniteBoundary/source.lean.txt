import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
This finite-boundary obstruction uses two supplied admissible rows, their full
growing map, distinct widths, and the genuine ordinary/reflected carry ports.
The two propagation proofs are moved from the Fresh14 coupled future consumer.
The local growing-row adapter is the literal existing original composition of
Foundation emission and delay contracts; it has no manager-specific hypothesis.
No actual event, temporal recurrence, or new row is selected.
-/
namespace P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  have emission := folded_emission_overflow S K i room growing
  have delay := folded_delay_update S K (i-1) (by omega) admissible.2.2.2.1
  have previous : i-1+1=i := by omega
  have inner : K-1-(i-1)=K-i := by omega
  rw [previous,inner] at delay
  rw [mapped i (by omega),delay] at emission
  exact emission

/-- Propagate only while the following source coordinate remains interior. -/
private theorem growing_nine_step
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (_positive : 0<i) (room : i+1<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=0)
    (sourceHigh : carry S (K-i)=1) (targetHigh : carry P (W-i)=1) :
    S (i+1)=9 ∧ P (i+1)=9 ∧ carry S (i+1)=0 ∧
    carry S (K-(i+1))=1 ∧ carry P (W-(i+1))=1 := by
  have sourceIndex : K-1-i=K-(i+1) := by omega
  have targetIndex : W-1-i=W-(i+1) := by omega
  have sourceReverse := (folded_carry_transition S K i (by omega) sAd.2.2.2.1).2
  have targetReverse := (folded_carry_transition P W i (by omega) pAd.2.2.2.1).2
  have sourceNextBit := carry_bounded S K sAd.2.2.1 (K-(i+1)) (by omega)
  have targetNextBit := carry_bounded P W pAd.2.2.1 (W-(i+1)) (by omega)
  rw [sourceIndex,sourceNine,sourceHigh] at sourceReverse
  rw [targetIndex,targetNine,targetHigh] at targetReverse
  have sourceNext : carry S (K-(i+1))=1 := by omega
  have targetNext : carry P (W-(i+1))=1 := by omega
  have lowNext : carry S (i+1)=0 := by
    change (S i+carry S i)/10=0
    rw [sourceNine,sourceLow]
  have previous : (i+1)-1=i := by omega
  have emission := growing_row K W S P sAd width growing mapped
    (i+1) (by omega) room
  rw [previous,sourceNine,sourceNext,lowNext,Nat.add_zero] at emission
  have pair : P (i+1)=S (i+1)%10 := by omega
  have followingReverse := (folded_carry_transition P W (i+1)
    (by omega) pAd.2.2.2.1).2
  have followingBit := carry_bounded P W pAd.2.2.1 (W-1-(i+1)) (by omega)
  rw [targetNext] at followingReverse
  have targetValue : P (i+1)=9 := by omega
  have sourceBound := sAd.2.2.1 (i+1) room
  have sourceValue : S (i+1)=9 := by omega
  exact ⟨sourceValue,targetValue,lowNext,sourceNext,targetNext⟩

/-- Symmetry at the finite source boundary contradicts the supplied head11. -/
theorem growing_nine_zero_one_impossible
    (K W : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (head : S 0=11) (room : 4≤K)
    (sourceNine : S 3=9) (targetNine : P 3=9)
    (sourceLow : carry S 3=0)
    (sourceHigh : carry S (K-3)=1) (targetHigh : carry P (W-3)=1) :
    False := by
  have all : ∀ j,3≤j → j<K →
      S j=9 ∧ P j=9 ∧ carry S j=0 ∧ carry S (K-j)=1 ∧ carry P (W-j)=1 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro lower inside
      by_cases first : j=3
      · subst j
        exact ⟨sourceNine,targetNine,sourceLow,sourceHigh,targetHigh⟩
      · have earlier := ih (j-1) (by omega) (by omega) (by omega)
        have step := growing_nine_step K W (j-1) S P sAd pAd width growing mapped
          (by omega) (by omega) earlier.1 earlier.2.1 earlier.2.2.1
          earlier.2.2.2.1 earlier.2.2.2.2
        have index : j-1+1=j := by omega
        simpa only [index] using step
  have terminal := (all (K-1) (by omega) (by omega)).1
  have reflected := sAd.2.2.2.1 0 sAd.1
  simp only [Nat.sub_zero] at reflected
  omega

#print axioms P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary.growing_nine_zero_one_impossible

end P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
