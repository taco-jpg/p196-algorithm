import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED.
The original two-row reflected boundary propagates across any literal
neutral-nine interval on the same B and next B.
-/
namespace P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (DoubleLowGuard)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem zero_four_guard_boundary
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 4≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    carry B 4=0 ∧ carry B (L-4)=1 ∧
      carry (nextColumns B L) (L-4)=1 := by
  have nextAd := NormalizationBridge.admissible_next B L ad
  have nextRoom : nextWidth B L=L := by
    unfold nextWidth
    exact if_pos flat
  rw [nextRoom] at nextAd
  have lowBit := carry_bounded B L ad.2.2.1 2 (by omega)
  have lowStep := (folded_carry_transition B L 2 (by omega) ad.2.2.2.1).1
  rw [zero] at lowStep
  have lowThree : carry B 3=0 := by
    change (B 2+carry B 2)/10=0
    rw [zero]
    omega
  have lowFour : carry B 4=0 := by
    simpa only [four,lowThree] using
      (folded_carry_transition B L 3 (by omega) ad.2.2.2.1).1

  have secondHighBit := carry_bounded B L ad.2.2.1 (L-1-2) (by omega)
  have nextSecond := folded_emission_no_overflow B L 2
    (by omega) ad.2.2.2.1 flat
  rw [zero] at nextSecond
  have nextSecondBound : nextColumns B L 2≤2 := by omega
  have nextLowBit := carry_bounded (nextColumns B L) L nextAd.2.2.1 2 (by omega)
  have nextLowStep := (folded_carry_transition (nextColumns B L) L
    2 (by omega) nextAd.2.2.2.1).1
  have nextLowThree : carry (nextColumns B L) 3=0 := by
    change (nextColumns B L 2+carry (nextColumns B L) 2)/10=0
    omega

  have cutThree : L-1-3=L-4 := by omega
  have reflectedBit := carry_bounded B L ad.2.2.1 (L-4) (by omega)
  have nextReflectedBit :=
    carry_bounded (nextColumns B L) L nextAd.2.2.1 (L-4) (by omega)
  have actualGuard : DoubleLowGuard 4 (carry B (L-4))
      (carry (nextColumns B L) (L-4)) := by
    simpa only [four,cutThree,lowThree,nextLowThree,Nat.zero_add] using guarded
  have reflectedOne : carry B (L-4)=1 := by
    unfold DoubleLowGuard at actualGuard
    omega
  have nextReflectedOne : carry (nextColumns B L) (L-4)=1 := by
    unfold DoubleLowGuard at actualGuard
    omega

  exact ⟨lowFour,reflectedOne,nextReflectedOne⟩

theorem nongrowing_neutral_boundary_step
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n<L)
    (flat : carry B L=0) (nine : B n=9)
    (low : carry B n=0) (high : carry B (L-n)=1)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    carry B (n+1)=0 ∧ carry B (L-(n+1))=1 ∧
      nextColumns B L n=9 ∧
      carry (nextColumns B L) (L-(n+1))=1 := by
  have nextAd := NormalizationBridge.admissible_next B L ad
  have width : nextWidth B L=L := by
    unfold nextWidth
    exact if_pos flat
  rw [width] at nextAd
  have cut : L-1-n=L-(n+1) := by omega
  have innerBit := carry_bounded B L ad.2.2.1 (L-(n+1)) (by omega)
  have reverse := (folded_carry_transition B L n room ad.2.2.2.1).2
  rw [cut,nine,high] at reverse
  have innerOne : carry B (L-(n+1))=1 := by omega
  have nextNine : nextColumns B L n=9 := by
    simpa only [cut,nine,low,innerOne] using
      folded_emission_no_overflow B L n room ad.2.2.2.1 flat
  have nextInnerBit := carry_bounded (nextColumns B L) L
    nextAd.2.2.1 (L-(n+1)) (by omega)
  have nextReverse := (folded_carry_transition (nextColumns B L) L
    n room nextAd.2.2.2.1).2
  rw [cut,nextNine,nextHigh] at nextReverse
  have nextInnerOne : carry (nextColumns B L) (L-(n+1))=1 := by omega
  have lowNext : carry B (n+1)=0 := by
    simpa only [nine,low] using
      (folded_carry_transition B L n room ad.2.2.2.1).1
  exact ⟨lowNext,innerOne,nextNine,nextInnerOne⟩

theorem nongrowing_reflected_boundary_gap
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n<L)
    (flat : carry B L=0)
    (low : carry B n=0) (high : carry B (L-n)=1)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    B n=9 ∨ 14≤B n := by
  have nextAd := NormalizationBridge.admissible_next B L ad
  have width : nextWidth B L=L := by
    unfold nextWidth
    exact if_pos flat
  rw [width] at nextAd
  have cut : L-1-n=L-(n+1) := by omega
  have innerBit := carry_bounded B L ad.2.2.1 (L-(n+1)) (by omega)
  have reverse := (folded_carry_transition B L n room ad.2.2.2.1).2
  rw [cut,high] at reverse
  have lower : 9≤B n := by omega
  by_cases neutral : B n=9
  · exact Or.inl neutral
  · right
    apply Classical.byContradiction
    intro notLarge
    have interval : 10≤B n ∧ B n≤13 := by omega
    have emission := folded_emission_no_overflow B L n room ad.2.2.2.1 flat
    rw [cut,low,Nat.add_zero] at emission
    have nextBound : nextColumns B L n≤7 := by omega
    have nextInnerBit := carry_bounded (nextColumns B L) L
      nextAd.2.2.1 (L-(n+1)) (by omega)
    have nextReverse := (folded_carry_transition (nextColumns B L) L
      n room nextAd.2.2.2.1).2
    rw [cut,nextHigh] at nextReverse
    omega

theorem nongrowing_zero_four_neutral_run_guard
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 4+n<L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3)))
    (neutral : ∀ j,4≤j → j<4+n → B j=9) :
    carry B (4+n)=0 ∧ carry B (L-(4+n))=1 ∧
      carry (nextColumns B L) (L-(4+n))=1 ∧
      (B (4+n)=9 ∨ 14≤B (4+n)) := by
  have initial := zero_four_guard_boundary L B ad (by omega) flat zero four guarded
  have transport : ∀ m : Nat,4+m<L →
      (∀ j,4≤j → j<4+m → B j=9) →
      carry B (4+m)=0 ∧ carry B (L-(4+m))=1 ∧
        carry (nextColumns B L) (L-(4+m))=1 := by
    intro m
    induction m with
    | zero =>
        intro _room _neutral
        simpa only [Nat.add_zero] using initial
    | succ m ih =>
        intro mRoom mNeutral
        have previous := ih (by omega)
          (by intro j lower upper; exact mNeutral j lower (by omega))
        have stepped := nongrowing_neutral_boundary_step
          L (4+m) B ad (by omega) flat
          (mNeutral (4+m) (by omega) (by omega))
          previous.1 previous.2.1 previous.2.2
        have nextBoundary :
            carry B (4+m+1)=0 ∧ carry B (L-(4+m+1))=1 ∧
              carry (nextColumns B L) (L-(4+m+1))=1 :=
          ⟨stepped.1,stepped.2.1,stepped.2.2.2⟩
        have normal : 4+m+1=4+Nat.succ m := by omega
        simpa only [normal] using nextBoundary
  have boundary := transport n room neutral
  have gap := nongrowing_reflected_boundary_gap
    L (4+n) B ad room flat boundary.1 boundary.2.1 boundary.2.2
  exact ⟨boundary.1,boundary.2.1,boundary.2.2,gap⟩

#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.zero_four_guard_boundary
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_neutral_boundary_step
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_reflected_boundary_gap
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard

end P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard
