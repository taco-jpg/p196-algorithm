import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. Original double guard transported across one neutral nine. -/
namespace P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (DoubleLowGuard)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem nongrowing_zero_four_nine_guard_fifth_gap
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 6≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4) (nine : B 4=9)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    B 5=9 ∨ 14≤B 5 := by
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

  have lowFive : carry B 5=0 := by
    simpa only [nine,lowFour] using
      (folded_carry_transition B L 4 (by omega) ad.2.2.2.1).1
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

  have cutFour : L-1-4=L-5 := by omega
  have innerBit := carry_bounded B L ad.2.2.1 (L-5) (by omega)
  have reverseFour := (folded_carry_transition B L 4 (by omega) ad.2.2.2.1).2
  rw [cutFour,nine,reflectedOne] at reverseFour
  have reflectedFive : carry B (L-5)=1 := by omega
  have nextFourth : nextColumns B L 4=9 := by
    simpa only [cutFour,nine,lowFour,reflectedFive] using
      folded_emission_no_overflow B L 4 (by omega) ad.2.2.2.1 flat
  have nextInnerBit := carry_bounded (nextColumns B L) L nextAd.2.2.1 (L-5) (by omega)
  have nextReverseFour := (folded_carry_transition (nextColumns B L) L
    4 (by omega) nextAd.2.2.2.1).2
  rw [cutFour,nextFourth,nextReflectedOne] at nextReverseFour
  have nextReflectedFive : carry (nextColumns B L) (L-5)=1 := by omega
  have cutFive : L-1-5=L-6 := by omega
  have sixthBit := carry_bounded B L ad.2.2.1 (L-6) (by omega)
  have reverseFive := (folded_carry_transition B L 5 (by omega) ad.2.2.2.1).2
  rw [cutFive,reflectedFive] at reverseFive
  have lower : 9≤B 5 := by omega
  by_cases fifthNine : B 5=9
  · exact Or.inl fifthNine
  · right
    apply Classical.byContradiction
    intro notLarge
    have interval : 10≤B 5 ∧ B 5≤13 := by omega
    have nextFifth := folded_emission_no_overflow B L 5
      (by omega) ad.2.2.2.1 flat
    rw [cutFive,lowFive,Nat.add_zero] at nextFifth
    have nextFifthBound : nextColumns B L 5≤7 := by omega
    have nextSixthBit :=
      carry_bounded (nextColumns B L) L nextAd.2.2.1 (L-6) (by omega)
    have nextReverseFive := (folded_carry_transition (nextColumns B L) L
      5 (by omega) nextAd.2.2.2.1).2
    rw [cutFive,nextReflectedFive] at nextReverseFive
    omega

#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap

end P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard
