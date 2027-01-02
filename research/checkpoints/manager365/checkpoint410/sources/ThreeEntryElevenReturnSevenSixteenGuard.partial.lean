import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteen
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
A reusable consequence of the original two-layer guard at the actual
second column. It retains the real nextColumns row and its reflected carry.
This is a prerequisite for the SAME seven/sixteen endpoint consumer,
not a new raw C12 premise or a whole low-three exclusion.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem nine_second_guard_next_high
    (L : Nat) (B : Nat → Nat)
    (bAd : Admissible L B) (bFlat : carry B L=0)
    (room : 3<L) (headTwo : B 0=2) (oneOne : B 1=1)
    (secondNine : B 2=9)
    (atGuard : DoubleLowGuard (B 2)
      (carry B 2+carry B (L-3))
      (carry (nextColumns B L) 2+carry (nextColumns B L) (L-3))) :
    carry B (L-3)=1 ∧ carry (nextColumns B L) (L-3)=1 ∧
      9≤nextColumns B L 3 := by
  let C := nextColumns B L
  have nextAd := NormalizationBridge.admissible_next B L bAd
  have nextSize : nextWidth B L=L := by
    simp only [nextWidth,bFlat,if_pos]
  have cAd : Admissible L C := by
    rw [nextSize] at nextAd
    exact nextAd
  have bBits := carry_bounded B L bAd.2.2.1
  have cBits := carry_bounded C L cAd.2.2.1
  have bZero : carry B 0=0 := rfl
  have bStepZero := (folded_carry_transition B L 0 (by omega)
    bAd.2.2.2.1).1
  have bStepOne := (folded_carry_transition B L 1 (by omega)
    bAd.2.2.2.1).1
  have bLowOne : carry B 1=0 := by omega
  have bLowTwo : carry B 2=0 := by omega
  have emittedZero := folded_emission_no_overflow B L 0 (by omega)
    bAd.2.2.2.1 bFlat
  have emittedOne := folded_emission_no_overflow B L 1 (by omega)
    bAd.2.2.2.1 bFlat
  have indexZero : L-1-0=L-1 := by omega
  have indexOne : L-1-1=L-2 := by omega
  rw [indexZero] at emittedZero
  rw [indexOne] at emittedOne
  change C 0=(B 0+carry B 0)%10+(B 0+carry B (L-1))%10
    at emittedZero
  change C 1=(B 1+carry B 1)%10+(B 1+carry B (L-2))%10
    at emittedOne
  have bHighOneBound := bBits (L-1) (by omega)
  have bHighTwoBound := bBits (L-2) (by omega)
  have cZeroBound : C 0≤5 := by omega
  have cOneBound : C 1≤3 := by omega
  have cZero : carry C 0=0 := rfl
  have cStepZero := (folded_carry_transition C L 0 (by omega)
    cAd.2.2.2.1).1
  have cStepOne := (folded_carry_transition C L 1 (by omega)
    cAd.2.2.2.1).1
  have cLowOne : carry C 1=0 := by omega
  have cLowTwo : carry C 2=0 := by omega
  have bHighBound := bBits (L-3) (by omega)
  have cHighBound := cBits (L-3) (by omega)
  change DoubleLowGuard (B 2)
    (carry B 2+carry B (L-3))
    (carry C 2+carry C (L-3)) at atGuard
  rw [secondNine,bLowTwo,cLowTwo] at atGuard
  unfold DoubleLowGuard at atGuard
  have bHigh : carry B (L-3)=1 := by omega
  have cHigh : carry C (L-3)=1 := by omega
  have cReverse := (folded_carry_transition C L 3 room
    cAd.2.2.2.1).2
  have reflectedIndex : L-1-3=L-4 := by omega
  rw [reflectedIndex] at cReverse
  have cNextBound := cBits (L-4) (by omega)
  have cThirdLower : 9≤C 3 := by omega
  exact ⟨bHigh,cHigh,cThirdLower⟩

end Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard
