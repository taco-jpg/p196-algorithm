import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureFifth

/-!
SOURCE_ONLY_NOT_RUN.
The SAME seven supplied future edges cannot coexist with the small
fifth and sixth columns supplied by the1015018 upstream arm.
The small-width case is discharged from the existing carry ports.
No caller width, clock, replacement row, or finite search is introduced.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenSevenOlder
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureFifth

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureSixth

theorem fifth_chain_reflected_one
    (R Q P N A B C : Nat) (smallR : R ≤ 1)
    (bitA : A ≤ 1) (bitB : B ≤ 1) (bitC : C ≤ 1)
    (outQ : Q = R % 10 + (R + A) % 10)
    (outP : P = (Q + 1) % 10 + (Q + B) % 10)
    (outN : N = (P + 1) % 10 + (P + C) % 10)
    (last : N = 7 ∨ N = 16) : A = 1 := by
  have valueQ : Q = 2 * R + A := by omega
  have boundQ : Q ≤ 3 := by omega
  have valueP : P = 2 * Q + 1 + B := by omega
  have boundP : P ≤ 8 := by omega
  have valueN : N = 2 * P + 1 + C := by omega
  rcases last with seven | sixteen <;> omega

private theorem nongrowing_fifth_value
    (a b : Nat → Nat) (LA LB : Nat) (ha : Admissible LA a)
    (edge : PhysicalStep a b LA LB) (fit : 5 ≤ LA)
    (nongrowing : carry a LA = 0) :
    b 4 = (a 4 + carry a 4) % 10 + (a 4 + carry a (LA - 5)) % 10 := by
  have width : LB = LA := by
    simpa only [nextWidth, nongrowing, if_true] using edge.1
  have index : LA - 1 - 4 = LA - 5 := by omega
  have emission := folded_emission_no_overflow a LA 4
    (by omega) ha.2.2.2.1 nongrowing
  exact (edge.2 4 (by omega)).trans
    (by simpa only [index] using emission)

private theorem growing_fifth_value
    (a b : Nat → Nat) (LA LB : Nat) (ha : Admissible LA a)
    (edge : PhysicalStep a b LA LB) (fit : 5 ≤ LA)
    (growing : carry a LA = 1) :
    b 4 = (a 4 + carry a 4) % 10 + (a 3 + carry a (LA - 4)) % 10 := by
  have width : LB = LA + 1 := by
    simpa only [nextWidth, growing, Nat.one_ne_zero, if_false] using edge.1
  have delay := folded_delay_update a LA 3 (by omega) ha.2.2.2.1
  have emission := folded_emission_overflow a LA 4 (by omega) growing
  rw [delay] at emission
  have index : LA - 1 - 3 = LA - 4 := by omega
  exact (edge.2 4 (by omega)).trans
    (by simpa only [index] using emission)

theorem physical_c_one_future_sixth_impossible
    (s r q p n m k h : Nat → Nat)
    (LS LR LQ LP LN LM LK LH : Nat)
    (data : FourteenEighteenNineSeventeenSevenOlderData s r q p n m k h
      LS LR LQ LP LN LM LK LH)
    (thirdS : s 2 = 16) (fourthS : s 3 = 0)
    (lowFourS : carry s 4 = 0) (smallFifthS : s 4 ≤ 1)
    (farFourS : carry s (LS - 4) = 0) (lowFiveS : carry s 5 = 0)
    (smallSixthS : s 5 ≤ 1) (farFiveS : carry s (LS - 5) = 0) :
    False := by
  have fifth := physical_c_one_future_fifth s r q p n m k h
    LS LR LQ LP LN LM LK LH data
  rcases fifth.2 thirdS lowFourS with
    ⟨_selectedD, _selectedBit, _selectedFourthR, _selectedFourthS,
      _zeroChoices, _oneChoices, finalFifth, _fifthM, _fifthK, _fifthH,
      _farFifthM, _farFifthK⟩
  rcases data with ⟨haS, haR, haQ, haP, _haN, _haM, _haK,
    sr, rq, qp, pn, _nm, _mk, _kh, _fitH, _prefixH, _fourthH,
    C, _D, E, bitC, _bitD, bitE, _nonzero, fitS, _widthH,
    _dataK, _dataM, _dataN, dataP, dataQ, dataR, dataS⟩
  rcases dataP with ⟨nongrowingP, _widthPN, _prefixP, _fourthP,
    _lowOneP, _lowTwoP, _lowThreeP, lowFourP,
    _highOneP, _highTwoP, _highThreeP, _highFourP⟩
  rcases dataQ with ⟨nongrowingQ, widthQP, _prefixQ, _fourthQ,
    _lowOneQ, _lowTwoQ, _lowThreeQ, lowFourQ,
    _highOneQ, _highTwoQ, _highThreeQ, _highFourQ⟩
  rcases dataR with ⟨nongrowingR, widthRQ, _prefixR, _fourthR,
    _lowOneR, _lowTwoR, _lowThreeR, lowFourR,
    _highOneR, _highTwoR, _highThreeR, _highFourR⟩
  rcases dataS with ⟨growingS, widthSR, prefixS, lowOneS,
    _lowTwoS, _lowThreeS, _highOneS, _highTwoS⟩
  have oneC : C = 1 := by
    have value := prefixS.2.2.2
    omega
  subst C
  have fitSixS : 6 ≤ LS := by
    by_contra small
    have widthFive : LS = 5 := by omega
    have collision : carry s 1 = 0 := by
      simpa only [widthFive, Nat.reduceSub] using farFourS
    omega
  have fitR : 6 ≤ LR := by omega
  have fitQ : 5 ≤ LQ := by omega
  have fitP : 5 ≤ LP := by omega
  have fifthR := growing_fifth_value s r LS LR haS sr fitS growingS
  have smallR : r 4 ≤ 1 := by
    rw [lowFourS, fourthS, farFourS] at fifthR
    omega
  have fifthQ := nongrowing_fifth_value r q LR LQ haR rq (by omega) nongrowingR
  have fifthP := nongrowing_fifth_value q p LQ LP haQ qp fitQ nongrowingQ
  have fifthN := nongrowing_fifth_value p n LP LN haP pn fitP nongrowingP
  have bitR := carry_bounded r LR haR.2.2.1 (LR - 5) (by omega)
  have bitQ := carry_bounded q LQ haQ.2.2.1 (LQ - 5) (by omega)
  have bitP := carry_bounded p LP haP.2.2.1 (LP - 5) (by omega)
  have reflectedOne : carry r (LR - 5) = 1 :=
    fifth_chain_reflected_one (r 4) (q 4) (p 4) (n 4)
      (carry r (LR - 5)) (carry q (LQ - 5)) (carry p (LP - 5))
      smallR bitR bitQ bitP
      (by simpa only [lowFourR, Nat.add_zero] using fifthQ)
      (by simpa only [lowFourQ] using fifthP)
      (by simpa only [lowFourP] using fifthN) finalFifth
  have sixthDelay := folded_delay_update s LS 4 (by omega) haS.2.2.2.1
  have sixthEmission := folded_emission_overflow s LS 5 (by omega) growingS
  rw [sixthDelay] at sixthEmission
  have fifthIndex : LS - 1 - 4 = LS - 5 := by omega
  have sixthR : r 5 =
      (s 5 + carry s 5) % 10 + (s 4 + carry s (LS - 5)) % 10 :=
    (sr.2 5 (by omega)).trans
      (by simpa only [fifthIndex] using sixthEmission)
  have smallSixthR : r 5 ≤ 2 := by
    rw [lowFiveS, farFiveS] at sixthR
    omega
  have transition := folded_carry_transition r LR 5 (by omega) haR.2.2.2.1
  have sixthIndex : LR - 1 - 5 = LR - 6 := by omega
  have highSixth : carry r (LR - 5) =
      (r 5 + carry r (LR - 6)) / 10 := by
    simpa only [sixthIndex] using transition.2
  have bitSixth := carry_bounded r LR haR.2.2.1 (LR - 6) (by omega)
  omega

end Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureSixth
