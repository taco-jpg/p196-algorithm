import P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonFixedSixth
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
import P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen

/-! SOURCE_ONLY_UNCOMPILED.
The complete prior twelve-input S12 result and SAME final witnesses are retained.
The general-start neutral-nine obstruction fixes reflectedF6=1, hence E5=18. -/
namespace P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonEighteen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12IncomingFourth
open P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTen
open P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTwelve
open P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
open P196.Direct196Nongrowth.Earlier000S12ActualFifthRemainingPorts
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
open P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta
open P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
open P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual
open P196.Direct196Nongrowth.Earlier000S12OlderZeroFifthHistory
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth
open P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000


open P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonSixth
open P196.Direct196Nongrowth.Earlier000SixteenOneSixth
open P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth


open P196.Direct196Nongrowth.Earlier000S12SixteenZeroEpsilon
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonNeutralNineObstruction
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonEightSixth


open P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonFixedSixth
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthEighteen

private theorem fifteen_not_nine (x : Nat) (h : x = 15) : x ≠ 9 := by omega

theorem actual196_s12_zero_epsilon_eighteen
    (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    (((((((((((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)))) ∧
    ((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a)) ∧ columnSum d H 4 ≠ 10) ∧ columnSum d H 4 ≠ 12) ∧
  ∃ r R c C e K,
    (Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
    columnSum d H 4 ≠ 14 ∧
    (∃ r R c C e K,
      ((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      2 ≤ t - 3 ∧ 7 ≤ K ∧
      ∃ f M p J,
        (Canonical (orbit 196 (t - 4)) f M ∧
        Admissible M (columnSum f M) ∧ M = K ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        (carry (columnSum f M) M = 0 ∧ nextWidth (columnSum f M) M = M ∧
      (columnSum f M) 0 = 6 ∧ (columnSum f M) 1 = 9 ∧ (columnSum f M) 2 = 3+4*(carry (columnSum e K) (K - 2)) ∧
      (columnSum f M) 3 = 1+5*(carry (columnSum e K) (K - 3))+10*(carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) 1 = 0 ∧ carry (columnSum f M) 2 = 0 ∧ carry (columnSum f M) 3 = 0 ∧
      carry (columnSum f M) 4 = (carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) (M-1) = 0 ∧ carry (columnSum f M) (M-2) = 0 ∧
      carry (columnSum f M) (M-3) = (carry (columnSum e K) (K - 2)) ∧ carry (columnSum f M) (M-4) = 1-(carry (columnSum e K) (K - 3))) ∧
        Canonical (orbit 196 (t - 5)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = M ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = M ∧
        (∀ i, i < M → nextColumns (columnSum p J) J i = columnSum f M i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = K ∧
        (∀ i, i < K → (iterPairs (columnSum p J) J 2).2 i = columnSum e K i)) ∧
        ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) → ZeroFifthIncomingPorts (columnSum f M) M (carry (columnSum e K) (K - 2))))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      2 ≤ t - 3 ∧ 7 ≤ K ∧
      ∃ f M p J,
        ((Canonical (orbit 196 (t - 4)) f M ∧
        Admissible M (columnSum f M) ∧ M = K ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        (carry (columnSum f M) M = 0 ∧ nextWidth (columnSum f M) M = M ∧
      (columnSum f M) 0 = 6 ∧ (columnSum f M) 1 = 9 ∧ (columnSum f M) 2 = 3+4*(carry (columnSum e K) (K - 2)) ∧
      (columnSum f M) 3 = 1+5*(carry (columnSum e K) (K - 3))+10*(carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) 1 = 0 ∧ carry (columnSum f M) 2 = 0 ∧ carry (columnSum f M) 3 = 0 ∧
      carry (columnSum f M) 4 = (carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) (M-1) = 0 ∧ carry (columnSum f M) (M-2) = 0 ∧
      carry (columnSum f M) (M-3) = (carry (columnSum e K) (K - 2)) ∧ carry (columnSum f M) (M-4) = 1-(carry (columnSum e K) (K - 3))) ∧
        Canonical (orbit 196 (t - 5)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = M ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = M ∧
        (∀ i, i < M → nextColumns (columnSum p J) J i = columnSum f M i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = K ∧
        (∀ i, i < K → (iterPairs (columnSum p J) J 2).2 i = columnSum e K i)) ∧
        ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) → ZeroFifthIncomingPorts (columnSum f M) M (carry (columnSum e K) (K - 2)))) ∧
      ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) →
        carry (columnSum e K) (K - 2) = 0 →
          SixNineZeroThetaGrowingPorts (columnSum p J) J 0 ∧
          ZeroFifthIncomingPorts (columnSum f M) M 0 ∧
          (columnSum f M 5 = 8 ∨ columnSum f M 5 = 9) ∧
          ((columnSum f M 5 = 8 ∧
              (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18)) ∨
            (columnSum f M 5 = 9 ∧ carry (columnSum f M) (M - 6) = 0 ∧
              columnSum e K 5 = 9)) ∧
          (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9)) ∧
      (columnSum d H 4 = 15 → carry (columnSum e K) (K - 2) = 1))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      2 ≤ t - 3 ∧ 7 ≤ K ∧
      ∃ f M p J,
        ((Canonical (orbit 196 (t - 4)) f M ∧
        Admissible M (columnSum f M) ∧ M = K ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        (carry (columnSum f M) M = 0 ∧ nextWidth (columnSum f M) M = M ∧
      (columnSum f M) 0 = 6 ∧ (columnSum f M) 1 = 9 ∧ (columnSum f M) 2 = 3+4*(carry (columnSum e K) (K - 2)) ∧
      (columnSum f M) 3 = 1+5*(carry (columnSum e K) (K - 3))+10*(carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) 1 = 0 ∧ carry (columnSum f M) 2 = 0 ∧ carry (columnSum f M) 3 = 0 ∧
      carry (columnSum f M) 4 = (carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) (M-1) = 0 ∧ carry (columnSum f M) (M-2) = 0 ∧
      carry (columnSum f M) (M-3) = (carry (columnSum e K) (K - 2)) ∧ carry (columnSum f M) (M-4) = 1-(carry (columnSum e K) (K - 3))) ∧
        Canonical (orbit 196 (t - 5)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = M ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = M ∧
        (∀ i, i < M → nextColumns (columnSum p J) J i = columnSum f M i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = K ∧
        (∀ i, i < K → (iterPairs (columnSum p J) J 2).2 i = columnSum e K i)) ∧
        ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) → ZeroFifthIncomingPorts (columnSum f M) M (carry (columnSum e K) (K - 2)))) ∧
      ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) →
        carry (columnSum e K) (K - 2) = 0 →
          SixNineZeroThetaGrowingPorts (columnSum p J) J 0 ∧
          ZeroFifthIncomingPorts (columnSum f M) M 0 ∧
          (columnSum f M 5 = 8 ∨ columnSum f M 5 = 9) ∧
          ((columnSum f M 5 = 8 ∧
              (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18)) ∨
            (columnSum f M 5 = 9 ∧ carry (columnSum f M) (M - 6) = 0 ∧
              columnSum e K 5 = 9)) ∧
          (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9)) ∧
      (columnSum d H 4 = 15 → carry (columnSum e K) (K - 2) = 1) ∧
      (columnSum d H 4 = 16 → carry (columnSum e K) (K - 2) = 0))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      2 ≤ t - 3 ∧ 7 ≤ K ∧
      ∃ f M p J,
        ((Canonical (orbit 196 (t - 4)) f M ∧
        Admissible M (columnSum f M) ∧ M = K ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        (carry (columnSum f M) M = 0 ∧ nextWidth (columnSum f M) M = M ∧
      (columnSum f M) 0 = 6 ∧ (columnSum f M) 1 = 9 ∧ (columnSum f M) 2 = 3+4*(carry (columnSum e K) (K - 2)) ∧
      (columnSum f M) 3 = 1+5*(carry (columnSum e K) (K - 3))+10*(carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) 1 = 0 ∧ carry (columnSum f M) 2 = 0 ∧ carry (columnSum f M) 3 = 0 ∧
      carry (columnSum f M) 4 = (carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) (M-1) = 0 ∧ carry (columnSum f M) (M-2) = 0 ∧
      carry (columnSum f M) (M-3) = (carry (columnSum e K) (K - 2)) ∧ carry (columnSum f M) (M-4) = 1-(carry (columnSum e K) (K - 3))) ∧
        Canonical (orbit 196 (t - 5)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = M ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = M ∧
        (∀ i, i < M → nextColumns (columnSum p J) J i = columnSum f M i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = K ∧
        (∀ i, i < K → (iterPairs (columnSum p J) J 2).2 i = columnSum e K i)) ∧
        ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) → ZeroFifthIncomingPorts (columnSum f M) M (carry (columnSum e K) (K - 2)))) ∧
      ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) →
        carry (columnSum e K) (K - 2) = 0 →
          SixNineZeroThetaGrowingPorts (columnSum p J) J 0 ∧
          ZeroFifthIncomingPorts (columnSum f M) M 0 ∧
          (columnSum f M 5 = 8 ∨ columnSum f M 5 = 9) ∧
          ((columnSum f M 5 = 8 ∧
              (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18)) ∨
            (columnSum f M 5 = 9 ∧ carry (columnSum f M) (M - 6) = 0 ∧
              columnSum e K 5 = 9)) ∧
          (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9)) ∧
      (columnSum d H 4 = 15 → carry (columnSum e K) (K - 2) = 1) ∧
      (columnSum d H 4 = 16 → carry (columnSum e K) (K - 2) = 0) ∧
      (columnSum d H 4 = 16 →
        columnSum f M 5 = 8 ∧
        (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18) ∧
        (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9) ∧
        carry (columnSum p J) (J - 4) = 1 ∧
        columnSum p J 4 = 18 ∧ carry (columnSum p J) 5 = 1 ∧
        columnSum p J 5 = 9 ∧ carry (columnSum p J) (J - 5) = 0 ∧
        carry (columnSum p J) (J - 6) = 0 ∧ carry (columnSum p J) 6 = 1))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      2 ≤ t - 3 ∧ 7 ≤ K ∧
      ∃ f M p J,
        ((Canonical (orbit 196 (t - 4)) f M ∧
        Admissible M (columnSum f M) ∧ M = K ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        (carry (columnSum f M) M = 0 ∧ nextWidth (columnSum f M) M = M ∧
      (columnSum f M) 0 = 6 ∧ (columnSum f M) 1 = 9 ∧ (columnSum f M) 2 = 3+4*(carry (columnSum e K) (K - 2)) ∧
      (columnSum f M) 3 = 1+5*(carry (columnSum e K) (K - 3))+10*(carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) 1 = 0 ∧ carry (columnSum f M) 2 = 0 ∧ carry (columnSum f M) 3 = 0 ∧
      carry (columnSum f M) 4 = (carry (columnSum e K) (K - 2)) ∧
      carry (columnSum f M) (M-1) = 0 ∧ carry (columnSum f M) (M-2) = 0 ∧
      carry (columnSum f M) (M-3) = (carry (columnSum e K) (K - 2)) ∧ carry (columnSum f M) (M-4) = 1-(carry (columnSum e K) (K - 3))) ∧
        Canonical (orbit 196 (t - 5)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = M ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = M ∧
        (∀ i, i < M → nextColumns (columnSum p J) J i = columnSum f M i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = K ∧
        (∀ i, i < K → (iterPairs (columnSum p J) J 2).2 i = columnSum e K i)) ∧
        ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) → ZeroFifthIncomingPorts (columnSum f M) M (carry (columnSum e K) (K - 2)))) ∧
      ((columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) →
        carry (columnSum e K) (K - 2) = 0 →
          SixNineZeroThetaGrowingPorts (columnSum p J) J 0 ∧
          ZeroFifthIncomingPorts (columnSum f M) M 0 ∧
          (columnSum f M 5 = 8 ∨ columnSum f M 5 = 9) ∧
          ((columnSum f M 5 = 8 ∧
              (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18)) ∨
            (columnSum f M 5 = 9 ∧ carry (columnSum f M) (M - 6) = 0 ∧
              columnSum e K 5 = 9)) ∧
          (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9)) ∧
      (columnSum d H 4 = 15 → carry (columnSum e K) (K - 2) = 1) ∧
      (columnSum d H 4 = 16 → carry (columnSum e K) (K - 2) = 0) ∧
      (columnSum d H 4 = 16 →
        columnSum f M 5 = 8 ∧
        (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18) ∧
        (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9) ∧
        carry (columnSum p J) (J - 4) = 1 ∧
        columnSum p J 4 = 18 ∧ carry (columnSum p J) 5 = 1 ∧
        columnSum p J 5 = 9 ∧ carry (columnSum p J) (J - 5) = 0 ∧
        carry (columnSum p J) (J - 6) = 0 ∧ carry (columnSum p J) 6 = 1) ∧
      (columnSum d H 4 = 16 →
        carry (columnSum f M) (M - 6) = 1 ∧
        columnSum e K 5 = 18 ∧ carry (columnSum e K) (M - 5) = 1 ∧
        columnSum c C 5 = 9 ∧ carry (columnSum c C) (C - 6) = 0 ∧
        columnSum r R 5 = 18 ∧ carry (columnSum f M) 6 = 0 ∧
        carry (columnSum e K) 6 = 1 ∧ carry (columnSum c C) 6 = 0 ∧
        carry (columnSum r R) 6 = 1)) := by
  have hOld := actual196_s12_zero_epsilon_fixed_sixth
    t H a d ht hH haBit hd h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨r, R, c, C, e, K, hTuple, hAge, hK7,
    f, M, p, J, hFBundle, hZeroSixth, hB15, hB16Epsilon, hFixedSixth⟩ := hOld.2
  have hTupleKeep := hTuple
  have hFBundleKeep := hFBundle
  have hZeroTheta := hTuple.2
  have hWitness := hTuple.1.1
  obtain ⟨hr, hc, he, hRH, hCH, hKH, _hK5,
    _hWidthR, _hMapR, _hWidthC, hMapC, _hWidthE, hMapE, _hRawR, hRawC,
    hGrowE, _hIterC, _hWholeC, _hIterE, _hWholeE, _hC2, _hBackC3, _hLowC3,
    _hEPorts, _hProfiles, _hForced⟩ := hWitness
  obtain ⟨hFHistory, _hZeroPorts⟩ := hFBundle
  obtain ⟨_hf, haF, hMK, _hWidthF, hMapF, hRawF,
    _hp, haP, hJM, _hJ5, _hWidthP, hMapP, hGrowP, hJ6,
    _hIterP, _hWholeP⟩ := hFHistory
  have haE : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have haC : Admissible C (columnSum c C) := canonical_admissible _ _ _ hc
  have haR : Admissible R (columnSum r R) := canonical_admissible _ _ _ hr
  have hM6 : 6 ≤ M := by
    simpa only [hMK] using (Nat.le_trans (by decide : 6 ≤ 7) hK7)
  have hMC : M + 1 = C :=
    (congrArg (fun x : Nat => x + 1) hMK).trans (hKH.trans hCH.symm)
  have hRC : R = C := hRH.trans hCH.symm
  have haEM : Admissible M (columnSum e K) := by
    simpa only [hMK] using haE
  have haRC : Admissible C (columnSum r R) := by
    simpa only [hRC] using haR
  have hGrowEM : carry (columnSum e K) M = 1 := by
    simpa only [hMK] using hGrowE
  have hMapFM : ∀ i, i < M →
      nextColumns (columnSum f M) M i = columnSum e K i := by
    intro i hi
    exact hMapF i (by simpa only [hMK] using hi)
  have hMapEM : ∀ i, i < C →
      nextColumns (columnSum e K) M i = columnSum c C i := by
    intro i hi
    simpa only [hMK] using hMapE i hi
  have hMapCR : ∀ i, i < C →
      nextColumns (columnSum c C) C i = columnSum r R i := by
    intro i hi
    exact hMapC i (by simpa only [hRC] using hi)
  refine ⟨hRetained, r, R, c, C, e, K, hTupleKeep, hAge, hK7,
    f, M, p, J, hFBundleKeep, hZeroSixth, hB15, hB16Epsilon, hFixedSixth, ?_⟩
  intro hB16
  have hB : columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16 :=
    Or.inr (Or.inr hB16)
  have hZero := hZeroSixth hB (hB16Epsilon hB16)
  obtain ⟨hF8, _hECase, _hCCase, _hDelta, _hG4, _hGL5,
    hG5, _hGB5, hGB6, hGL6⟩ := hFixedSixth hB16
  have hBackF6 : carry (columnSum f M) (M - 6) = 1 :=
    growing_sixth_nine_output_reverse_one
      (columnSum p J) (columnSum f M) J M haP haF hJ6 hJM.symm hGrowP hMapP
      (fifteen_not_nine _ hZero.1.1) hG5 hGL6 hGB6
  obtain ⟨_hBCase, _hK9, _hR4, _hC4, _hE3, hE4,
    _hThetaZero, _hBackE4, _hLowE4, hLowE5,
    hLowR5, hLowC5, hBackC5, _hMatched⟩ := hZeroTheta hB
  have hChain := physical_eight_one_fifth_eighteen
    (columnSum f M) (columnSum e K) (columnSum c C) (columnSum r R) M C
    hM6 hMC haF haEM haC haRC hRawF.1 hGrowEM hRawC.1
    hF8 hZero.2.1.2.1 hBackF6 hE4 hLowE5 hLowC5 hLowR5
    (by simpa only [hCH, hRH] using hBackC5) hMapFM hMapEM hMapCR
  exact ⟨hBackF6, hChain⟩

#print axioms actual196_s12_zero_epsilon_eighteen
end P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonEighteen
