import P196.Direct196Nongrowth.Earlier000S12SixteenSixthSeventeen
import P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction

#eval do
  let stream ← IO.getStderr
  stream.putStrLn "B15_IMPORTED"
  stream.flush

/-! SOURCE_ONLY_UNCOMPILED.
Retain the entire preceding full12 result and its SAME original row.
The accepted epsilon1 P/H history and neutral-nine consumer exclude B4=15. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifthFifteenObstruction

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

private def diagnosticPulseB15 (s : String) : IO Unit := do
  let stream ← IO.getStderr
  stream.putStrLn s
  stream.flush

#eval diagnosticPulseB15 "B15_OPTIONS"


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


open P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonEighteen
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen


open P196.Direct196Nongrowth.Earlier000S12SixteenSixthSeventeen
open P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction

theorem actual196_s12_fifth_ne_fifteen
    (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    (((((((((((((((∃ r R c C,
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
        carry (columnSum r R) 6 = 1))) ∧
    (columnSum d H 4 = 16 → columnSum d H 5 = 17)) ∧
    columnSum d H 4 ≠ 15 := by

  run_tac (liftM (diagnosticPulseB15 "B15_TARGET_ENTER") : Lean.Elab.Tactic.TacticM Unit)
  have hOld := actual196_s12_sixteen_sixth_seventeen
    t H a d ht hH haBit hd h0 h1 h2 h3

  run_tac (liftM (diagnosticPulseB15 "B15_PARENT") : Lean.Elab.Tactic.TacticM Unit)
  have hRetained := hOld
  obtain ⟨r, R, c, C, e, K, hTuple, _hAge, hK7,
    f, M, p, J, hFBundle, _hZeroSixth, hB15,
    _hB16Epsilon, _hFixedSixth, _hEighteen⟩ := hOld.1.2

  run_tac (liftM (diagnosticPulseB15 "B15_WITNESS") : Lean.Elab.Tactic.TacticM Unit)
  have hZeroTheta := hTuple.2
  obtain ⟨hFHistory, hZeroPorts⟩ := hFBundle
  obtain ⟨_hf, haF, hMK, _hWidthF, _hMapF, hRawF,
    hp, haP, hJM, _hJ5, _hWidthP, hMapP, hGrowP, hJ6,
    _hIterP, _hWholeP⟩ := hFHistory
  obtain ⟨_hFlatF, _hFlatWidthF, hF0, hF1, hF2, hF3,
    _hFL1, _hFL2, _hFL3, _hFL4, _hFB1, _hFB2, _hFB3, _hFB4⟩ := hRawF

  run_tac (liftM (diagnosticPulseB15 "B15_RAW_F") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨hRetained, ?_⟩
  intro hB15Value
  have hOne := hB15 hB15Value
  have hB : columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16 :=
    Or.inr (Or.inl hB15Value)
  obtain ⟨_hBCase, _hK9, _hR4, _hC4, _hE3, _hE4,
    hThetaZero, _hBackE4, _hLowE4, _hLowE5,
    _hLowR5, _hLowC5, _hBackC5, _hMatched⟩ := hZeroTheta hB

  run_tac (liftM (diagnosticPulseB15 "B15_ZERO_THETA") : Lean.Elab.Tactic.TacticM Unit)
  have hFPortsOne : ZeroFifthIncomingPorts (columnSum f M) M 1 := by
    simpa only [hOne] using hZeroPorts hB

  run_tac (liftM (diagnosticPulseB15 "B15_F_PORTS") : Lean.Elab.Tactic.TacticM Unit)
  have hF4 : columnSum f M 4 = 9 := by
    have hSum := hFPortsOne.1
    omega

  run_tac (liftM (diagnosticPulseB15 "B15_F4") : Lean.Elab.Tactic.TacticM Unit)
  have hG0 := (hMapP 0 (by omega)).trans hF0
  have hG1 := (hMapP 1 (by omega)).trans hF1

  run_tac (liftM (diagnosticPulseB15 "B15_G01") : Lean.Elab.Tactic.TacticM Unit)
  have hG2 : nextColumns (columnSum p J) J 2 = 3 + 4 * 1 := by
    rw [hMapP 2 (by omega)]
    simpa only [hOne, Nat.reduceMul, Nat.reduceAdd] using hF2
  have hG3 : nextColumns (columnSum p J) J 3 = 1 + 10 * 1 := by
    rw [hMapP 3 (by omega)]
    simpa only [hThetaZero, hOne, Nat.mul_zero, Nat.add_zero,
      Nat.reduceMul, Nat.reduceAdd] using hF3

  run_tac (liftM (diagnosticPulseB15 "B15_G23") : Lean.Elab.Tactic.TacticM Unit)
  have hG4 : nextColumns (columnSum p J) J 4 = 10 - 1 := by
    simpa only [Nat.reduceSub] using (hMapP 4 (by omega)).trans hF4
  have hGPorts := growing_six_nine_zero_theta_ports
    (columnSum p J) J 1 haP (by omega) (by decide)
    hGrowP hG0 hG1 hG2 hG3 hG4

  run_tac (liftM (diagnosticPulseB15 "B15_G_PORTS") : Lean.Elab.Tactic.TacticM Unit)
  exact actual_zero_theta_epsilon_one_impossible (t - 5) J p hJ6 hp hGPorts

  run_tac (liftM (diagnosticPulseB15 "B15_TARGET_DONE") : Lean.Elab.Tactic.TacticM Unit)

#print axioms actual196_s12_fifth_ne_fifteen

#eval diagnosticPulseB15 "B15_PRINT_DONE"
end P196.Direct196Nongrowth.Earlier000S12FifthFifteenObstruction
