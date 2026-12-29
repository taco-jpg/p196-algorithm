import P196.Direct196Nongrowth.Earlier000S12OlderZeroFifthHistory
import P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth
import P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical

#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S12_IMPORTS_FINISHED"
  diagnosticStream.flush : IO Unit)


/-! SOURCE_ONLY_UNCOMPILED.
The unchanged twelve-input S12/F result is retained completely, with its
SAME r/R/c/C/e/K/f/M/p/J witness. The B15 branch forces epsilon one.
The epsilon-zero sixth values are retained conditionally for the remaining rows. -/
namespace P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonSixth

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

private def diagnosticPulseS12 (s : String) : IO Unit := do
  let stream ← IO.getStderr
  stream.putStrLn s
  stream.flush

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem sixth_active (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

private theorem fifteen_reverse_zero (b x : Nat) (hb : b = 15)
    (h : (b = 15 ∧ x = 0) ∨ (b = 16 ∧ x = 1)) : x = 0 := by
  rcases h with h15 | h16
  · exact h15.2
  · have hWrong := h16.1
    omega

private theorem eight_nine_not_four (x : Nat)
    (h : x = 8 ∨ x = 9) (hu : x ≤ 4) : False := by omega

#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S12_PUBLIC_TYPE_START"
  diagnosticStream.flush : IO Unit)

theorem actual196_s12_zero_epsilon_sixth
    (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    ((((((((((∃ r R c C,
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
      (columnSum d H 4 = 15 → carry (columnSum e K) (K - 2) = 1)) := by
  run_tac (liftM (diagnosticPulseS12 "P196_S12_PROOF_ENTRY") : Lean.Elab.Tactic.TacticM Unit)
  have hOld := actual196_s12_older_zero_fifth_history
    t H a d ht hH haBit hd h0 h1 h2 h3
  run_tac (liftM (diagnosticPulseS12 "P196_S12_OLD_RESULT") : Lean.Elab.Tactic.TacticM Unit)
  have hRetained := hOld
  obtain ⟨r, R, c, C, e, K, hTuple, hAge, hK7,
    f, M, p, J, hFHistory, hZeroPorts⟩ := hOld.2
  run_tac (liftM (diagnosticPulseS12 "P196_S12_TUPLE") : Lean.Elab.Tactic.TacticM Unit)
  have hTupleKeep := hTuple
  have hFHistoryKeep := hFHistory
  have hZeroTheta := hTuple.2
  have hWitness := hTuple.1.1
  obtain ⟨hr, hc, he, hRH, hCH, hKH, _hK5,
    _hWidthR, _hMapR, _hWidthC, hMapC, _hWidthE, hMapE, _hRawR, hRawC,
    hGrowE, _hIterC, _hWholeC, _hIterE, _hWholeE, _hC2, _hBackC3, _hLowC3,
    _hEPorts, _hProfiles, _hForced⟩ := hWitness
  obtain ⟨_hf, haF, hMK, _hWidthF, hMapF, hRawF,
    _hp, haP, hJM, _hJ5, _hWidthP, hMapP, hGrowP, hJ6,
    _hIterP, _hWholeP⟩ := hFHistory
  run_tac (liftM (diagnosticPulseS12 "P196_S12_ROWS") : Lean.Elab.Tactic.TacticM Unit)
  have haE : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have haC : Admissible C (columnSum c C) := canonical_admissible _ _ _ hc
  have hM6 : 6 ≤ M := by
    simpa only [hMK] using (Nat.le_trans (by decide : 6 ≤ 7) hK7)
  have hMC : M + 1 = C :=
    (congrArg (fun x : Nat => x + 1) hMK).trans (hKH.trans hCH.symm)
  have haEM : Admissible M (columnSum e K) := by
    simpa only [hMK] using haE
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
  run_tac (liftM (diagnosticPulseS12 "P196_S12_MAPS") : Lean.Elab.Tactic.TacticM Unit)
  obtain ⟨hFlatF, _hFlatWidthF, hF0, hF1, hF2, hF3,
    _hFL1, _hFL2, _hFL3, _hFL4, _hFB1, _hFB2, _hFB3, _hFB4⟩ := hRawF
  run_tac (liftM (diagnosticPulseS12 "P196_S12_ZERO_SUBGOAL") : Lean.Elab.Tactic.TacticM Unit)
  have hZeroSixth :
      (columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16) →
      carry (columnSum e K) (K - 2) = 0 →
        SixNineZeroThetaGrowingPorts (columnSum p J) J 0 ∧
          ZeroFifthIncomingPorts (columnSum f M) M 0 ∧
          (columnSum f M 5 = 8 ∨ columnSum f M 5 = 9) ∧
          ((columnSum f M 5 = 8 ∧
              (columnSum e K 5 = 17 ∨ columnSum e K 5 = 18)) ∨
            (columnSum f M 5 = 9 ∧ carry (columnSum f M) (M - 6) = 0 ∧
              columnSum e K 5 = 9)) ∧
          (columnSum c C 5 = 8 ∨ columnSum c C 5 = 9) := by
    intro hB hEpsilonZero
    run_tac (liftM (diagnosticPulseS12 "P196_S12_ZERO_ENTRY") : Lean.Elab.Tactic.TacticM Unit)
    obtain ⟨_hBCase, _hK9, _hR4, _hC4, _hE3, hE4,
      hThetaZero, _hBackE4, _hLowE4, hLowE5,
      _hLowR5, _hLowC5, hBackC5, _hMatched⟩ := hZeroTheta hB
    have hFPortsZero : ZeroFifthIncomingPorts (columnSum f M) M 0 := by
      simpa only [hEpsilonZero] using hZeroPorts hB
    have hF4 : columnSum f M 4 = 10 := by
      simpa only [Nat.add_zero] using hFPortsZero.1
    have hG0 := (hMapP 0 (sixth_active M 0 hM6 (by decide))).trans hF0
    have hG1 := (hMapP 1 (sixth_active M 1 hM6 (by decide))).trans hF1
    have hG2 : nextColumns (columnSum p J) J 2 = 3 + 4 * 0 := by
      rw [hMapP 2 (sixth_active M 2 hM6 (by decide))]
      simpa only [hEpsilonZero, Nat.mul_zero, Nat.add_zero] using hF2
    have hG3 : nextColumns (columnSum p J) J 3 = 1 + 10 * 0 := by
      rw [hMapP 3 (sixth_active M 3 hM6 (by decide))]
      simpa only [hThetaZero, hEpsilonZero, Nat.mul_zero, Nat.add_zero] using hF3
    have hG4 : nextColumns (columnSum p J) J 4 = 10 - 0 := by
      simpa only [Nat.sub_zero] using
        (hMapP 4 (sixth_active M 4 hM6 (by decide))).trans hF4
    have hGPorts := growing_six_nine_zero_theta_ports
      (columnSum p J) J 0 haP (Nat.le_trans (by decide : 5 ≤ 6) hJ6)
      (by decide) hGrowP hG0 hG1 hG2 hG3 hG4
    run_tac (liftM (diagnosticPulseS12 "P196_S12_ZERO_APPLY") : Lean.Elab.Tactic.TacticM Unit)
    exact physical_zero_epsilon_sixth
      (columnSum p J) (columnSum f M) (columnSum e K) (columnSum c C)
      J M C hJ6 hJM hMC haP haF haEM haC
      hGrowP hFlatF hGrowEM hGPorts hFPortsZero hE4 hLowE5
      (by simpa only [hCH, hRH] using hBackC5)
      hMapP hMapFM hMapEM
  run_tac (liftM (diagnosticPulseS12 "P196_S12_PACKAGE") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨hRetained, r, R, c, C, e, K, hTupleKeep, hAge, hK7,
    f, M, p, J, ⟨hFHistoryKeep, hZeroPorts⟩, hZeroSixth, ?_⟩
  run_tac (liftM (diagnosticPulseS12 "P196_S12_B15") : Lean.Elab.Tactic.TacticM Unit)
  intro hB15
  have hEpsilonBound := carry_bounded (columnSum e K) K haE.2.2.1
    (K - 2) (Nat.sub_le K 2)
  rcases bit_cases (carry (columnSum e K) (K - 2)) hEpsilonBound with hZero | hOne
  · have hB : columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16 :=
      Or.inr (Or.inl hB15)
    have hSixth := hZeroSixth hB hZero
    obtain ⟨_hBCase, _hK9, _hR4, _hC4, _hE3, _hE4,
      _hTheta, _hBackE4, _hLowE4, _hLowE5,
      hLowR5, hLowC5, hBackC5, hMatched⟩ := hZeroTheta hB
    have hBackR5 : carry (columnSum r R) (R - 5) = 0 :=
      fifteen_reverse_zero _ _ hB15 hMatched
    have hCR : C = R := hCH.trans hRH.symm
    have hR6 : 6 ≤ R := by simpa only [hRH] using hH
    have haCR : Admissible R (columnSum c C) := by
      simpa only [hCR] using haC
    have hFlatCR : carry (columnSum c C) R = 0 := by
      simpa only [hCR] using hRawC.1
    have hMapCR : ∀ i, i < R →
        nextColumns (columnSum c C) R i = columnSum r R i := by
      simpa only [hCR] using hMapC
    have hBackCR5 : carry (columnSum c C) (R - 5) = 0 := by
      simpa only [hCR] using hBackC5
    run_tac (liftM (diagnosticPulseS12 "P196_S12_B15_BOUND") : Lean.Elab.Tactic.TacticM Unit)
    have hBound := nongrowing_sixth_zero_reverse_bound
      (columnSum r R) (columnSum c C) R
      (canonical_admissible _ _ _ hr) haCR hR6 hFlatCR hMapCR
      hLowR5 hLowC5 hBackR5 hBackCR5
    run_tac (liftM (diagnosticPulseS12 "P196_S12_B15_FALSE") : Lean.Elab.Tactic.TacticM Unit)
    exact False.elim (eight_nine_not_four (columnSum c C 5)
      hSixth.2.2.2.2 hBound.1)
  · exact hOne

#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S12_PUBLIC_THEOREM_FINISHED"
  diagnosticStream.flush : IO Unit)

#print axioms actual196_s12_zero_epsilon_sixth
end P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonSixth
