import P196.Direct196Nongrowth.Earlier000S12ZeroEpsilonSixth
import P196.Direct196Nongrowth.Earlier000SixteenOneSixth
import P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction
import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth

#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S16_IMPORTS_FINISHED"
  diagnosticStream.flush : IO Unit)


/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete twelve-input S12/F sixth history and its SAME witnesses.
The B16 branch excludes epsilon one by exact sixth and seventh emissions.
No additional actual premise, parity assumption or gamma-delta equality is used. -/
namespace P196.Direct196Nongrowth.Earlier000S12SixteenZeroEpsilon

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

private def diagnosticPulseS16 (s : String) : IO Unit := do
  let stream ← IO.getStderr
  stream.putStrLn s
  stream.flush

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem active_sixth (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

private theorem sixteen_reverse_one (b x : Nat) (hb : b = 16)
    (h : (b = 15 ∧ x = 0) ∨ (b = 16 ∧ x = 1)) : x = 1 := by
  rcases h with h15 | h16
  · have hWrong := h15.1
    omega
  · exact h16.2

private theorem fifth_one_value (q : Nat → Nat) (L : Nat)
    (h : ZeroFifthIncomingPorts q L 1) : q 4 = 9 := by
  have hAdd := h.1
  omega


#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S16_PUBLIC_TYPE_START"
  diagnosticStream.flush : IO Unit)

theorem actual196_s12_sixteen_zero_epsilon
    (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    (((((((((((∃ r R c C,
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
      (columnSum d H 4 = 16 → carry (columnSum e K) (K - 2) = 0)) := by
  run_tac (liftM (diagnosticPulseS16 "P196_S16_PROOF_ENTRY") : Lean.Elab.Tactic.TacticM Unit)
  have hOld := actual196_s12_zero_epsilon_sixth
    t H a d ht hH haBit hd h0 h1 h2 h3
  run_tac (liftM (diagnosticPulseS16 "P196_S16_OLD_RESULT") : Lean.Elab.Tactic.TacticM Unit)
  have hRetained := hOld
  obtain ⟨r, R, c, C, e, K, hTuple, hAge, hK7,
    f, M, p, J, hFBundle, hZeroSixth, hB15⟩ := hOld.2
  run_tac (liftM (diagnosticPulseS16 "P196_S16_TUPLE") : Lean.Elab.Tactic.TacticM Unit)
  have hTupleKeep := hTuple
  have hFBundleKeep := hFBundle
  have hZeroTheta := hTuple.2
  have hWitness := hTuple.1.1
  obtain ⟨hr, hc, he, hRH, hCH, hKH, _hK5,
    _hWidthR, _hMapR, _hWidthC, hMapC, _hWidthE, hMapE, _hRawR, hRawC,
    hGrowE, _hIterC, _hWholeC, _hIterE, _hWholeE, _hC2, _hBackC3, _hLowC3,
    _hEPorts, _hProfiles, _hForced⟩ := hWitness
  obtain ⟨hFHistory, hZeroPorts⟩ := hFBundle
  obtain ⟨_hf, haF, hMK, _hWidthF, hMapF, hRawF,
    hp, haP, hJM, _hJ5, _hWidthP, hMapP, hGrowP, hJ6,
    _hIterP, _hWholeP⟩ := hFHistory
  run_tac (liftM (diagnosticPulseS16 "P196_S16_ROWS") : Lean.Elab.Tactic.TacticM Unit)
  have haE : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have haC : Admissible C (columnSum c C) := canonical_admissible _ _ _ hc
  have haR : Admissible R (columnSum r R) := canonical_admissible _ _ _ hr
  run_tac (liftM (diagnosticPulseS16 "P196_S16_WIDTHS") : Lean.Elab.Tactic.TacticM Unit)
  have hM6 : 6 ≤ M := by
    simpa only [hMK] using (Nat.le_trans (by decide : 6 ≤ 7) hK7)
  have hMC : M + 1 = C :=
    (congrArg (fun x : Nat => x + 1) hMK).trans (hKH.trans hCH.symm)
  have hRC : R = C := hRH.trans hCH.symm
  run_tac (liftM (diagnosticPulseS16 "P196_S16_WIDTHS_DONE") : Lean.Elab.Tactic.TacticM Unit)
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
  run_tac (liftM (diagnosticPulseS16 "P196_S16_MAPS") : Lean.Elab.Tactic.TacticM Unit)
  obtain ⟨hFlatF, _hFlatWidthF, hF0, hF1, hF2, hF3,
    _hFL1, _hFL2, _hFL3, _hFL4, _hFB1, _hFB2, _hFB3, _hFB4⟩ := hRawF
  run_tac (liftM (diagnosticPulseS16 "P196_S16_PACKAGE") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨hRetained, r, R, c, C, e, K, hTupleKeep, hAge, hK7,
    f, M, p, J, hFBundleKeep, hZeroSixth, hB15, ?_⟩
  run_tac (liftM (diagnosticPulseS16 "P196_S16_B16_ENTRY") : Lean.Elab.Tactic.TacticM Unit)
  intro hB16
  have hEpsilonBound := carry_bounded (columnSum e K) K haE.2.2.1
    (K - 2) (Nat.sub_le K 2)
  rcases bit_cases (carry (columnSum e K) (K - 2)) hEpsilonBound with hZero | hOne
  · exact hZero
  · apply False.elim
    run_tac (liftM (diagnosticPulseS16 "P196_S16_ONE_ENTRY") : Lean.Elab.Tactic.TacticM Unit)
    have hB : columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16 :=
      Or.inr (Or.inr hB16)
    obtain ⟨_hBCase, hK9, _hR4, _hC4, _hE3, hE4,
      hThetaZero, _hBackE4, _hLowE4, hLowE5,
      hLowR5, hLowC5, _hBackC5, hMatched⟩ := hZeroTheta hB
    run_tac (liftM (diagnosticPulseS16 "P196_S16_ONE_WIDTHS") : Lean.Elab.Tactic.TacticM Unit)
    have hJ8 : 8 ≤ J := by
      have h : 9 ≤ J + 1 := by simpa only [hJM, hMK] using hK9
      exact Nat.le_of_succ_le_succ h
    have hJ7 : 7 ≤ J := Nat.le_trans (by decide : 7 ≤ 8) hJ8
    have hRBack5 : carry (columnSum r R) (C - 5) = 1 := by
      have hRBack := sixteen_reverse_one
        (columnSum d H 4) (carry (columnSum r R) (R - 5)) hB16 hMatched
      simpa only [hRC] using hRBack
    run_tac (liftM (diagnosticPulseS16 "P196_S16_LOWER_BUNDLE") : Lean.Elab.Tactic.TacticM Unit)
    have hFPortsOne : ZeroFifthIncomingPorts (columnSum f M) M 1 := by
      simpa only [hOne] using hZeroPorts hB
    have hF4 : columnSum f M 4 = 9 := fifth_one_value _ _ hFPortsOne
    have hG0 := (hMapP 0 (active_sixth M 0 hM6 (by decide))).trans hF0
    have hG1 := (hMapP 1 (active_sixth M 1 hM6 (by decide))).trans hF1
    have hG2 : nextColumns (columnSum p J) J 2 = 3 + 4 * 1 := by
      rw [hMapP 2 (active_sixth M 2 hM6 (by decide))]
      simpa only [hOne, Nat.reduceMul, Nat.reduceAdd] using hF2
    have hG3 : nextColumns (columnSum p J) J 3 = 1 + 10 * 1 := by
      rw [hMapP 3 (active_sixth M 3 hM6 (by decide))]
      simpa only [hThetaZero, hOne, Nat.mul_zero, Nat.add_zero,
        Nat.reduceMul, Nat.reduceAdd] using hF3
    have hG4Output : nextColumns (columnSum p J) J 4 = 10 - 1 := by
      simpa only [Nat.reduceSub] using
        (hMapP 4 (active_sixth M 4 hM6 (by decide))).trans hF4
    run_tac (liftM (diagnosticPulseS16 "P196_S16_GROWING_PORTS") : Lean.Elab.Tactic.TacticM Unit)
    have hGPorts := growing_six_nine_zero_theta_ports
      (columnSum p J) J 1 haP (Nat.le_trans (by decide : 5 ≤ 6) hJ6)
      (by decide) hGrowP hG0 hG1 hG2 hG3 hG4Output
    run_tac (liftM (diagnosticPulseS16 "P196_S16_FIXED_FIFTH") : Lean.Elab.Tactic.TacticM Unit)
    have hFixed := actual_zero_theta_epsilon_one_fixed_fifth
      (t - 5) J p hJ6 hp hGPorts
    obtain ⟨q, N, hHInherited, _hGBack4, hGLow5, hGPrefix5,
      _hNo5, hHPrefix5⟩ := hFixed.2
    obtain ⟨hHCan, hNJ, _hWidthHG, hMapHG, hFlatH,
      _hHNo4, _hH3⟩ := hHInherited.1
    have hG4 := congrArg (fun xs : List Nat => xs.getD 4 0) hGPrefix5
    change columnSum p J 4 = 11 at hG4
    run_tac (liftM (diagnosticPulseS16 "P196_S16_SIXTH") : Lean.Elab.Tactic.TacticM Unit)
    have hSixth := physical_one_sixteen_sixth
      (columnSum p J) (columnSum f M) (columnSum e K)
      (columnSum c C) (columnSum r R) J M C
      hJ6 hJM hMC haP haF haEM haC haRC
      hGrowP hFlatF hGrowEM hRawC.1 hG4 hGLow5 hFPortsOne
      hE4 hLowE5 hLowC5 hLowR5 hRBack5 hMapP hMapFM hMapEM hMapCR
    have haHJ : Admissible J (columnSum q N) := by
      simpa only [hNJ] using canonical_admissible _ _ _ hHCan
    have hFlatHJ : carry (columnSum q N) J = 0 := by
      simpa only [hNJ] using hFlatH
    have hMapHGJ : ∀ i, i < J →
        nextColumns (columnSum q N) J i = columnSum p J i := by
      simpa only [hNJ] using hMapHG
    run_tac (liftM (diagnosticPulseS16 "P196_S16_SEVENTH") : Lean.Elab.Tactic.TacticM Unit)
    have hHForward := fixed_flat_sixth_and_seventh
      (columnSum q N) (columnSum p J) J hJ7 haHJ hFlatHJ
      hHPrefix5 hG4 hSixth.2.1 hMapHGJ
    have hHPrefix6 : SevenColumnProjection.wordPrefix (columnSum q N) 6 = [7,11,11,13,5,9] := by
      have hh0 := congrArg (fun xs : List Nat => xs.getD 0 0) hHPrefix5
      have hh1 := congrArg (fun xs : List Nat => xs.getD 1 0) hHPrefix5
      have hh2 := congrArg (fun xs : List Nat => xs.getD 2 0) hHPrefix5
      have hh3 := congrArg (fun xs : List Nat => xs.getD 3 0) hHPrefix5
      have hh4 := congrArg (fun xs : List Nat => xs.getD 4 0) hHPrefix5
      change columnSum q N 0 = 7 at hh0
      change columnSum q N 1 = 11 at hh1
      change columnSum q N 2 = 11 at hh2
      change columnSum q N 3 = 13 at hh3
      change columnSum q N 4 = 5 at hh4
      change [columnSum q N 0, columnSum q N 1, columnSum q N 2,
        columnSum q N 3, columnSum q N 4, columnSum q N 5] = [7,11,11,13,5,9]
      rw [hh0, hh1, hh2, hh3, hh4, hHForward.1]
    run_tac (liftM (diagnosticPulseS16 "P196_S16_ACTUAL_LOWER") : Lean.Elab.Tactic.TacticM Unit)
    have hHLower := actual_seven_eleven_eleven_thirteen_five_nine_seventh_lower
      ((t - 5) - 1) N q (by simpa only [hNJ] using hJ8) hHCan hHPrefix6
    have hG6 : columnSum p J 6 = 18 := hHForward.2.2.2 hHLower
    run_tac (liftM (diagnosticPulseS16 "P196_S16_FINAL_APPLY") : Lean.Elab.Tactic.TacticM Unit)
    exact physical_sixteen_one_seventh_impossible
      (columnSum p J) (columnSum f M) (columnSum e K)
      (columnSum c C) (columnSum r R) J M C
      hJ7 hJM hMC haP haF haEM haC haRC
      hGrowP hFlatF hGrowEM hRawC.1 hMapP hMapFM hMapEM hMapCR hSixth.2 hG6


#eval (do
  let diagnosticStream ← IO.getStderr
  diagnosticStream.putStrLn "P196_S16_PUBLIC_THEOREM_FINISHED"
  diagnosticStream.flush : IO Unit)

#print axioms actual196_s12_sixteen_zero_epsilon
end P196.Direct196Nongrowth.Earlier000S12SixteenZeroEpsilon
