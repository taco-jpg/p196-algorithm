import Original17CheckedExitWitnessPorts

namespace P196.Research.Original17CheckedExitTypeSharingAudit
open P196.Actual196NongrowthAdjacency
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined
open P196.Research.Original17CheckedExitWitnessPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem literal_LegacyNineResult (A P U : Nat → Nat) (V W L : Nat) :
    LegacyNineResult A P U V W L ↔
((((((((((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    (A 29 = 3 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 17 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∨
     (R U L 30 = 8 ∧ Q U L 30 = 18 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        (A 31 = A 31 + 9 * carry A (V - 31) ∧
         carry A 32 = carry A (V - 31)))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → ((U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 14 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
     (U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 15 ∧ Q U L 31 = 10 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
     (U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 15 ∧ Q U L 31 = 11 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
     (U 31 = 3 ∧ T U L 31 = 8 ∧ R U L 31 = 17 ∧ Q U L 31 = 14 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
     (U 31 = 3 ∧ T U L 31 = 8 ∧ R U L 31 = 17 ∧ Q U L 31 = 15 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
     ((U 31 = 4 ∨ U 31 = 9) ∧ T U L 31 = 9 ∧ R U L 31 = 18 ∧ Q U L 31 = 16 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      (A 31 = A 31 + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31)))) ∧
    (Q U L 30 = 9 → ((U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 0 ∧ Q U L 31 = 1 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 0 ∧ Q U L 31 = 2 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 1 ∧ Q U L 31 = 4 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 2 ∧ Q U L 31 = 5 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 2 ∧ Q U L 31 = 6 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 3 ∧ Q U L 31 = 7 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 4 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 4 ∧ Q U L 31 = 10 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 5 ∧ Q U L 31 = 11 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 6 ∧ T U L 31 = 13 ∧ R U L 31 = 6 ∧ Q U L 31 = 13 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 6 ∧ T U L 31 = 14 ∧ R U L 31 = 9 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  ((U 31 = 4 ∨ U 31 = 9) ∧ T U L 31 = 9 ∧ R U L 31 = 9 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      ((A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        (A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      ((U 32 = 6 ∧ T U L 32 = 14 ∧ R U L 32 = 8 ∧ Q U L 32 = 18 ∧ carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 0 ∧ carry (R U L) (L - 33) = 1) ∨
  (U 32 = 6 ∧ T U L 32 = 14 ∧ R U L 32 = 9 ∧ Q U L 32 = 9 ∧ carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = 0) ∨
  (U 32 = 9 ∧ T U L 32 = 9 ∧ R U L 32 = 9 ∧ Q U L 32 = 9 ∧ carry U (L - 33) = 0 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = 0)) ∧
      (U 32 = 6 → P 32 = 9 ∧ (A 32 = 3 + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ (A 32 = 5 + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      (
    (U 33 = 12 ∧ T U L 33 = 4 ∧ R U L 33 = 10 ∧ Q U L 33 = 0 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 12 ∧ T U L 33 = 5 ∧ R U L 33 = 12 ∧ Q U L 33 = 5 ∧ carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 13 ∧ Q U L 33 = 6 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 13 ∧ Q U L 33 = 7 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 14 ∧ Q U L 33 = 8 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 17 ∧ Q U L 33 = 14 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 17 ∧ Q U L 33 = 15 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 18 ∧ Q U L 33 = 16 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 18 ∧ Q U L 33 = 17 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 1)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ (A 34 = A 34 + 9 * carry A (V - 34) ∧ carry A 35 = carry A (V - 34)) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      (((U 34) = 4 ∧ (T U L 34) = 9 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 0 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 5 ∧ (T U L 34) = 12 ∧ (R U L 34) = 4 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 0 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 6 ∧ (T U L 34) = 14 ∧ (R U L 34) = 8 ∧ (Q U L 34) = 18 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 0 ∧ (carry (R U L) (L - 35)) = 1) ∨
    ((U 34) = 6 ∧ (T U L 34) = 14 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 9 ∧ (T U L 34) = 9 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 0 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (((Q U L) 34 = 9 ∨ (Q U L) 34 = 18) ∧
  ((Q U L) 34 = 9 → carry (Q U L) 34 = 0 ∧ carry (Q U L) (L - 34) = 0) ∧
  nextColumns (Q U L) L 34 = 9 ∧ carry (nextColumns (Q U L) L) 34 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (34 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (34 + 1)) = 1) ∧
      ¬ ((Q U L) 34 = 9 ∧ carry (Q U L) 34 = 0 ∧ carry (Q U L) (L - 34) = 1 ∧
  nextColumns (Q U L) L 34 = 9 ∧ carry (nextColumns (Q U L) L) 34 = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0) ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → (((Q U L) 36 = 9 ∨ (Q U L) 36 = 18) ∧
  ((Q U L) 36 = 9 → carry (Q U L) 36 = 0 ∧ carry (Q U L) (L - 36) = 0) ∧
  nextColumns (Q U L) L 36 = 9 ∧ carry (nextColumns (Q U L) L) 36 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (36 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (36 + 1)) = 1) ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (((U 34) = 4 ∧ (U 35) = 5 ∧ (P 35) = 3 ∧ (P 35) - (A 34) = 2) ∨
  ((U 34) = 5 ∧ (U 35) = 10 ∧ (P 35) = 7 ∧ (P 35) - (A 34) = 5) ∨
  ((U 34) = 6 ∧ (Q U L 34) = 18 ∧
    (((U 35) = 9 ∧ (P 35) = 5 ∧ (P 35) - (A 34) = 2) ∨
     ((U 35) = 12 ∧ (P 35) = 8 ∧ (P 35) - (A 34) = 5)))) ∧
      (A 35 = (P 35 - A 34) + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35)) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → (((Q U L) 38 = 9 ∨ (Q U L) 38 = 18) ∧
  ((Q U L) 38 = 9 → carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 0) ∧
  nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (38 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (38 + 1)) = 1))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ (A 35 = 5 + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35)) ∧
        (((T U L 35) = 4 ∧ (R U L 35) = 10 ∧ (Q U L 35) = 0 ∧ (carry U (L - 36)) = 0 ∧ (carry (T U L) (L - 36)) = 1 ∧ (carry (R U L) (L - 36)) = 0) ∨
  ((T U L 35) = 5 ∧ (R U L 35) = 12 ∧ (Q U L 35) = 5 ∧ (carry U (L - 36)) = 1 ∧ (carry (T U L) (L - 36)) = 1 ∧ (carry (R U L) (L - 36)) = 1))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ (A 36 = 5 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ (A 36 = 4 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ (Q U L 36 = 9 ∧ carry (Q U L) 36 = 0 ∧ carry (Q U L) (L - 36) = 1 ∧
      nextColumns (Q U L) L 36 = 9 ∧ carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 3 ∧ (Q U L 37) = 7 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 4 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 4 ∧ (Q U L 37) = 10 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 0 ∧ (T U L 37) = 2 ∧ (R U L 37) = 5 ∧ (Q U L 37) = 11 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 2 ∧ (R U L 37) = 6 ∧ (Q U L 37) = 14 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 1 ∧ (T U L 37) = 3 ∧ (R U L 37) = 7 ∧ (Q U L 37) = 15 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 1 ∧ (T U L 37) = 3 ∧ (R U L 37) = 7 ∧ (Q U L 37) = 16 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 1 ∧ (T U L 37) = 4 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 4 ∧ (T U L 37) = 9 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 9 ∧ (T U L 37) = 9 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → (A 37 = P 37 - 4 + 9 * carry A (V - 37) ∧ carry A 38 = carry A (V - 37))) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ (Q U L 37 = 9 ∧ carry (Q U L) 37 = 0 ∧ carry (Q U L) (L - 37) = 1 ∧
      nextColumns (Q U L) L 37 = 9 ∧ carry (nextColumns (Q U L) L) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 0))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            (Q U L 38 = 9 ∧ carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 1 ∧
            nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0)))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      (((U 39) = 9 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 10 ∧ (T U L 39) = 1 ∧ (R U L 39) = 4 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 10 ∧ (T U L 39) = 1 ∧ (R U L 39) = 4 ∧ (Q U L 39) = 10 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 5 ∧ (Q U L 39) = 11 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 6 ∧ (Q U L 39) = 14 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 15 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 16 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 12 ∧ (T U L 39) = 4 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 14 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        (A 39 = (U 39 - 9) + 9 * carry A (V - 39) ∧ carry A 40 = carry A (V - 39)) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          (Q U L 39 = 9 ∧ carry (Q U L) 39 = 0 ∧ carry (Q U L) (L - 39) = 1 ∧
            nextColumns (Q U L) L 39 = 9 ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0)))) := Iff.rfl

theorem literal_FullNineResult (A P U : Nat → Nat) (V W L : Nat) :
    FullNineResult A P U V W L ↔
(
  (
    ((((((((((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    (A 29 = 3 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 17 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∨
     (R U L 30 = 8 ∧ Q U L 30 = 18 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        (A 31 = A 31 + 9 * carry A (V - 31) ∧
         carry A 32 = carry A (V - 31)))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → ((U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 14 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
     (U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 15 ∧ Q U L 31 = 10 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
     (U 31 = 3 ∧ T U L 31 = 7 ∧ R U L 31 = 15 ∧ Q U L 31 = 11 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
     (U 31 = 3 ∧ T U L 31 = 8 ∧ R U L 31 = 17 ∧ Q U L 31 = 14 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
     (U 31 = 3 ∧ T U L 31 = 8 ∧ R U L 31 = 17 ∧ Q U L 31 = 15 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
     ((U 31 = 4 ∨ U 31 = 9) ∧ T U L 31 = 9 ∧ R U L 31 = 18 ∧ Q U L 31 = 16 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      (A 31 = A 31 + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31)))) ∧
    (Q U L 30 = 9 → ((U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 0 ∧ Q U L 31 = 1 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 0 ∧ Q U L 31 = 2 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 4 ∧ T U L 31 = 10 ∧ R U L 31 = 1 ∧ Q U L 31 = 4 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 2 ∧ Q U L 31 = 5 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 2 ∧ Q U L 31 = 6 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 11 ∧ R U L 31 = 3 ∧ Q U L 31 = 7 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 4 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 4 ∧ Q U L 31 = 10 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 1) ∨
  (U 31 = 5 ∧ T U L 31 = 12 ∧ R U L 31 = 5 ∧ Q U L 31 = 11 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 6 ∧ T U L 31 = 13 ∧ R U L 31 = 6 ∧ Q U L 31 = 13 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 0 ∧ carry (R U L) (L - 32) = 0) ∨
  (U 31 = 6 ∧ T U L 31 = 14 ∧ R U L 31 = 9 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 1 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0) ∨
  ((U 31 = 4 ∨ U 31 = 9) ∧ T U L 31 = 9 ∧ R U L 31 = 9 ∧ Q U L 31 = 9 ∧ carry U (L - 32) = 0 ∧ carry (T U L) (L - 32) = 1 ∧ carry (R U L) (L - 32) = 0)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      ((A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        (A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      ((U 32 = 6 ∧ T U L 32 = 14 ∧ R U L 32 = 8 ∧ Q U L 32 = 18 ∧ carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 0 ∧ carry (R U L) (L - 33) = 1) ∨
  (U 32 = 6 ∧ T U L 32 = 14 ∧ R U L 32 = 9 ∧ Q U L 32 = 9 ∧ carry U (L - 33) = 1 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = 0) ∨
  (U 32 = 9 ∧ T U L 32 = 9 ∧ R U L 32 = 9 ∧ Q U L 32 = 9 ∧ carry U (L - 33) = 0 ∧ carry (T U L) (L - 33) = 1 ∧ carry (R U L) (L - 33) = 0)) ∧
      (U 32 = 6 → P 32 = 9 ∧ (A 32 = 3 + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ (A 32 = 5 + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32)) ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      (
    (U 33 = 12 ∧ T U L 33 = 4 ∧ R U L 33 = 10 ∧ Q U L 33 = 0 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 12 ∧ T U L 33 = 5 ∧ R U L 33 = 12 ∧ Q U L 33 = 5 ∧ carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 13 ∧ Q U L 33 = 6 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 13 ∧ Q U L 33 = 7 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 13 ∧ T U L 33 = 6 ∧ R U L 33 = 14 ∧ Q U L 33 = 8 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 17 ∧ Q U L 33 = 14 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 17 ∧ Q U L 33 = 15 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 1) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 18 ∧ Q U L 33 = 16 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 0) ∨
    (U 33 = 14 ∧ T U L 33 = 8 ∧ R U L 33 = 18 ∧ Q U L 33 = 17 ∧ carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = 1)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ (A 34 = A 34 + 9 * carry A (V - 34) ∧ carry A 35 = carry A (V - 34)) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      (((U 34) = 4 ∧ (T U L 34) = 9 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 0 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 5 ∧ (T U L 34) = 12 ∧ (R U L 34) = 4 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 0 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 6 ∧ (T U L 34) = 14 ∧ (R U L 34) = 8 ∧ (Q U L 34) = 18 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 0 ∧ (carry (R U L) (L - 35)) = 1) ∨
    ((U 34) = 6 ∧ (T U L 34) = 14 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 1 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0) ∨
    ((U 34) = 9 ∧ (T U L 34) = 9 ∧ (R U L 34) = 9 ∧ (Q U L 34) = 9 ∧ (carry U (L - 35)) = 0 ∧ (carry (T U L) (L - 35)) = 1 ∧ (carry (R U L) (L - 35)) = 0)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (((Q U L) 34 = 9 ∨ (Q U L) 34 = 18) ∧
  ((Q U L) 34 = 9 → carry (Q U L) 34 = 0 ∧ carry (Q U L) (L - 34) = 0) ∧
  nextColumns (Q U L) L 34 = 9 ∧ carry (nextColumns (Q U L) L) 34 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (34 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (34 + 1)) = 1) ∧
      ¬ ((Q U L) 34 = 9 ∧ carry (Q U L) 34 = 0 ∧ carry (Q U L) (L - 34) = 1 ∧
  nextColumns (Q U L) L 34 = 9 ∧ carry (nextColumns (Q U L) L) 34 = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0) ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → (((Q U L) 36 = 9 ∨ (Q U L) 36 = 18) ∧
  ((Q U L) 36 = 9 → carry (Q U L) 36 = 0 ∧ carry (Q U L) (L - 36) = 0) ∧
  nextColumns (Q U L) L 36 = 9 ∧ carry (nextColumns (Q U L) L) 36 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (36 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (36 + 1)) = 1) ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (((U 34) = 4 ∧ (U 35) = 5 ∧ (P 35) = 3 ∧ (P 35) - (A 34) = 2) ∨
  ((U 34) = 5 ∧ (U 35) = 10 ∧ (P 35) = 7 ∧ (P 35) - (A 34) = 5) ∨
  ((U 34) = 6 ∧ (Q U L 34) = 18 ∧
    (((U 35) = 9 ∧ (P 35) = 5 ∧ (P 35) - (A 34) = 2) ∨
     ((U 35) = 12 ∧ (P 35) = 8 ∧ (P 35) - (A 34) = 5)))) ∧
      (A 35 = (P 35 - A 34) + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35)) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → (((Q U L) 38 = 9 ∨ (Q U L) 38 = 18) ∧
  ((Q U L) 38 = 9 → carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 0) ∧
  nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0 ∧
  carry (nextColumns (Q U L) L) ((L + 1) - (38 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - (38 + 1)) = 1))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ (A 35 = 5 + 9 * carry A (V - 35) ∧ carry A 36 = carry A (V - 35)) ∧
        (((T U L 35) = 4 ∧ (R U L 35) = 10 ∧ (Q U L 35) = 0 ∧ (carry U (L - 36)) = 0 ∧ (carry (T U L) (L - 36)) = 1 ∧ (carry (R U L) (L - 36)) = 0) ∨
  ((T U L 35) = 5 ∧ (R U L 35) = 12 ∧ (Q U L 35) = 5 ∧ (carry U (L - 36)) = 1 ∧ (carry (T U L) (L - 36)) = 1 ∧ (carry (R U L) (L - 36)) = 1))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ (A 36 = 5 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ (A 36 = 4 + 9 * carry A (V - 36) ∧ carry A 37 = carry A (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ (Q U L 36 = 9 ∧ carry (Q U L) 36 = 0 ∧ carry (Q U L) (L - 36) = 1 ∧
      nextColumns (Q U L) L 36 = 9 ∧ carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 3 ∧ (Q U L 37) = 7 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 4 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 1 ∧ (R U L 37) = 4 ∧ (Q U L 37) = 10 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 0 ∧ (T U L 37) = 2 ∧ (R U L 37) = 5 ∧ (Q U L 37) = 11 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 0 ∧ (T U L 37) = 2 ∧ (R U L 37) = 6 ∧ (Q U L 37) = 14 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 1 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 1 ∧ (T U L 37) = 3 ∧ (R U L 37) = 7 ∧ (Q U L 37) = 15 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 1 ∧ (T U L 37) = 3 ∧ (R U L 37) = 7 ∧ (Q U L 37) = 16 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 1) ∨
  ((U 37) = 1 ∧ (T U L 37) = 4 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 1 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 4 ∧ (T U L 37) = 9 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0) ∨
  ((U 37) = 9 ∧ (T U L 37) = 9 ∧ (R U L 37) = 9 ∧ (Q U L 37) = 9 ∧ (carry U (L - 38)) = 0 ∧ (carry (T U L) (L - 38)) = 0 ∧ (carry (R U L) (L - 38)) = 0)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → (A 37 = P 37 - 4 + 9 * carry A (V - 37) ∧ carry A 38 = carry A (V - 37))) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ (Q U L 37 = 9 ∧ carry (Q U L) 37 = 0 ∧ carry (Q U L) (L - 37) = 1 ∧
      nextColumns (Q U L) L 37 = 9 ∧ carry (nextColumns (Q U L) L) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 0))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            (Q U L 38 = 9 ∧ carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 1 ∧
            nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0)))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      (((U 39) = 9 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 10 ∧ (T U L 39) = 1 ∧ (R U L 39) = 4 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 10 ∧ (T U L 39) = 1 ∧ (R U L 39) = 4 ∧ (Q U L 39) = 10 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 5 ∧ (Q U L 39) = 11 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 6 ∧ (Q U L 39) = 14 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 15 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 16 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 12 ∧ (T U L 39) = 4 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 14 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        (A 39 = (U 39 - 9) + 9 * carry A (V - 39) ∧ carry A 40 = carry A (V - 39)) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          (Q U L 39 = 9 ∧ carry (Q U L) 39 = 0 ∧ carry (Q U L) (L - 39) = 1 ∧
            nextColumns (Q U L) L 39 = 9 ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0))))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      U 39 ≠ 10 ∧ P 39 ≠ 0 ∧ Q U L 39 ≠ 10 ∧
      (U 39 = 9 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      (  ((U 39) = 9 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 5 ∧ (Q U L 39) = 11 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 6 ∧ (Q U L 39) = 14 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 15 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 16 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 12 ∧ (T U L 39) = 4 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 14 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0)))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      Q U L 39 ≠ 16 ∧
      (Q U L 39 = 9 ∨ Q U L 39 = 11 ∨ Q U L 39 = 14 ∨ Q U L 39 = 15) ∧
      (  ((U 39) = 9 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 5 ∧ (Q U L 39) = 11 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 11 ∧ (T U L 39) = 2 ∧ (R U L 39) = 6 ∧ (Q U L 39) = 14 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 1 ∧ (carry (R U L) (L - 40)) = 1) ∨
  ((U 39) = 11 ∧ (T U L 39) = 3 ∧ (R U L 39) = 7 ∧ (Q U L 39) = 15 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 12 ∧ (T U L 39) = 4 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 0 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0) ∨
  ((U 39) = 14 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0))) := Iff.rfl

theorem literal_FullFourteenResult (A P U : Nat → Nat) (V W L : Nat) :
    FullFourteenResult A P U V W L ↔
(((((((((((((((((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ (A 29 = 0 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)) ∧ carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧ ((Q U L 29 = 14 ∧ (U 30 = 4 ∨ U 30 = 5 ∨ U 30 = 6 ∨ U 30 = 9)) ∨ (Q U L 29 = 15 ∧ (U 30 = 4 ∨ U 30 = 6 ∨ U 30 = 7 ∨ U 30 = 8 ∨ U 30 = 9)) ∨ (Q U L 29 = 16 ∧ (U 30 = 9 ∨ U 30 = 10 ∨ U 30 = 11))) ∧ ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧ carry P (W - 30) = 0 ∧ (A 30 = P 30 + 9 * carry A (V - 30) ∧ carry A (30 + 1) = carry A (V - 30))) ∨ (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧ carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ ((Q U L 29 = 14 ∧ (P 30 = 0 ∨ P 30 = 1 ∨ P 30 = 2 ∨ P 30 = 5 ∨ P 30 = 10)) ∨ (Q U L 29 = 15 ∧ (P 30 = 0 ∨ P 30 = 2 ∨ P 30 = 3 ∨ P 30 = 4 ∨ P 30 = 5)) ∨ (Q U L 29 = 16 ∧ (P 30 = 5 ∨ P 30 = 6 ∨ P 30 = 7)))) ∧
    ¬ (((Q U L 29) = 14 ∧ ((Q U L 30) = 3 ∨ (Q U L 30) = 8 ∨ (Q U L 30) = 12 ∨ (Q U L 30) = 17)) ∨
  ((Q U L 29) = 15 ∧ ((Q U L 30) = 2 ∨ (Q U L 30) = 7 ∨ (Q U L 30) = 11 ∨ (Q U L 30) = 16)) ∨
  ((Q U L 29) = 16 ∧ ((Q U L 30) = 1 ∨ (Q U L 30) = 6 ∨ (Q U L 30) = 10 ∨ (Q U L 30) = 15)))) ∧
    (((Q U L 29) = 14 ∧ (((U 30) = 4 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 1 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 4 ∧ (T U L 30) = 10 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 5 ∧ (T U L 30) = 12 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 16 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
  ((Q U L 29) = 15 ∧ (((U 30) = 4 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 6 ∧ (T U L 30) = 14 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 10 ∧ (Q U L 30) = 1 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 12 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 12 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 7 ∧ (T U L 30) = 16 ∧ (R U L 30) = 13 ∧ (Q U L 30) = 8 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 14 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 14 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1))) ∨
  ((Q U L 29) = 16 ∧ (((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 1 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 1 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 8 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 3 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 16 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 17 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0)))) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 →     P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      (A (30 + 1) = P (30 + 1) - P 30 + 9 * carry A (V - (30 + 1)) ∧ carry A ((30 + 1) + 1) = carry A (V - (30 + 1))) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → ((7 = 7 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
    (7 = 9 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1))))) ∧
      (P 31 + 1 = P 30 → ((9 = 7 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 7 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 4 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 13 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 16 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 18 ∧ (R U L 30) = 17 ∧ (Q U L 30) = 15 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 9 ∧ (T U L 30) = 0 ∧ (R U L 30) = 0 ∧ (Q U L 30) = 2 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0))) ∨
    (9 = 9 ∧ (((Q U L 29) = 14 ∧ (U 30) = 5 ∧ (T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 6 ∧ (T U L 30) = 13 ∧ (R U L 30) = 6 ∧ (Q U L 30) = 14 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 14 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 7 ∧ (T U L 30) = 15 ∧ (R U L 30) = 11 ∧ (Q U L 30) = 3 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 8 ∧ (T U L 30) = 17 ∧ (R U L 30) = 15 ∧ (Q U L 30) = 12 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 15 ∧ (U 30) = 9 ∧ (T U L 30) = 9 ∧ (R U L 30) = 9 ∧ (Q U L 30) = 0 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 1) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 10 ∧ (T U L 30) = 2 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
      ((Q U L 29) = 16 ∧ (U 30) = 11 ∧ (T U L 30) = 4 ∧ (R U L 30) = 8 ∧ (Q U L 30) = 18 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1))))))) ∧
    (P 30 = 10 →
    9 ≤ A 31 ∧ P 31 ≤ 9 ∧ U 31 ≤ 9 ∧
    ((A 31 = 9 ∧ P 31 = 9 ∧ U 31 ≤ 1 ∧
      carry A (V - 32) = 1 ∧ carry A 32 = 0 ∧
      carry P (W - 31) = U 31 ∧ carry P 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ A 31 ∧ P 31 + 10 = A 31 ∧
      U 31 + 9 = A 31 ∧ carry P (W - 31) = 0 ∧
      (A 31 = (A 31 - 9) + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31)) ∧ carry P 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    (P 30 = 10 → Q U L 29 = 14 ∧ U 30 = 5 ∧
    (((T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 5 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 11 ∧ (R U L 30) = 2 ∧ (Q U L 30) = 6 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
  ((T U L 30) = 11 ∧ (R U L 30) = 3 ∧ (Q U L 30) = 7 ∧ (carry U (L - 31)) = 0 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 9 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 0) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 4 ∧ (Q U L 30) = 10 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 0 ∧ (carry (R U L) (L - 31)) = 1) ∨
  ((T U L 30) = 12 ∧ (R U L 30) = 5 ∧ (Q U L 30) = 11 ∧ (carry U (L - 31)) = 1 ∧ (carry (T U L) (L - 31)) = 1 ∧ (carry (R U L) (L - 31)) = 0)) ∧
    carry U 31 = 0 ∧ carry (T U L) 31 = 1 ∧ carry (R U L) 31 = 0 ∧
    (A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5 ∧
      carry U (L - 31) = 0 ∧ carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 0) ∧
    (9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8 ∧
      (A 31 = 9 + 9 * carry A (V - 31) ∧
  carry A (31 + 1) = carry A (V - 31)) ∧ carry P 32 = 0 ∧ carry U (L - 32) = 1 ∧
      (((Q U L 30) = 9 ∧ (T U L 31) = 9 ∧ (R U L 31) = 9 ∧ (Q U L 31) = 18 ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 0 ∧ (carry (R U L) (L - 32)) = 0) ∨
  ((Q U L 30) = 10 ∧ (T U L 31) = 9 ∧ (R U L 31) = 9 ∧ (Q U L 31) = 9 ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 0 ∧ (carry (R U L) (L - 32)) = 1) ∨
  ((Q U L 30) = 11 ∧ (T U L 31) = 9 ∧ (R U L 31) = 0 ∧ ((Q U L 31) = 0 ∨ (Q U L 31) = 1) ∧ (carry U (L - 32)) = 1 ∧ (carry (T U L) (L - 32)) = 1 ∧ (carry (R U L) (L - 32)) = (Q U L 31)))))) ∧
    (P 30 = 10 → 9 ≤ Q U L 30 →
    8 ≤ P 32 ∧ P 32 ≤ 18 ∧ 9 ≤ U 32 ∧ U 32 ≤ 18 ∧
    carry U 32 = 0 ∧ carry (T U L) 32 = 1 ∧ carry (R U L) 32 = 0 ∧
    ((P (31 + 1) = 8 ∧ U (31 + 1) = 16 ∧ (A (31 + 1) = 9 ∧ carry A ((31 + 1) + 1) = 1 ∧ carry A (V - (31 + 1)) = 0) ∧
    carry P (W - (31 + 1)) = 0 ∧ carry P (31 + 2) = 0) ∨
  (P (31 + 1) = 9 ∧ (U (31 + 1) = 17 ∨ U (31 + 1) = 18) ∧
    (A (31 + 1) = 0 + 9 * carry A (V - (31 + 1)) ∧
  carry A ((31 + 1) + 1) = carry A (V - (31 + 1))) ∧ carry P (31 + 2) = 0 ∧ 31 + 2 < V ∧ 31 + 4 < L) ∨
  (10 ≤ P (31 + 1) ∧ P (31 + 1) = U (31 + 1) + 1 ∧
    (A (31 + 1) = (U (31 + 1) - 8) + 9 * carry A (V - (31 + 1)) ∧
  carry A ((31 + 1) + 1) = carry A (V - (31 + 1))) ∧ carry P (W - (31 + 1)) = 1 ∧
    carry P (31 + 2) = 1 ∧ 31 + 2 < V ∧ 31 + 4 < L)) ∧ (((Q U L 30) = 9 ∧ (Q U L 31) = 18 ∧ ((U 32) = 9 ∨ (U 32) = 10 ∨ (U 32) = 11 ∨ (U 32) = 12 ∨ (U 32) = 14)) ∨
  ((Q U L 30) = 10 ∧ (Q U L 31) = 9 ∧ ((U 32) = 9 ∨ (U 32) = 12 ∨ (U 32) = 13 ∨ (U 32) = 14)) ∨
  ((Q U L 30) = 11 ∧ (Q U L 31) = 0 ∧ ((U 32) = 9 ∨ (U 32) = 14 ∨ (U 32) = 15 ∨ (U 32) = 16 ∨ (U 32) = 17)) ∨
  ((Q U L 30) = 11 ∧ (Q U L 31) = 1 ∧ ((U 32) = 17 ∨ (U 32) = 18))) ∧
    ((Q U L 30 = 9 ∨ Q U L 30 = 10) →
      P 32 = U 32 + 1 ∧ (A 32 = (U 32 - 8) + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧
      carry P (W - 32) = 1 ∧ carry P 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    (P 32 = 8 → Q U L 30 = 11 ∧ Q U L 31 = 0))) ∧
    (P 30 = 10 → Q U L 30 = 9 →
    Q U L 32 ≠ 4 ∧ Q U L 32 ≠ 13 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 10 ∧ P 32 = 11 ∧ (A 32 = 2 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32))) ∨
     (U 32 = 11 ∧ P 32 = 12 ∧ (A 32 = 3 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 31 = 0 ∧ U 32 ≠ 17 ∧ U 32 ≠ 18 ∧
    Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 9 ∧
    Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧ Q U L 32 ≠ 18 ∧
    ((U 32 = 9 ∧ P 32 = 10 ∧ (A 32 = 1 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 14 ∧ P 32 = 15 ∧ (A 32 = 6 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 15 ∧ P 32 = 16 ∧ (A 32 = 7 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1) ∨
     (U 32 = 16 ∧ P 32 = 8 ∧ (A 32 = 9 ∧ carry A (32 + 1) = 1 ∧ carry A (V - 32) = 0) ∧
       carry P (W - 32) = 0 ∧ carry P 33 = 0) ∨
     (U 32 = 16 ∧ P 32 = 17 ∧ (A 32 = 8 + 9 * carry A (V - 32) ∧
  carry A (32 + 1) = carry A (V - 32)) ∧ carry P 33 = 1)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    nextColumns (Q U L) L 32 ≤ 2 ∧
    carry (nextColumns (Q U L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q U L 32 = 0 ∨ Q U L 32 = 1 ∨ Q U L 32 = 2 ∨ Q U L 32 = 10 ∨ Q U L 32 = 11) ∧
    ((((U 32) = 9 ∨ (U 32) = 14) ∧ (T U L 32) = 9 ∧ (R U L 32) = 0 ∧ ((Q U L 32) = 0 ∨ (Q U L 32) = 1) ∧ (carry U (L - 33)) = 1 ∧ (carry (T U L) (L - 33)) = 1 ∧ (carry (R U L) (L - 33)) = (Q U L 32)) ∨
  ((U 32) = 15 ∧ (T U L 32) = 10 ∧ (R U L 32) = 1 ∧ (Q U L 32) = 2 ∧ (carry U (L - 33)) = 0 ∧ (carry (T U L) (L - 33)) = 0 ∧ (carry (R U L) (L - 33)) = 0) ∨
  ((U 32) = 16 ∧ (T U L 32) = 12 ∧ (R U L 32) = 5 ∧ ((Q U L 32) = 10 ∨ (Q U L 32) = 11) ∧ (carry U (L - 33)) = 0 ∧ (carry (T U L) (L - 33)) = 0 ∧ (carry (R U L) (L - 33)) = (Q U L 32) - 10)))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    U 32 ≠ 15 ∧ Q U L 32 ≠ 2 ∧ (U 32 = 9 → Q U L 32 = 0) ∧
    ((U 32 = 9 ∧ Q U L 32 = 0) ∨
     (U 32 = 14 ∧ (Q U L 32 = 0 ∨ Q U L 32 = 1)) ∨
     (U 32 = 16 ∧ (Q U L 32 = 10 ∨ Q U L 32 = 11))))) ∧
    (P 30 = 10 → Q U L 30 = 11 →
    Q U L 32 ≠ 1 ∧
    (U 32 = 9 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 0 ∧
      (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧ P 33 = 8 ∧ (A 33 = 7 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33)) ∧ carry P 34 = 0 ∧
      carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∧
    (U 32 = 14 → Q U L 32 = 0 ∧ U 33 = 14 ∧ P 33 = 8 ∧ (A 33 = 2 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33)) ∧ carry P 34 = 0 ∧
      Q U L 33 ≠ 3 ∧
      ((T U L 33 = 9 ∧ R U L 33 = 0 ∧ (Q U L 33 = 0 ∨ Q U L 33 = 1) ∧
        carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) = Q U L 33) ∨
       (T U L 33 = 10 ∧ R U L 33 = 1 ∧ Q U L 33 = 2 ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 0 ∧ carry (R U L) (L - 34) = 0) ∨
       (T U L 33 = 10 ∧ R U L 33 = 2 ∧ (Q U L 33 = 4 ∨ Q U L 33 = 5) ∧
        carry U (L - 34) = 1 ∧ carry (T U L) (L - 34) = 1 ∧ carry (R U L) (L - 34) + 4 = Q U L 33))) ∧
    (U 32 = 16 → U 33 = 9 ∧ T U L 33 = 9 ∧ R U L 33 = 9 ∧ P 33 = 10 ∧ carry P 34 = 1 ∧
      carry U (L - 34) = 0 ∧ carry (T U L) (L - 34) = 0 ∧
      carry (R U L) (L - 34) = Q U L 32 - 10 ∧
      (Q U L 32 = 10 → Q U L 33 = 18) ∧ (Q U L 32 = 11 → Q U L 33 = 9) ∧
      (P 32 = 17 → 33 < V ∧ (A 33 = 2 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33))) ∧
      (P 32 = 8 → ((33 < V ∧ (A 33 = 0 + 9 * carry A (V - 33) ∧
  carry A (33 + 1) = carry A (V - 33))) ∨ 33 = V))))) ∧
    ((P 30 = 10 → Q U L 30 = 11 →
  (U 32 = 9 → Q U L 33 = 1 →
    34 < V ∧ (U 34 = 17 ∨ U 34 = 18) ∧ P 34 = 9 ∧ (A 34 = 2 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∧ carry P 35 = 0) ∧
  (U 32 = 14 → Q U L 33 ≠ 1 ∧
    (Q U L 33 = 0 →
      U 34 = 9 ∧ T U L 34 = 9 ∧ R U L 34 = 0 ∧ (Q U L 34 = 0 ∨ Q U L 34 = 1) ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧
      carry (R U L) (L - 35) = Q U L 34 ∧
      ((P 34 = 1 ∧ (A 34 = 9 ∧ carry A (34 + 1) = 1 ∧ carry A (V - 34) = 0) ∧ carry P 35 = 0) ∨
       (P 34 = 10 ∧ (A 34 = 8 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∧ carry P 35 = 1)))) ∧
  (U 32 = 16 → U 34 ≤ 9 ∧
    (33 = V → U 34 = 1) ∧
    (Q U L 32 = 10 → U 34 = 0 ∨ U 34 = 1) ∧
    (Q U L 32 = 11 → U 34 = 1 ∨ U 34 = 2 ∨ U 34 = 3 ∨ U 34 = 4 ∨ U 34 = 9))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 33 = 18 ∧
  Q U L 34 ≠ 4 ∧ Q U L 34 ≠ 8 ∧ Q U L 34 ≠ 12 ∧
  Q U L 34 ≠ 13 ∧ Q U L 34 ≠ 17 ∧ Q U L 34 ≠ 18 ∧
  (((U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 10 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 0 ∧ T U L 34 = 2 ∧ R U L 34 = 5 ∧ Q U L 34 = 11 ∧
      carry U (L - 35) = 1 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 14 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 0) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 7 ∧ Q U L 34 = 15 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 0 ∧ carry (R U L) (L - 35) = 1) ∨
    (U 34 = 1 ∧ T U L 34 = 3 ∧ R U L 34 = 8 ∧ Q U L 34 = 16 ∧
      carry U (L - 35) = 0 ∧ carry (T U L) (L - 35) = 1 ∧ carry (R U L) (L - 35) = 0)) ∧
   (U 34 = 0 → 35 < V ∧ P 34 = 9 ∧ carry P 35 = 1 ∧
     carry P (W - 34) = 0 ∧ carry P (W - 35) = 0 ∧
     ((A 34 = 7 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34)) ∨ (A 34 = 9 + 9 * carry A (V - 34) ∧
  carry A (34 + 1) = carry A (V - 34))))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 →
  Q U L 34 ≠ 10 ∧
  (Q U L 34 = 11 ∨ Q U L 34 = 14 ∨ Q U L 34 = 15 ∨ Q U L 34 = 16) ∧
  (U 34 = 0 → Q U L 34 = 11 ∧ 36 < V ∧
    P 35 = 9 ∧ U 35 = 9 ∧ T U L 35 = 9 ∧ R U L 35 = 18 ∧
    (Q U L 35 = 16 ∨ Q U L 35 = 17) ∧
    carry U 35 = 0 ∧ carry (T U L) 35 = 0 ∧ carry (R U L) 35 = 0 ∧
    carry P 36 = 1 ∧ carry P (W - 36) = 0 ∧
    carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 0 ∧
    carry (R U L) (L - 35) = 1 ∧
    ((A 35 = 2 + 9 * carry A (V - 35) ∧
  carry A (35 + 1) = carry A (V - 35)) ∨ (A 35 = 0 + 9 * carry A (V - 35) ∧
  carry A (35 + 1) = carry A (V - 35)))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  U 36 ≠ 9 ∧ 10 ≤ U 36 ∧ U 36 ≤ 14 ∧ P 36 + 10 = U 36 ∧ P 36 ≤ 4 ∧ carry P 37 = 0 ∧
  (Q U L 35 = 16 → U 36 ≤ 12) ∧ (Q U L 35 = 17 → 12 ≤ U 36) ∧
  ((37 < V ∧ ∃ base, base ≤ 4 ∧ (A 36 = base + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧ (P 36 = base ∨ P 36 = base + 2)) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ (A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
    ((37 < V ∧ (A 36 = (P 36) + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧
    (P 36 ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ P 36 + 10 ∧
    P 36 ≤ U (36 + 1) ∧ U (36 + 1) ≤ P 36 + 10 ∧
    ((P 36 ≤ P (36 + 1) ∧ P (36 + 1) ≤ P 36 + 9 ∧
      (A (36 + 1) = (P (36 + 1) - P 36) + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (0 < P 36 ∧ P (36 + 1) + 1 = P 36 ∧ U (36 + 1) + 1 = 2 * P 36 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 1 ∧ carry A (V - (36 + 1)) = 0 ∧
      carry A (V - (36 + 2)) = 0 ∧ carry A (36 + 2) = 1 ∧
      carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = P 36 + 10 ∧ U (36 + 1) = 2 * P 36 + 1 ∧
      A (36 + 1) = 9 ∧ carry A (V - 36) = 0 ∧ carry A (V - (36 + 1)) = 1 ∧
      carry A (V - (36 + 2)) = 1 ∧ carry A (36 + 2) = 0 ∧
      carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (37 < V ∧ ∃ base, base ≤ 2 ∧ P 36 = base + 2 ∧ (A 36 = base + 9 * carry A (V - 36) ∧
  carry A (36 + 1) = carry A (V - 36)) ∧
    (base ≤ P (36 + 1) + 1 ∧ P (36 + 1) ≤ base + 10 ∧
    base + 2 ≤ U (36 + 1) ∧ U (36 + 1) ≤ base + 12 ∧
    ((base ≤ P (36 + 1) ∧ P (36 + 1) ≤ base + 9 ∧
      (A (36 + 1) = (P (36 + 1) - base) + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L ∧
      ((P (36 + 1) ≤ 8 ∧ U (36 + 1) = P (36 + 1) + base + 2 ∧ carry P (W - (36 + 1)) = 0) ∨
       (P (36 + 1) = 9 ∧ U (36 + 1) = base + 11 + carry P (W - (36 + 1))) ∨
       (10 ≤ P (36 + 1) ∧ U (36 + 1) + 7 = P (36 + 1) + base ∧ carry P (W - (36 + 1)) = 1))) ∨
     (0 < base ∧ P (36 + 1) + 1 = base ∧ U (36 + 1) = 2 * base + 1 ∧
      (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 1 ∧ carry A (V - (36 + 1)) = 0) ∧ carry P (W - (36 + 1)) = 0) ∨
     (P (36 + 1) = base + 10 ∧ U (36 + 1) = 2 * base + 3 ∧
      (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 0 ∧ carry A (V - (36 + 1)) = 1) ∧ carry P (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ (A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0) ∧
    (((36 + 1 = V ∧ P (36 + 1) = 10 ∧ U (36 + 1) = 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1) ∨
     (36 + 1 < V ∧ ∃ base, base ≤ 8 ∧ (A (36 + 1) = base + 9 * carry A (V - (36 + 1)) ∧
  carry A ((36 + 1) + 1) = carry A (V - (36 + 1))) ∧
      P (36 + 1) = base + 10 ∧ U (36 + 1) = base + 2 ∧
      carry P (W - (36 + 1)) = 1 ∧ carry P (36 + 2) = 1 ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (36 + 1 < V ∧ (A (36 + 1) = 9 ∧ carry A ((36 + 1) + 1) = 1 ∧ carry A (V - (36 + 1)) = 0) ∧ P (36 + 1) = 9 ∧
      (U (36 + 1) = 10 ∨ U (36 + 1) = 11) ∧
      carry P (36 + 2) = 0 ∧ carry A (V - (36 + 2)) = 0))))))) ∧
    (P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
  37 < V ∧
  (Q U L 35 = 16 → U 36 = 11 → U 37 ≠ 2) ∧
  ((A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0) →
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ (A 37 = base + 9 * carry A (V - 37) ∧
  carry A (37 + 1) = carry A (V - 37)) ∧
      P 37 = base + 10 ∧ U 37 = base + 2 ∧
      carry P (W - 37) = 1 ∧ carry P 38 = 1 ∧ 38 < V ∧ 40 < L) ∨
     ((A 37 = 9 ∧ carry A (37 + 1) = 1 ∧ carry A (V - 37) = 0) ∧ P 37 = 9 ∧ (U 37 = 10 ∨ U 37 = 11) ∧
      carry P 38 = 0 ∧ carry A (V - 38) = 0)))) := Iff.rfl

theorem literal_ParentWitness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) :
    ParentWitness t d a p L V W ↔
(((((
        (
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23 ∧
        ((columnSum p W 23 = 9 ∧ columnSum d L 23 = 9 ∧ T (columnSum d L) L 23 = 9 ∧ R (columnSum d L) L 23 = 0 ∧ Q (columnSum d L) L 23 = 1 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 10 ∧ R (columnSum d L) L 23 = 1 ∧ Q (columnSum d L) L 23 = 2 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 6 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1))
        ) ∧
        (Q (columnSum d L) L 23 = 1 →
    25 ≤ V ∧ 27 ≤ L ∧
    (columnSum a V) 23 = 6 + 9 * carry (columnSum a V) (V - 23) ∧
    carry (columnSum a V) 24 = carry (columnSum a V) (V - 23) ∧
    carry (columnSum p W) 24 = 1 ∧ carry (columnSum p W) (W - 24) = 0 ∧
    (((columnSum p W) 24 = 7 ∧ (columnSum d L) 24 = 17 ∧ T (columnSum d L) L 24 = 14 ∧ R (columnSum d L) L 24 = 9 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 0 ∧ carry (R (columnSum d L) L) (L - 25) = 1) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 8 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 0) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 1)))
        ) ∧
        (Q (columnSum d L) L 23 = 1 →
          (
   26 ≤ V ∧ 28 ≤ L ∧
    (columnSum a V) 24 = (columnSum p W) 24 - 6 + 9 * carry (columnSum a V) (V - 24) ∧
    carry (columnSum a V) 25 = carry (columnSum a V) (V - 24) ∧ carry (columnSum p W) 25 = 0 ∧
    (((columnSum p W) 24 = 7 ∧ ((columnSum p W) 25 = 2 ∨ (columnSum p W) 25 = 11) ∧
      (columnSum d L) 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧ R (columnSum d L) L 25 = 9 ∧ Q (columnSum d L) L 25 = 9 ∧
      carry (columnSum d L) (L - 26) = 0 ∧ carry (T (columnSum d L) L) (L - 26) = 0 ∧ carry (R (columnSum d L) L) (L - 26) = 1) ∨
     ((columnSum p W) 24 = 8 ∧ ((columnSum p W) 25 = 1 ∨ (columnSum p W) 25 = 10) ∧
      (columnSum d L) 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧ R (columnSum d L) L 25 = 0 ∧ Q (columnSum d L) L 25 = 1 + carry (R (columnSum d L) L) (L - 26) ∧
      carry (columnSum d L) (L - 26) = 0 ∧ carry (T (columnSum d L) L) (L - 26) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 0))
          ) ∧
          (Q (columnSum d L) L 24 = 9 → Q (columnSum d L) L 25 = 9 →
            carry (Q (columnSum d L) L) (L - 25) = 1 ∧
            carry (Q (columnSum d L) L) (L - 26) = 1 ∧
            (
   ((columnSum d L) 26 = 1 ∧ T (columnSum d L) L 26 = 4 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 2 ∧ T (columnSum d L) L 26 = 6 ∧ R (columnSum d L) L 26 = 14 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 1 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 17 ∧ Q (columnSum d L) L 26 = 14 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 0) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 17 ∧ Q (columnSum d L) L 26 = 15 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 18 ∧ Q (columnSum d L) L 26 = 16 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 1 ∧ carry (R (columnSum d L) L) (L - 27) = 0) ∨
    ((columnSum d L) 26 = 4 ∧ T (columnSum d L) L 26 = 9 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 0 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 9 ∧ T (columnSum d L) L 26 = 9 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 0 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1)
            )))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
         Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 →
          29 ≤ V ∧ 31 ≤ L ∧ columnSum p W 27 = 11 ∧ carry (columnSum p W) 27 = 0 ∧
          carry (columnSum a V) 28 = carry (columnSum a V) (V - 27) ∧
          (columnSum d L 27 = 9 ∧ T (columnSum d L) L 27 = 9 ∧ R (columnSum d L) L 27 = 9 ∧
           carry (columnSum d L) 27 = 1 ∧ carry (T (columnSum d L) L) 27 = 1 ∧ carry (R (columnSum d L) L) 27 = 0 ∧
           carry (columnSum d L) (L - 28) = 0 ∧ carry (T (columnSum d L) L) (L - 28) = 0 ∧
           carry (R (columnSum d L) L) (L - 28) = 1 ∧
           (Q (columnSum d L) L 27 = 9 ∧ carry (Q (columnSum d L) L) 27 = 0 ∧
            carry (Q (columnSum d L) L) (L - 27) = 1 ∧ nextColumns (Q (columnSum d L) L) L 27 = 9 ∧
            carry (nextColumns (Q (columnSum d L) L) L) 27 = 1 ∧
            carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 27 = 0)) ∧
          ((columnSum p W 25 = 2 ∧ columnSum a V 27 = 5 + 9 * carry (columnSum a V) (V - 27)) ∨
           (columnSum p W 25 = 11 ∧ columnSum a V 27 = 3 + 9 * carry (columnSum a V) (V - 27))))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          ((columnSum d L 29 = 9 →
            ((columnSum p W) 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ (columnSum p W) 28 = 9 ∧ (columnSum p W) 29 = 9 ∧ Q (columnSum d L) L 29 = 16 ∧
    ((columnSum a V) 29 = 3 + 9 * carry (columnSum a V) (V - 29) ∧ carry (columnSum a V) (29 + 1) = carry (columnSum a V) (V - 29)) ∧ (columnSum d L) 30 = 12 ∧ (columnSum p W) 30 = 2 ∧ (columnSum a V) 30 = 9 ∧
    carry (columnSum a V) (V - 29) = 1 ∧ carry (columnSum a V) (V - 30) = 0 ∧ carry (columnSum a V) (V - 31) = 0 ∧
    carry (columnSum a V) 31 = 1 ∧ T (columnSum d L) L 30 = 4 ∧ carry (columnSum d L) (L - 31) = 0 ∧
    carry (columnSum d L) 30 = 0 ∧ carry (T (columnSum d L) L) 30 = 0 ∧ carry (R (columnSum d L) L) 30 = 1 ∧
    ((R (columnSum d L) L 30 = 8 ∧ Q (columnSum d L) L 30 = 17 ∧ carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 0) ∨
     (R (columnSum d L) L 30 = 8 ∧ Q (columnSum d L) L 30 = 18 ∧ carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 1) ∨
     (R (columnSum d L) L 30 = 9 ∧ Q (columnSum d L) L 30 = 9 ∧ carry (T (columnSum d L) L) (L - 31) = 1 ∧ carry (R (columnSum d L) L) (L - 31) = 0)))) ∧
           (columnSum d L 29 = 14 →
            (((columnSum p W) 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ (columnSum p W) 28 = 9 ∧ (columnSum p W) 29 = 4 ∧ ((columnSum a V) 29 = 0 + 9 * carry (columnSum a V) (V - 29) ∧ carry (columnSum a V) (29 + 1) = carry (columnSum a V) (V - 29)) ∧ carry (columnSum d L) 30 = 1 ∧ carry (T (columnSum d L) L) 30 = 0 ∧ carry (R (columnSum d L) L) 30 = 1 ∧ ((Q (columnSum d L) L 29 = 14 ∧ ((columnSum d L) 30 = 4 ∨ (columnSum d L) 30 = 5 ∨ (columnSum d L) 30 = 6 ∨ (columnSum d L) 30 = 9)) ∨ (Q (columnSum d L) L 29 = 15 ∧ ((columnSum d L) 30 = 4 ∨ (columnSum d L) 30 = 6 ∨ (columnSum d L) 30 = 7 ∨ (columnSum d L) 30 = 8 ∨ (columnSum d L) 30 = 9)) ∨ (Q (columnSum d L) L 29 = 16 ∧ ((columnSum d L) 30 = 9 ∨ (columnSum d L) 30 = 10 ∨ (columnSum d L) 30 = 11))) ∧ ((32 ≤ V ∧ 34 ≤ L ∧ (columnSum p W) 30 ≤ 7 ∧ (columnSum d L) 30 = (columnSum p W) 30 + 4 ∧ carry (columnSum p W) (W - 30) = 0 ∧ ((columnSum a V) 30 = (columnSum p W) 30 + 9 * carry (columnSum a V) (V - 30) ∧ carry (columnSum a V) (30 + 1) = carry (columnSum a V) (V - 30))) ∨ (Q (columnSum d L) L 29 = 14 ∧ (columnSum p W) 30 = 10 ∧ (columnSum d L) 30 = 5 ∧ (columnSum a V) 30 = 9 ∧ carry (columnSum a V) (V - 29) = 0 ∧ carry (columnSum a V) (V - 30) = 1 ∧ carry (columnSum a V) (V - 31) = 1 ∧ carry (columnSum a V) 31 = 0 ∧ carry (columnSum p W) (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ ((Q (columnSum d L) L 29 = 14 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 1 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 10)) ∨ (Q (columnSum d L) L 29 = 15 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 3 ∨ (columnSum p W) 30 = 4 ∨ (columnSum p W) 30 = 5)) ∨ (Q (columnSum d L) L 29 = 16 ∧ ((columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 6 ∨ (columnSum p W) 30 = 7)))))))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          ((29 ≤ V ∧ 31 ≤ L ∧ (
    ((columnSum a V) 27 = 9 ∧ (columnSum p W) 27 = 9 ∧ (columnSum d L) 27 = 9 ∧ T (columnSum d L) L 27 = 9 ∧ R (columnSum d L) L 27 = 18 ∧ Q (columnSum d L) L 27 = 16 ∧ carry (columnSum d L) (L - 28) = 1 ∧ carry (T (columnSum d L) L) (L - 28) = 0 ∧ carry (R (columnSum d L) L) (L - 28) = 0) ∨
    ((columnSum a V) 27 = 12 ∧ (columnSum p W) 27 = 2 ∧ (columnSum d L) 27 = 12 ∧ T (columnSum d L) L 27 = 4 ∧ R (columnSum d L) L 27 = 9 ∧ Q (columnSum d L) L 27 = 9 ∧ carry (columnSum d L) (L - 28) = 0 ∧ carry (T (columnSum d L) L) (L - 28) = 1 ∧ carry (R (columnSum d L) L) (L - 28) = 1) ∨
    ((columnSum a V) 27 = 13 ∧ (columnSum p W) 27 = 3 ∧ (columnSum d L) 27 = 13 ∧ T (columnSum d L) L 27 = 7 ∧ R (columnSum d L) L 27 = 14 ∧ Q (columnSum d L) L 27 = 9 ∧ carry (columnSum d L) (L - 28) = 1 ∧ carry (T (columnSum d L) L) (L - 28) = 0 ∧ carry (R (columnSum d L) L) (L - 28) = 1) ∨
    ((columnSum a V) 27 = 14 ∧ (columnSum p W) 27 = 4 ∧ (columnSum d L) 27 = 14 ∧ T (columnSum d L) L 27 = 8 ∧ R (columnSum d L) L 27 = 17 ∧ Q (columnSum d L) L 27 = 14 ∧ carry (columnSum d L) (L - 28) = 0 ∧ carry (T (columnSum d L) L) (L - 28) = 1 ∧ carry (R (columnSum d L) L) (L - 28) = 0) ∨
    ((columnSum a V) 27 = 14 ∧ (columnSum p W) 27 = 4 ∧ (columnSum d L) 27 = 14 ∧ T (columnSum d L) L 27 = 8 ∧ R (columnSum d L) L 27 = 17 ∧ Q (columnSum d L) L 27 = 15 ∧ carry (columnSum d L) (L - 28) = 0 ∧ carry (T (columnSum d L) L) (L - 28) = 1 ∧ carry (R (columnSum d L) L) (L - 28) = 1) ∨
    ((columnSum a V) 27 = 14 ∧ (columnSum p W) 27 = 4 ∧ (columnSum d L) 27 = 14 ∧ T (columnSum d L) L 27 = 9 ∧ R (columnSum d L) L 27 = 18 ∧ Q (columnSum d L) L 27 = 16 ∧ carry (columnSum d L) (L - 28) = 1 ∧ carry (T (columnSum d L) L) (L - 28) = 0 ∧ carry (R (columnSum d L) L) (L - 28) = 0)) ) ∧
           (columnSum d L 27 = 9 →
            ((columnSum d L) 28=12 →
    (columnSum d L) 29=9 →
    (columnSum d L) 31=9 →
    (columnSum p W) 31=16 →
    (columnSum d L) 32=6 →
    Q (columnSum d L) L 32=9 →
    (columnSum d L) 33=9 →
    (columnSum d L) 35=9 →
    Q (columnSum d L) L 35=0 →
    Q (columnSum d L) L 36=1 →
    Q (columnSum d L) L 37=8 →
    Q (columnSum d L) L 40=1 →
    ((((((((((((((41≤V ∧ 43≤L ∧ (columnSum p W) 38=10 ∧ (columnSum d L) 38=9 ∧ T (columnSum d L) L 38=9 ∧ R (columnSum d L) L 38=0 ∧ Q (columnSum d L) L 38=1 ∧
    carry (columnSum p W) (W-39)=0 ∧ carry (columnSum p W) 40=0 ∧
    carry (columnSum d L) 40=0 ∧ carry (T (columnSum d L) L) 40=1 ∧ carry (R (columnSum d L) L) 40=0 ∧
    carry (Q (columnSum d L) L) 39=0 ∧ nextColumns (Q (columnSum d L) L) L 39=9 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-40)=1 ∧
    (((columnSum p W) 39=4 ∧ (columnSum a V) 39=2+9*carry (columnSum a V) (V-39) ∧ carry (columnSum a V) 40=carry (columnSum a V) (V-39) ∧
      (columnSum d L) 39=5 ∧ T (columnSum d L) L 39=11 ∧ R (columnSum d L) L 39=4 ∧ Q (columnSum d L) L 39=8 ∧
      carry (columnSum d L) (L-40)=0 ∧ carry (T (columnSum d L) L) (L-40)=1 ∧ carry (R (columnSum d L) L) (L-40)=0) ∨
     ((columnSum p W) 39=5 ∧ (columnSum a V) 39=3+9*carry (columnSum a V) (V-39) ∧ carry (columnSum a V) 40=carry (columnSum a V) (V-39) ∧
      (columnSum d L) 39=6 ∧ T (columnSum d L) L 39=13 ∧ R (columnSum d L) L 39=8 ∧ Q (columnSum d L) L 39=17 ∧
      carry (columnSum d L) (L-40)=0 ∧ carry (T (columnSum d L) L) (L-40)=1 ∧ carry (R (columnSum d L) L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ (columnSum p W) 39=5 ∧ Q (columnSum d L) L 39=17 ∧
    (columnSum d L) 40=7 ∧ T (columnSum d L) L 40=14 ∧ R (columnSum d L) L 40=10 ∧
    carry (columnSum d L) (L-41)=0 ∧ carry (T (columnSum d L) L) (L-41)=1 ∧ carry (R (columnSum d L) L) (L-41)=1 ∧
    carry (columnSum d L) 41=0 ∧ carry (T (columnSum d L) L) 41=1 ∧ carry (R (columnSum d L) L) 41=1 ∧
    carry (Q (columnSum d L) L) 40=1 ∧
    nextColumns (Q (columnSum d L) L) L 40=9 ∧ nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q (columnSum d L) L) 41=0 ∧
    nextColumns (Q (columnSum d L) L) L 41=9 ∧ nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-42)=1 ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 40=9 ∧ carry (columnSum a V) (V-39)=1 ∧ carry (columnSum a V) (V-40)=0 ∧
      carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 41=1) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 40=8+9*carry (columnSum a V) (V-40) ∧ carry (columnSum a V) 41=carry (columnSum a V) (V-40))) ∧
    ((columnSum p W) 41=6 ∨ (columnSum p W) 41=7 ∨ (columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧
    (((columnSum d L) 41=8 ∧ T (columnSum d L) L 41=16 ∧ R (columnSum d L) L 41=13 ∧ Q (columnSum d L) L 41=8 ∧
      carry (columnSum d L) (L-42)=0 ∧ carry (T (columnSum d L) L) (L-42)=0 ∧ carry (R (columnSum d L) L) (L-42)=1) ∨
     ((columnSum d L) 41=9 ∧ T (columnSum d L) L 41=18 ∧ R (columnSum d L) L 41=18 ∧ Q (columnSum d L) L 41=17 ∧
      carry (columnSum d L) (L-42)=0 ∧ carry (T (columnSum d L) L) (L-42)=1 ∧ carry (R (columnSum d L) L) (L-42)=0))) ∧
    ((columnSum p W) 41=7 ∨ (columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧
    (((columnSum p W) 41=7 ∧ carry (columnSum p W) 42=0 ∧ carry (columnSum p W) (W-41)=0) ∨
     (((columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧ carry (columnSum p W) 42=1 ∧ carry (columnSum p W) (W-41)=1)) ∧
    ((columnSum p W) 41=15 → (columnSum d L) 41=8 ∧ Q (columnSum d L) L 41=8) ∧
    ((columnSum p W) 41=7 ∨ (columnSum p W) 41=16 → (columnSum d L) 41=9 ∧ Q (columnSum d L) L 41=17) ∧
    (((columnSum p W) 40=2 ∧ (columnSum p W) 41=15 ∧ (columnSum a V) 41=5 ∧ carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 42=0 ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=2 ∧ (columnSum p W) 41=16 ∧ (columnSum a V) 41=6 ∧ carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 42=0 ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=7 ∧ (columnSum a V) 41=9 ∧ carry (columnSum a V) (V-40)=1 ∧ carry (columnSum a V) (V-41)=0 ∧
       carry (columnSum a V) (V-42)=0 ∧ carry (columnSum a V) 42=1) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=15 ∧ (columnSum a V) 41=7+9*carry (columnSum a V) (V-41) ∧ carry (columnSum a V) 42=carry (columnSum a V) (V-41) ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=16 ∧ (columnSum a V) 41=8+9*carry (columnSum a V) (V-41) ∧ carry (columnSum a V) 42=carry (columnSum a V) (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ (columnSum p W) 41=16 ∧ (columnSum d L) 41=9 ∧ Q (columnSum d L) L 41=17 ∧
    (columnSum p W) 42=9 ∧ carry (columnSum p W) 43=1 ∧ carry (columnSum p W) (W-42)=0 ∧ carry (columnSum p W) (W-43)=0 ∧
    (columnSum d L) 42=6 ∧ T (columnSum d L) L 42=13 ∧ carry (columnSum d L) (L-43)=1 ∧
    carry (columnSum d L) 43=0 ∧ carry (T (columnSum d L) L) 43=1 ∧ carry (R (columnSum d L) L) 43=0 ∧
    carry (Q (columnSum d L) L) 42=1 ∧ carry (Q (columnSum d L) L) 43=1 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 42=0 ∧
    nextColumns (Q (columnSum d L) L) L 42+1=Q (columnSum d L) L 42 ∧
    ((R (columnSum d L) L 42=7 ∧ Q (columnSum d L) L 42=15 ∧ carry (T (columnSum d L) L) (L-43)=0 ∧ carry (R (columnSum d L) L) (L-43)=0) ∨
     (R (columnSum d L) L 42=7 ∧ Q (columnSum d L) L 42=16 ∧ carry (T (columnSum d L) L) (L-43)=0 ∧ carry (R (columnSum d L) L) (L-43)=1) ∨
     (R (columnSum d L) L 42=8 ∧ Q (columnSum d L) L 42=17 ∧ carry (T (columnSum d L) L) (L-43)=1 ∧ carry (R (columnSum d L) L) (L-43)=0) ∨
     (R (columnSum d L) L 42=8 ∧ Q (columnSum d L) L 42=18 ∧ carry (T (columnSum d L) L) (L-43)=1 ∧ carry (R (columnSum d L) L) (L-43)=1)) ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 42=3+9*carry (columnSum a V) (V-42) ∧ carry (columnSum a V) 43=carry (columnSum a V) (V-42)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 42=1+9*carry (columnSum a V) (V-42) ∧ carry (columnSum a V) 43=carry (columnSum a V) (V-42)))) ∧
    (Q (columnSum d L) L 42=15 →
    45≤V ∧ 47≤L ∧ T (columnSum d L) L 43=9 ∧ R (columnSum d L) L 43=9 ∧ Q (columnSum d L) L 43=18 ∧
    carry (columnSum d L) (L-44)=1 ∧ carry (T (columnSum d L) L) (L-44)=0 ∧ carry (R (columnSum d L) L) (L-44)=0 ∧
    carry (T (columnSum d L) L) 44=1 ∧ carry (R (columnSum d L) L) 44=0 ∧ carry (Q (columnSum d L) L) 44=1 ∧
    nextColumns (Q (columnSum d L) L) L 43=15 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 43=11+carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-44) ∧
    carry (nextColumns (Q (columnSum d L) L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 42=9 ∧
    (((columnSum d L) 43=9 ∧ (columnSum p W) 43=9 ∧ carry (columnSum d L) 44=0) ∨ ((columnSum d L) 43=14 ∧ (columnSum p W) 43=4 ∧ carry (columnSum d L) 44=1)) ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 43+3=(columnSum p W) 43+9*carry (columnSum a V) (V-43) ∧ carry (columnSum a V) 44=carry (columnSum a V) (V-43)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 43+1=(columnSum p W) 43+9*carry (columnSum a V) (V-43) ∧ carry (columnSum a V) 44=carry (columnSum a V) (V-43))))) ∧
    (Q (columnSum d L) L 42=15 →
    46≤V ∧ 48≤L ∧ (columnSum d L) 43=14 ∧ (columnSum p W) 43=4 ∧
    9≤(columnSum d L) 44 ∧ (columnSum d L) 44≤11 ∧ 5≤(columnSum p W) 44 ∧ (columnSum p W) 44≤7 ∧ (columnSum p W) 44+4=(columnSum d L) 44 ∧
    carry (columnSum p W) (W-44)=0 ∧ carry (columnSum p W) 44=0 ∧ carry (columnSum p W) 45=0 ∧ carry (columnSum d L) 44=1 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 44=1 ∧
    Q (columnSum d L) L 44≠17 ∧ Q (columnSum d L) L 44≠18 ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 44+1=(columnSum p W) 44+9*carry (columnSum a V) (V-44) ∧ carry (columnSum a V) 45=carry (columnSum a V) (V-44)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 44+3=(columnSum p W) 44+9*carry (columnSum a V) (V-44) ∧ carry (columnSum a V) 45=carry (columnSum a V) (V-44))))) ∧
    (Q (columnSum d L) L 42=15 →
    carry (columnSum d L) 45=1 ∧ carry (T (columnSum d L) L) 45=0 ∧ carry (R (columnSum d L) L) 45=0 ∧
    (((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=1 ∧ Q (columnSum d L) L 44=2 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=2 ∧ Q (columnSum d L) L 44=5 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=6 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=7 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=4 ∧ Q (columnSum d L) L 44=9 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=10 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=11 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=14 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=15 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=8 ∧ Q (columnSum d L) L 44=16 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=0)))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44≠16)) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 →
      47≤V ∧ 49≤L ∧ (columnSum p W) 44=7 ∧ (columnSum p W) 45=11 ∧ carry (columnSum p W) 45=0 ∧ carry (columnSum p W) 46=1 ∧
      carry (columnSum p W) (W-45)=1 ∧ (columnSum d L) 45=9 ∧ T (columnSum d L) L 45=9 ∧ R (columnSum d L) L 45=18 ∧ Q (columnSum d L) L 45=17 ∧
      carry (columnSum d L) 46=1 ∧ carry (T (columnSum d L) L) 46=0 ∧ carry (R (columnSum d L) L) 46=1 ∧
      carry (columnSum d L) (L-46)=0 ∧ carry (T (columnSum d L) L) (L-46)=0 ∧ carry (R (columnSum d L) L) (L-46)=1 ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 45=5+9*carry (columnSum a V) (V-45) ∧ carry (columnSum a V) 46=carry (columnSum a V) (V-45)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 45=7+9*carry (columnSum a V) (V-45) ∧ carry (columnSum a V) 46=carry (columnSum a V) (V-45))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 →
      48≤V ∧ 50≤L ∧ ((columnSum d L) 46=2 ∨ (columnSum d L) 46=3 ∨ (columnSum d L) 46=4) ∧
      (Q (columnSum d L) L 46=1 ∨ Q (columnSum d L) L 46=2 ∨ Q (columnSum d L) L 46=3 ∨ Q (columnSum d L) L 46=6 ∨ Q (columnSum d L) L 46=7 ∨ Q (columnSum d L) L 46=8 ∨ Q (columnSum d L) L 46=10 ∨ Q (columnSum d L) L 46=11 ∨ Q (columnSum d L) L 46=12 ∨ Q (columnSum d L) L 46=15 ∨ Q (columnSum d L) L 46=16 ∨ Q (columnSum d L) L 46=17) ∧
      nextColumns (Q (columnSum d L) L) L 45=14 ∧
      (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 45=9 ∨
        nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 45=10) ∧
      carry (nextColumns (Q (columnSum d L) L) L) 46=1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 46=1 ∧
      (((columnSum d L) 46=2 ∧ (columnSum p W) 46=9) ∨ ((columnSum d L) 46=3 ∧ (columnSum p W) 46=10) ∨ ((columnSum d L) 46=4 ∧ (columnSum p W) 46=11)) ∧
      carry (columnSum p W) 47=1 ∧ carry (columnSum p W) (W-46)=1 ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 46+5=(columnSum p W) 46+9*carry (columnSum a V) (V-46) ∧ carry (columnSum a V) 47=carry (columnSum a V) (V-46)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 46+7=(columnSum p W) 46+9*carry (columnSum a V) (V-46) ∧ carry (columnSum a V) 47=carry (columnSum a V) (V-46))) ∧
      ((columnSum d L) 46=4 → T (columnSum d L) L 46=9 ∧ R (columnSum d L) L 46=18 ∧ Q (columnSum d L) L 46=17 ∧
       carry (columnSum d L) 47=0 ∧ carry (T (columnSum d L) L) 47=0 ∧ carry (R (columnSum d L) L) 47=1 ∧
       carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=0))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      49≤V ∧ 51≤L ∧ (columnSum p W) 46=11 ∧ (columnSum p W) 47=9 ∧ carry (columnSum p W) 48=1 ∧
      carry (columnSum d L) 48=0 ∧ carry (T (columnSum d L) L) 48=0 ∧ carry (R (columnSum d L) L) 48=0 ∧
      (((columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧ Q (columnSum d L) L 47=15 ∧
        carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=0 ∧
        carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0) ∨
       ((columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧ Q (columnSum d L) L 47=16 ∧
        carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=1 ∧
        carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0) ∨
       ((columnSum d L) 47=2 ∧ T (columnSum d L) L 47=4 ∧ R (columnSum d L) L 47=8 ∧ Q (columnSum d L) L 47=17 ∧
        carry (columnSum d L) (L-48)=0 ∧ carry (T (columnSum d L) L) (L-48)=0 ∧ carry (R (columnSum d L) L) (L-48)=0 ∧
        carry (columnSum p W) (W-47)=1 ∧ carry (columnSum p W) (W-48)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 47=3+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 47=5+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=2 →
      48≤V ∧ 50≤L ∧ (columnSum p W) 46=9 ∧ carry (columnSum p W) (W-47)=1 ∧
      9≤(columnSum p W) 47 ∧ (columnSum p W) 47≤14 ∧ (columnSum p W) 47=(columnSum d L) 47+9 ∧ (columnSum d L) 47≤5 ∧ carry (columnSum p W) 48=1 ∧
      carry (columnSum d L) 47=0 ∧ carry (T (columnSum d L) L) 47=0 ∧ carry (R (columnSum d L) L) 47=1 ∧
      (((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=10 ∧ Q (columnSum d L) L 46=1 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=0) ∨
       ((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=10 ∧ Q (columnSum d L) L 46=2 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=1) ∨
       ((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=11 ∧ Q (columnSum d L) L 46=3 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=1 ∧ carry (R (columnSum d L) L) (L-47)=0)))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 → (columnSum d L) 47=2 →
      50≤V ∧ 52≤L ∧ (columnSum p W) 47=9 ∧ (columnSum p W) 48=(columnSum d L) 48+9 ∧ carry (columnSum p W) 49=1 ∧
      carry (columnSum d L) 49=0 ∧ carry (T (columnSum d L) L) 49=0 ∧ carry (R (columnSum d L) L) 49=0 ∧
      (((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=0 ∧ Q (columnSum d L) L 48=1 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=2 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=3 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=1 ∧ R (columnSum d L) L 48=3 ∧ Q (columnSum d L) L 48=6 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=1 ∧ R (columnSum d L) L 48=3 ∧ Q (columnSum d L) L 48=7 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=4 ∧ Q (columnSum d L) L 48=8 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=5 ∧ Q (columnSum d L) L 48=10 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=5 ∧ Q (columnSum d L) L 48=11 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=3 ∧ R (columnSum d L) L 48=6 ∧ Q (columnSum d L) L 48=12 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=3 ∧ R (columnSum d L) L 48=7 ∧ Q (columnSum d L) L 48=15 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=2 ∧ T (columnSum d L) L 48=4 ∧ R (columnSum d L) L 48=8 ∧ Q (columnSum d L) L 48=16 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=2 ∧ T (columnSum d L) L 48=4 ∧ R (columnSum d L) L 48=8 ∧ Q (columnSum d L) L 48=17 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 48+3=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      49≤V ∧ 51≤L ∧ (columnSum p W) 47=9 ∧ (columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧
      carry (columnSum p W) 48=1 ∧ carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0 ∧
      carry (columnSum d L) 48=0 ∧ carry (T (columnSum d L) L) 48=0 ∧ carry (R (columnSum d L) L) 48=0 ∧ 9≤(columnSum d L) 48 ∧
      ((Q (columnSum d L) L 47=15 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=0) ∨
       (Q (columnSum d L) L 47=16 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 47=3+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 47=5+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      50≤V ∧ 52≤L ∧ Q (columnSum d L) L 47=15 ∧ carry (columnSum p W) 49=0 ∧
      carry (columnSum d L) 49=1 ∧ carry (T (columnSum d L) L) 49=1 ∧ carry (R (columnSum d L) L) 49=0 ∧
      nextColumns (Q (columnSum d L) L) L 48=9 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 48=9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 49=1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 49=1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-49)=0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-49)=0 ∧
      (((columnSum d L) 48=15 ∧ T (columnSum d L) L 48=10 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=3 ∧ (columnSum p W) 48=5 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=16 ∧ T (columnSum d L) L 48=13 ∧ R (columnSum d L) L 48=6 ∧ Q (columnSum d L) L 48=12 ∧ (columnSum p W) 48=6 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 48+3=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48))))))))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          columnSum d L 27 = 9 →
          ((columnSum d L) 28=12 →
    (columnSum d L) 29=9 →
    (columnSum d L) 31=9 →
    (columnSum p W) 31=16 →
    (columnSum d L) 32=6 →
    Q (columnSum d L) L 32=9 →
    (columnSum d L) 33=9 →
    (columnSum d L) 35=9 →
    Q (columnSum d L) L 35=0 →
    Q (columnSum d L) L 36=1 →
    Q (columnSum d L) L 37=8 →
    Q (columnSum d L) L 40=1 →
    (((((((((((((((41≤V ∧ 43≤L ∧ (columnSum p W) 38=10 ∧ (columnSum d L) 38=9 ∧ T (columnSum d L) L 38=9 ∧ R (columnSum d L) L 38=0 ∧ Q (columnSum d L) L 38=1 ∧
    carry (columnSum p W) (W-39)=0 ∧ carry (columnSum p W) 40=0 ∧
    carry (columnSum d L) 40=0 ∧ carry (T (columnSum d L) L) 40=1 ∧ carry (R (columnSum d L) L) 40=0 ∧
    carry (Q (columnSum d L) L) 39=0 ∧ nextColumns (Q (columnSum d L) L) L 39=9 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-40)=1 ∧
    (((columnSum p W) 39=4 ∧ (columnSum a V) 39=2+9*carry (columnSum a V) (V-39) ∧ carry (columnSum a V) 40=carry (columnSum a V) (V-39) ∧
      (columnSum d L) 39=5 ∧ T (columnSum d L) L 39=11 ∧ R (columnSum d L) L 39=4 ∧ Q (columnSum d L) L 39=8 ∧
      carry (columnSum d L) (L-40)=0 ∧ carry (T (columnSum d L) L) (L-40)=1 ∧ carry (R (columnSum d L) L) (L-40)=0) ∨
     ((columnSum p W) 39=5 ∧ (columnSum a V) 39=3+9*carry (columnSum a V) (V-39) ∧ carry (columnSum a V) 40=carry (columnSum a V) (V-39) ∧
      (columnSum d L) 39=6 ∧ T (columnSum d L) L 39=13 ∧ R (columnSum d L) L 39=8 ∧ Q (columnSum d L) L 39=17 ∧
      carry (columnSum d L) (L-40)=0 ∧ carry (T (columnSum d L) L) (L-40)=1 ∧ carry (R (columnSum d L) L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ (columnSum p W) 39=5 ∧ Q (columnSum d L) L 39=17 ∧
    (columnSum d L) 40=7 ∧ T (columnSum d L) L 40=14 ∧ R (columnSum d L) L 40=10 ∧
    carry (columnSum d L) (L-41)=0 ∧ carry (T (columnSum d L) L) (L-41)=1 ∧ carry (R (columnSum d L) L) (L-41)=1 ∧
    carry (columnSum d L) 41=0 ∧ carry (T (columnSum d L) L) 41=1 ∧ carry (R (columnSum d L) L) 41=1 ∧
    carry (Q (columnSum d L) L) 40=1 ∧
    nextColumns (Q (columnSum d L) L) L 40=9 ∧ nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q (columnSum d L) L) 41=0 ∧
    nextColumns (Q (columnSum d L) L) L 41=9 ∧ nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-42)=1 ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 40=9 ∧ carry (columnSum a V) (V-39)=1 ∧ carry (columnSum a V) (V-40)=0 ∧
      carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 41=1) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 40=8+9*carry (columnSum a V) (V-40) ∧ carry (columnSum a V) 41=carry (columnSum a V) (V-40))) ∧
    ((columnSum p W) 41=6 ∨ (columnSum p W) 41=7 ∨ (columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧
    (((columnSum d L) 41=8 ∧ T (columnSum d L) L 41=16 ∧ R (columnSum d L) L 41=13 ∧ Q (columnSum d L) L 41=8 ∧
      carry (columnSum d L) (L-42)=0 ∧ carry (T (columnSum d L) L) (L-42)=0 ∧ carry (R (columnSum d L) L) (L-42)=1) ∨
     ((columnSum d L) 41=9 ∧ T (columnSum d L) L 41=18 ∧ R (columnSum d L) L 41=18 ∧ Q (columnSum d L) L 41=17 ∧
      carry (columnSum d L) (L-42)=0 ∧ carry (T (columnSum d L) L) (L-42)=1 ∧ carry (R (columnSum d L) L) (L-42)=0))) ∧
    ((columnSum p W) 41=7 ∨ (columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧
    (((columnSum p W) 41=7 ∧ carry (columnSum p W) 42=0 ∧ carry (columnSum p W) (W-41)=0) ∨
     (((columnSum p W) 41=15 ∨ (columnSum p W) 41=16) ∧ carry (columnSum p W) 42=1 ∧ carry (columnSum p W) (W-41)=1)) ∧
    ((columnSum p W) 41=15 → (columnSum d L) 41=8 ∧ Q (columnSum d L) L 41=8) ∧
    ((columnSum p W) 41=7 ∨ (columnSum p W) 41=16 → (columnSum d L) 41=9 ∧ Q (columnSum d L) L 41=17) ∧
    (((columnSum p W) 40=2 ∧ (columnSum p W) 41=15 ∧ (columnSum a V) 41=5 ∧ carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 42=0 ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=2 ∧ (columnSum p W) 41=16 ∧ (columnSum a V) 41=6 ∧ carry (columnSum a V) (V-41)=0 ∧ carry (columnSum a V) 42=0 ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=7 ∧ (columnSum a V) 41=9 ∧ carry (columnSum a V) (V-40)=1 ∧ carry (columnSum a V) (V-41)=0 ∧
       carry (columnSum a V) (V-42)=0 ∧ carry (columnSum a V) 42=1) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=15 ∧ (columnSum a V) 41=7+9*carry (columnSum a V) (V-41) ∧ carry (columnSum a V) 42=carry (columnSum a V) (V-41) ∧ 43≤V ∧ 45≤L) ∨
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=16 ∧ (columnSum a V) 41=8+9*carry (columnSum a V) (V-41) ∧ carry (columnSum a V) 42=carry (columnSum a V) (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ (columnSum p W) 41=16 ∧ (columnSum d L) 41=9 ∧ Q (columnSum d L) L 41=17 ∧
    (columnSum p W) 42=9 ∧ carry (columnSum p W) 43=1 ∧ carry (columnSum p W) (W-42)=0 ∧ carry (columnSum p W) (W-43)=0 ∧
    (columnSum d L) 42=6 ∧ T (columnSum d L) L 42=13 ∧ carry (columnSum d L) (L-43)=1 ∧
    carry (columnSum d L) 43=0 ∧ carry (T (columnSum d L) L) 43=1 ∧ carry (R (columnSum d L) L) 43=0 ∧
    carry (Q (columnSum d L) L) 42=1 ∧ carry (Q (columnSum d L) L) 43=1 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 42=0 ∧
    nextColumns (Q (columnSum d L) L) L 42+1=Q (columnSum d L) L 42 ∧
    ((R (columnSum d L) L 42=7 ∧ Q (columnSum d L) L 42=15 ∧ carry (T (columnSum d L) L) (L-43)=0 ∧ carry (R (columnSum d L) L) (L-43)=0) ∨
     (R (columnSum d L) L 42=7 ∧ Q (columnSum d L) L 42=16 ∧ carry (T (columnSum d L) L) (L-43)=0 ∧ carry (R (columnSum d L) L) (L-43)=1) ∨
     (R (columnSum d L) L 42=8 ∧ Q (columnSum d L) L 42=17 ∧ carry (T (columnSum d L) L) (L-43)=1 ∧ carry (R (columnSum d L) L) (L-43)=0) ∨
     (R (columnSum d L) L 42=8 ∧ Q (columnSum d L) L 42=18 ∧ carry (T (columnSum d L) L) (L-43)=1 ∧ carry (R (columnSum d L) L) (L-43)=1)) ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 42=3+9*carry (columnSum a V) (V-42) ∧ carry (columnSum a V) 43=carry (columnSum a V) (V-42)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 42=1+9*carry (columnSum a V) (V-42) ∧ carry (columnSum a V) 43=carry (columnSum a V) (V-42)))) ∧
    (Q (columnSum d L) L 42=15 →
    45≤V ∧ 47≤L ∧ T (columnSum d L) L 43=9 ∧ R (columnSum d L) L 43=9 ∧ Q (columnSum d L) L 43=18 ∧
    carry (columnSum d L) (L-44)=1 ∧ carry (T (columnSum d L) L) (L-44)=0 ∧ carry (R (columnSum d L) L) (L-44)=0 ∧
    carry (T (columnSum d L) L) 44=1 ∧ carry (R (columnSum d L) L) 44=0 ∧ carry (Q (columnSum d L) L) 44=1 ∧
    nextColumns (Q (columnSum d L) L) L 43=15 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 43=11+carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-44) ∧
    carry (nextColumns (Q (columnSum d L) L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 42=9 ∧
    (((columnSum d L) 43=9 ∧ (columnSum p W) 43=9 ∧ carry (columnSum d L) 44=0) ∨ ((columnSum d L) 43=14 ∧ (columnSum p W) 43=4 ∧ carry (columnSum d L) 44=1)) ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 43+3=(columnSum p W) 43+9*carry (columnSum a V) (V-43) ∧ carry (columnSum a V) 44=carry (columnSum a V) (V-43)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 43+1=(columnSum p W) 43+9*carry (columnSum a V) (V-43) ∧ carry (columnSum a V) 44=carry (columnSum a V) (V-43))))) ∧
    (Q (columnSum d L) L 42=15 →
    46≤V ∧ 48≤L ∧ (columnSum d L) 43=14 ∧ (columnSum p W) 43=4 ∧
    9≤(columnSum d L) 44 ∧ (columnSum d L) 44≤11 ∧ 5≤(columnSum p W) 44 ∧ (columnSum p W) 44≤7 ∧ (columnSum p W) 44+4=(columnSum d L) 44 ∧
    carry (columnSum p W) (W-44)=0 ∧ carry (columnSum p W) 44=0 ∧ carry (columnSum p W) 45=0 ∧ carry (columnSum d L) 44=1 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 44=1 ∧
    Q (columnSum d L) L 44≠17 ∧ Q (columnSum d L) L 44≠18 ∧
    (((columnSum p W) 40=2 ∧ (columnSum a V) 44+1=(columnSum p W) 44+9*carry (columnSum a V) (V-44) ∧ carry (columnSum a V) 45=carry (columnSum a V) (V-44)) ∨
     ((columnSum p W) 40=11 ∧ (columnSum a V) 44+3=(columnSum p W) 44+9*carry (columnSum a V) (V-44) ∧ carry (columnSum a V) 45=carry (columnSum a V) (V-44))))) ∧
    (Q (columnSum d L) L 42=15 →
    carry (columnSum d L) 45=1 ∧ carry (T (columnSum d L) L) 45=0 ∧ carry (R (columnSum d L) L) 45=0 ∧
    (((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=1 ∧ Q (columnSum d L) L 44=2 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=2 ∧ Q (columnSum d L) L 44=5 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=6 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=7 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=4 ∧ Q (columnSum d L) L 44=9 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=10 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=11 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=14 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=15 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=8 ∧ Q (columnSum d L) L 44=16 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=0)))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44≠16)) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 →
      47≤V ∧ 49≤L ∧ (columnSum p W) 44=7 ∧ (columnSum p W) 45=11 ∧ carry (columnSum p W) 45=0 ∧ carry (columnSum p W) 46=1 ∧
      carry (columnSum p W) (W-45)=1 ∧ (columnSum d L) 45=9 ∧ T (columnSum d L) L 45=9 ∧ R (columnSum d L) L 45=18 ∧ Q (columnSum d L) L 45=17 ∧
      carry (columnSum d L) 46=1 ∧ carry (T (columnSum d L) L) 46=0 ∧ carry (R (columnSum d L) L) 46=1 ∧
      carry (columnSum d L) (L-46)=0 ∧ carry (T (columnSum d L) L) (L-46)=0 ∧ carry (R (columnSum d L) L) (L-46)=1 ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 45=5+9*carry (columnSum a V) (V-45) ∧ carry (columnSum a V) 46=carry (columnSum a V) (V-45)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 45=7+9*carry (columnSum a V) (V-45) ∧ carry (columnSum a V) 46=carry (columnSum a V) (V-45))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 →
      48≤V ∧ 50≤L ∧ ((columnSum d L) 46=2 ∨ (columnSum d L) 46=3 ∨ (columnSum d L) 46=4) ∧
      (Q (columnSum d L) L 46=1 ∨ Q (columnSum d L) L 46=2 ∨ Q (columnSum d L) L 46=3 ∨ Q (columnSum d L) L 46=6 ∨ Q (columnSum d L) L 46=7 ∨ Q (columnSum d L) L 46=8 ∨ Q (columnSum d L) L 46=10 ∨ Q (columnSum d L) L 46=11 ∨ Q (columnSum d L) L 46=12 ∨ Q (columnSum d L) L 46=15 ∨ Q (columnSum d L) L 46=16 ∨ Q (columnSum d L) L 46=17) ∧
      nextColumns (Q (columnSum d L) L) L 45=14 ∧
      (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 45=9 ∨
        nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 45=10) ∧
      carry (nextColumns (Q (columnSum d L) L) L) 46=1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 46=1 ∧
      (((columnSum d L) 46=2 ∧ (columnSum p W) 46=9) ∨ ((columnSum d L) 46=3 ∧ (columnSum p W) 46=10) ∨ ((columnSum d L) 46=4 ∧ (columnSum p W) 46=11)) ∧
      carry (columnSum p W) 47=1 ∧ carry (columnSum p W) (W-46)=1 ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 46+5=(columnSum p W) 46+9*carry (columnSum a V) (V-46) ∧ carry (columnSum a V) 47=carry (columnSum a V) (V-46)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 46+7=(columnSum p W) 46+9*carry (columnSum a V) (V-46) ∧ carry (columnSum a V) 47=carry (columnSum a V) (V-46))) ∧
      ((columnSum d L) 46=4 → T (columnSum d L) L 46=9 ∧ R (columnSum d L) L 46=18 ∧ Q (columnSum d L) L 46=17 ∧
       carry (columnSum d L) 47=0 ∧ carry (T (columnSum d L) L) 47=0 ∧ carry (R (columnSum d L) L) 47=1 ∧
       carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=0))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      49≤V ∧ 51≤L ∧ (columnSum p W) 46=11 ∧ (columnSum p W) 47=9 ∧ carry (columnSum p W) 48=1 ∧
      carry (columnSum d L) 48=0 ∧ carry (T (columnSum d L) L) 48=0 ∧ carry (R (columnSum d L) L) 48=0 ∧
      (((columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧ Q (columnSum d L) L 47=15 ∧
        carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=0 ∧
        carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0) ∨
       ((columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧ Q (columnSum d L) L 47=16 ∧
        carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=1 ∧
        carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0) ∨
       ((columnSum d L) 47=2 ∧ T (columnSum d L) L 47=4 ∧ R (columnSum d L) L 47=8 ∧ Q (columnSum d L) L 47=17 ∧
        carry (columnSum d L) (L-48)=0 ∧ carry (T (columnSum d L) L) (L-48)=0 ∧ carry (R (columnSum d L) L) (L-48)=0 ∧
        carry (columnSum p W) (W-47)=1 ∧ carry (columnSum p W) (W-48)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 47=3+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 47=5+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=2 →
      48≤V ∧ 50≤L ∧ (columnSum p W) 46=9 ∧ carry (columnSum p W) (W-47)=1 ∧
      9≤(columnSum p W) 47 ∧ (columnSum p W) 47≤14 ∧ (columnSum p W) 47=(columnSum d L) 47+9 ∧ (columnSum d L) 47≤5 ∧ carry (columnSum p W) 48=1 ∧
      carry (columnSum d L) 47=0 ∧ carry (T (columnSum d L) L) 47=0 ∧ carry (R (columnSum d L) L) 47=1 ∧
      (((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=10 ∧ Q (columnSum d L) L 46=1 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=0) ∨
       ((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=10 ∧ Q (columnSum d L) L 46=2 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=1) ∨
       ((columnSum d L) 46=2 ∧ T (columnSum d L) L 46=5 ∧ R (columnSum d L) L 46=11 ∧ Q (columnSum d L) L 46=3 ∧
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=1 ∧ carry (R (columnSum d L) L) (L-47)=0)))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 → (columnSum d L) 47=2 →
      50≤V ∧ 52≤L ∧ (columnSum p W) 47=9 ∧ (columnSum p W) 48=(columnSum d L) 48+9 ∧ carry (columnSum p W) 49=1 ∧
      carry (columnSum d L) 49=0 ∧ carry (T (columnSum d L) L) 49=0 ∧ carry (R (columnSum d L) L) 49=0 ∧
      (((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=0 ∧ Q (columnSum d L) L 48=1 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=2 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=3 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=1 ∧ R (columnSum d L) L 48=3 ∧ Q (columnSum d L) L 48=6 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=1 ∧ R (columnSum d L) L 48=3 ∧ Q (columnSum d L) L 48=7 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=4 ∧ Q (columnSum d L) L 48=8 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=5 ∧ Q (columnSum d L) L 48=10 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=2 ∧ R (columnSum d L) L 48=5 ∧ Q (columnSum d L) L 48=11 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=3 ∧ R (columnSum d L) L 48=6 ∧ Q (columnSum d L) L 48=12 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=1 ∧ T (columnSum d L) L 48=3 ∧ R (columnSum d L) L 48=7 ∧ Q (columnSum d L) L 48=15 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=2 ∧ T (columnSum d L) L 48=4 ∧ R (columnSum d L) L 48=8 ∧ Q (columnSum d L) L 48=16 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=2 ∧ T (columnSum d L) L 48=4 ∧ R (columnSum d L) L 48=8 ∧ Q (columnSum d L) L 48=17 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 48+3=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      49≤V ∧ 51≤L ∧ (columnSum p W) 47=9 ∧ (columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧
      carry (columnSum p W) 48=1 ∧ carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0 ∧
      carry (columnSum d L) 48=0 ∧ carry (T (columnSum d L) L) 48=0 ∧ carry (R (columnSum d L) L) 48=0 ∧ 9≤(columnSum d L) 48 ∧
      ((Q (columnSum d L) L 47=15 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=0) ∨
       (Q (columnSum d L) L 47=16 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 47=3+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 47=5+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      50≤V ∧ 52≤L ∧ Q (columnSum d L) L 47=15 ∧ carry (columnSum p W) 49=0 ∧
      carry (columnSum d L) 49=1 ∧ carry (T (columnSum d L) L) 49=1 ∧ carry (R (columnSum d L) L) 49=0 ∧
      nextColumns (Q (columnSum d L) L) L 48=9 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 48=9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 49=1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 49=1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-49)=0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-49)=0 ∧
      (((columnSum d L) 48=15 ∧ T (columnSum d L) L 48=10 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=3 ∧ (columnSum p W) 48=5 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=16 ∧ T (columnSum d L) L 48=13 ∧ R (columnSum d L) L 48=6 ∧ Q (columnSum d L) L 48=12 ∧ (columnSum p W) 48=6 ∧
        carry (columnSum d L) (L-49)=1 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=0)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 48+3=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      (columnSum p W) 49≤13 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1) 49=9 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) 50=1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L+1)-50)=0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L+1)) ((L+1)-50)=0 ∧
      ((Q (columnSum d L) L 49=1 ∧ nextColumns (Q (columnSum d L) L) L 49=4 ∧ carry (nextColumns (Q (columnSum d L) L) L) 50=0) ∨
       (Q (columnSum d L) L 49=6 ∧ nextColumns (Q (columnSum d L) L) L 49=9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 50=1) ∨
       (Q (columnSum d L) L 49=10 ∧ nextColumns (Q (columnSum d L) L) L 49=4 ∧ carry (nextColumns (Q (columnSum d L) L) L) 50=0) ∨
       (Q (columnSum d L) L 49=15 ∧ nextColumns (Q (columnSum d L) L) L 49=9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 50=1)) ∧
      ((Q (columnSum d L) L 48=3 ∧ carry (columnSum d L) 50=0 ∧ carry (T (columnSum d L) L) 50=1 ∧ carry (R (columnSum d L) L) 50=1 ∧
        (((columnSum d L) 49=6 ∧ T (columnSum d L) L 49=14 ∧ R (columnSum d L) L 49=10 ∧ Q (columnSum d L) L 49=1 ∧ ((columnSum p W) 49=1 ∨ (columnSum p W) 49=10) ∧
          carry (columnSum d L) (L-50)=1 ∧ carry (T (columnSum d L) L) (L-50)=1 ∧ carry (R (columnSum d L) L) (L-50)=1) ∨
         ((columnSum d L) 49=7 ∧ T (columnSum d L) L 49=16 ∧ R (columnSum d L) L 49=13 ∧ Q (columnSum d L) L 49=6 ∧ ((columnSum p W) 49=2 ∨ (columnSum p W) 49=11) ∧
          carry (columnSum d L) (L-50)=1 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=0) ∨
         ((columnSum d L) 49=8 ∧ T (columnSum d L) L 49=17 ∧ R (columnSum d L) L 49=15 ∧ Q (columnSum d L) L 49=10 ∧ ((columnSum p W) 49=3 ∨ (columnSum p W) 49=12) ∧
          carry (columnSum d L) (L-50)=0 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=0) ∨
         ((columnSum d L) 49=8 ∧ T (columnSum d L) L 49=18 ∧ R (columnSum d L) L 49=17 ∧ Q (columnSum d L) L 49=15 ∧ ((columnSum p W) 49=3 ∨ (columnSum p W) 49=12) ∧
          carry (columnSum d L) (L-50)=1 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=1))) ∨
       (Q (columnSum d L) L 48=12 ∧ carry (columnSum d L) 50=1 ∧ carry (T (columnSum d L) L) 50=0 ∧ carry (R (columnSum d L) L) 50=0 ∧
        (((columnSum d L) 49=10 ∧ T (columnSum d L) L 49=1 ∧ R (columnSum d L) L 49=3 ∧ Q (columnSum d L) L 49=6 ∧ ((columnSum p W) 49=4 ∨ (columnSum p W) 49=13) ∧
          carry (columnSum d L) (L-50)=0 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=0) ∨
         ((columnSum d L) 49=10 ∧ T (columnSum d L) L 49=2 ∧ R (columnSum d L) L 49=5 ∧ Q (columnSum d L) L 49=10 ∧ ((columnSum p W) 49=4 ∨ (columnSum p W) 49=13) ∧
          carry (columnSum d L) (L-50)=1 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=0) ∨
         ((columnSum d L) 49=11 ∧ T (columnSum d L) L 49=3 ∧ R (columnSum d L) L 49=7 ∧ Q (columnSum d L) L 49=15 ∧ (columnSum p W) 49=5 ∧
          carry (columnSum d L) (L-50)=0 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=1)))) ∧
      (∃ base, base≤3 ∧ (columnSum a V) 48=base+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48) ∧
        (columnSum p W) 49≤base+10 ∧ (((columnSum a V) 49+base=(columnSum p W) 49+9*carry (columnSum a V) (V-49) ∧ carry (columnSum a V) 50=carry (columnSum a V) (V-49)) ∨
         ((columnSum a V) 49=9 ∧ carry (columnSum a V) (V-48)=1 ∧ carry (columnSum a V) (V-49)=0 ∧ carry (columnSum a V) (V-50)=0 ∧ carry (columnSum a V) 50=1 ∧ (columnSum p W) 49+1=base) ∨
         ((columnSum a V) 49=9 ∧ carry (columnSum a V) (V-48)=0 ∧ carry (columnSum a V) (V-49)=1 ∧ carry (columnSum a V) (V-50)=1 ∧ carry (columnSum a V) 50=0 ∧ (columnSum p W) 49=base+10)))))) := Iff.rfl

#print axioms literal_LegacyNineResult
#print axioms literal_FullNineResult
#print axioms literal_FullFourteenResult
#print axioms literal_ParentWitness
end P196.Research.Original17CheckedExitTypeSharingAudit
