import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support

-- HIGH100_LOCALIZATION_MARKER_BEGIN 000_after_imports
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/000_after_imports.txt" "000_after_imports\n"
-- HIGH100_LOCALIZATION_MARKER_END 000_after_imports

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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support

namespace P196.Research.Original17SameWitnessHigh100LiteralAudit


-- HIGH100_LOCALIZATION_MARKER_BEGIN 001_before_LiteralShare_FullAudit_001
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/001_before_LiteralShare_FullAudit_001.txt" "001_before_LiteralShare_FullAudit_001\n"
-- HIGH100_LOCALIZATION_MARKER_END 001_before_LiteralShare_FullAudit_001
private abbrev LiteralShare_FullAudit_001 (d : Nat → Nat) (L : Nat) : Prop :=
((((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 15, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (11, 2, 2, 0),
      (12, 2, 3, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 11, 1),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 0),
      (14, 1, 9, 1),
      (14, 2, 0, 0),
      (17, 4, 5, 0),
      (18, 4, 14, 1)
    ] ∧ columnSum d L 10 ≠ 15 ∧
      (columnSum d L 10 = 17 → Q (columnSum d L) L 9 = 4 →
        Q (columnSum d L) L 10 = 9 → carry (Q (columnSum d L) L) (L - 10) = 1)) ∧
    (Q (columnSum d L) L 9 = 4 →
      ((nextColumns (Q (columnSum d L) L) L 10 = 9 ∨ nextColumns (Q (columnSum d L) L) L 10 = 14) ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 10) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 10) = 1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 11) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 11) = 1 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1) 9 = 9 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1) 10 = 9 ∧
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1) 9 = 9 ∧
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1) 10 = 9) ∧
      ((columnSum d L 10, columnSum d L 11, Q (columnSum d L) L 11,
        carry (columnSum d L) (L - 12), carry (T (columnSum d L) L) (L - 12),
        carry (R (columnSum d L) L) (L - 12)) ∈
      [
        (17, 4, 4, 1, 0, 1),
        (17, 5, 9, 0, 1, 0),
        (17, 5, 13, 1, 1, 0),
        (17, 6, 9, 1, 0, 0),
        (17, 6, 18, 0, 1, 1),
        (18, 7, 4, 0, 0, 1),
        (18, 8, 13, 0, 1, 0),
        (18, 8, 18, 1, 1, 1)
      ]))) ∧
    ((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 15, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (11, 2, 2, 0),
      (12, 2, 3, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 11, 1),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 0),
      (14, 1, 9, 1),
      (14, 2, 0, 0)
    ]) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 002_before_LiteralShare_FullAudit_002
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/002_before_LiteralShare_FullAudit_002.txt" "002_before_LiteralShare_FullAudit_002\n"
-- HIGH100_LOCALIZATION_MARKER_END 002_before_LiteralShare_FullAudit_002
private abbrev LiteralShare_FullAudit_002 (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
    (
    (
    (LiteralShare_FullAudit_001 d L) ∧
    ((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 1),
      (14, 2, 0, 0)
    ]) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → (
  (columnSum d L) 11 = 9 ∧ (columnSum d L) 12 = 9 ∧
  T (columnSum d L) L 11 = 9 ∧ T (columnSum d L) L 12 = 9 ∧
  R (columnSum d L) L 11 = 9 ∧ R (columnSum d L) L 12 = 9 ∧
  carry (columnSum d L) (L - 12) = 0 ∧ carry (columnSum d L) (L - 13) = 0 ∧
  carry (T (columnSum d L) L) (L - 12) = 0 ∧ carry (T (columnSum d L) L) (L - 13) = 0 ∧
  ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 11 = 9 ∧ Q (columnSum d L) L 12 = 9 ∧
      carry (R (columnSum d L) L) (L - 12) = 0 ∧ carry (R (columnSum d L) L) (L - 13) = 0) ∨
   (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 11 = 0 ∧ Q (columnSum d L) L 12 = 0 ∧
      carry (R (columnSum d L) L) (L - 12) = 1 ∧ carry (R (columnSum d L) L) (L - 13) = 1))
    ))
    ) ∧
    (columnSum d L 10 = 14 →
      (columnSum d L) 13 = 9 ∧ T (columnSum d L) L 13 = 9 ∧ R (columnSum d L) L 13 = 9 ∧
      carry (columnSum d L) (L - 14) = 0 ∧ carry (T (columnSum d L) L) (L - 14) = 0 ∧
      ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 13 = 9 ∧
          carry (R (columnSum d L) L) (L - 14) = 0) ∨
       (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 13 = 0 ∧
          carry (R (columnSum d L) L) (L - 14) = 1)))
    ) ∧
    (columnSum d L 10 = 14 → (
((((columnSum d L) 14 = 4 ∨ (columnSum d L) 14 = 9) ∧ T (columnSum d L) L 14 = 9 ∧ R (columnSum d L) L 14 = 9 ∧
    carry (columnSum d L) (L - 15) = 0 ∧ carry (T (columnSum d L) L) (L - 15) = 0 ∧
    ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 14 = 9 ∧ carry (R (columnSum d L) L) (L - 15) = 0) ∨
     (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 14 = 0 ∧ carry (R (columnSum d L) L) (L - 15) = 1))) ∨
   ((columnSum d L) 14 = 3 ∧ Q (columnSum d L) L 9 = 2 ∧
    T (columnSum d L) L 14 = 7 + carry (columnSum d L) (L - 15) ∧
    R (columnSum d L) L 14 = 15 + 2 * carry (columnSum d L) (L - 15) + carry (T (columnSum d L) L) (L - 15) ∧
    Q (columnSum d L) L 14 = 11 + 4 * carry (columnSum d L) (L - 15) +
      2 * carry (T (columnSum d L) L) (L - 15) + carry (R (columnSum d L) L) (L - 15)))
    ))
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 003_before_LiteralShare_FullAudit_003
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/003_before_LiteralShare_FullAudit_003.txt" "003_before_LiteralShare_FullAudit_003\n"
-- HIGH100_LOCALIZATION_MARKER_END 003_before_LiteralShare_FullAudit_003
private abbrev LiteralShare_FullAudit_003 (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
    (
    (
    (LiteralShare_FullAudit_002 d L) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 11 ∧ Q (columnSum d L) L 14 ≠ 13 ∧
      (columnSum d L 14 = 3 →
        (Q (columnSum d L) L 14 = 14 ∨ Q (columnSum d L) L 14 = 15 ∨
          Q (columnSum d L) L 14 = 16 ∨ Q (columnSum d L) L 14 = 18) ∧
        9 ≤ columnSum d L 15 ∧
        (carry (columnSum d L) (L - 15) = 0 →
          columnSum d L 15 = 9 ∧ T (columnSum d L) L 15 = 18 ∧
          16 ≤ R (columnSum d L) L 15 ∧ R (columnSum d L) L 15 ≤ 17 ∧
          carry (T (columnSum d L) L) (L - 15) = 1 ∧
          carry (R (columnSum d L) L) (L - 15) = 1 ∧
          Q (columnSum d L) L 14 = 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      carry (columnSum d L) (L - 15) = 1 ∧
      Q (columnSum d L) L 14 ≠ 14 ∧
      (Q (columnSum d L) L 14 = 15 ∨ Q (columnSum d L) L 14 = 16 ∨
        Q (columnSum d L) L 14 = 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      18 ≤ L ∧
      carry (columnSum d L) 15 = 0 ∧
      carry (T (columnSum d L) L) 15 = 0 ∧
      carry (R (columnSum d L) L) 15 = 1 ∧
      columnSum d L 15 ≠ 15 ∧ columnSum d L 15 ≠ 16 ∧
      (Q (columnSum d L) L 14 = 15 →
        10 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 12) ∧
      (Q (columnSum d L) L 14 = 16 →
        columnSum d L 15 = 9 ∨ (12 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 14)) ∧
      (Q (columnSum d L) L 14 = 18 →
        columnSum d L 15 = 9 ∨ columnSum d L 15 = 14 ∨
          columnSum d L 15 = 17 ∨ columnSum d L 15 = 18) ∧
      (columnSum d L 15 = 9 → T (columnSum d L) L 15 = 9 ∧
        ((Q (columnSum d L) L 14 = 16 ∧ R (columnSum d L) L 15 = 18 ∧
          carry (T (columnSum d L) L) (L - 16) = 0 ∧
          (Q (columnSum d L) L 15 = 17 ∨ Q (columnSum d L) L 15 = 18)) ∨
         (Q (columnSum d L) L 14 = 18 ∧ R (columnSum d L) L 15 = 9 ∧
          carry (T (columnSum d L) L) (L - 16) = 1 ∧
          carry (R (columnSum d L) L) (L - 16) = 1 ∧ Q (columnSum d L) L 15 = 0))) ∧
      (columnSum d L 15 = 9 → 9 ≤ columnSum d L 16) ∧
      (10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15))
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 004_before_LiteralShare_FullAudit_004
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/004_before_LiteralShare_FullAudit_004.txt" "004_before_LiteralShare_FullAudit_004\n"
-- HIGH100_LOCALIZATION_MARKER_END 004_before_LiteralShare_FullAudit_004
private abbrev LiteralShare_FullAudit_004 (d : Nat → Nat) (L : Nat) : Prop :=
(Q (columnSum d L) L 17 = 7 →
        22 ≤ L ∧ Q (columnSum d L) L 18 ≠ 16 ∧
        (  ((Q (columnSum d L) L 18) = 17 ∧ (columnSum d L 19) = 9 ∧ (T (columnSum d L) L 19) = 9 ∧ (R (columnSum d L) L 19) = 18 ∧
    (((Q (columnSum d L) L 19) = 16 ∧ (carry (R (columnSum d L) L) (L - 20)) = 0) ∨ ((Q (columnSum d L) L 19) = 17 ∧ (carry (R (columnSum d L) L) (L - 20)) = 1)) ∧ (carry (columnSum d L) (L - 20)) = 1 ∧ (carry (T (columnSum d L) L) (L - 20)) = 0) ∨
  ((Q (columnSum d L) L 18) = 18 ∧ (columnSum d L 19) = 16 ∧
    (((T (columnSum d L) L 19) = 12 ∧ (R (columnSum d L) L 19) = 4 ∧ (Q (columnSum d L) L 19) = 9 ∧ (carry (columnSum d L) (L - 20)) = 0 ∧ (carry (T (columnSum d L) L) (L - 20)) = 0 ∧ (carry (R (columnSum d L) L) (L - 20)) = 1) ∨
     ((T (columnSum d L) L 19) = 12 ∧ (R (columnSum d L) L 19) = 5 ∧ (Q (columnSum d L) L 19) = 10 ∧ (carry (columnSum d L) (L - 20)) = 0 ∧ (carry (T (columnSum d L) L) (L - 20)) = 1 ∧ (carry (R (columnSum d L) L) (L - 20)) = 0) ∨
     ((T (columnSum d L) L 19) = 12 ∧ (R (columnSum d L) L 19) = 5 ∧ (Q (columnSum d L) L 19) = 11 ∧ (carry (columnSum d L) (L - 20)) = 0 ∧ (carry (T (columnSum d L) L) (L - 20)) = 1 ∧ (carry (R (columnSum d L) L) (L - 20)) = 1) ∨
     ((T (columnSum d L) L 19) = 13 ∧ (R (columnSum d L) L 19) = 7 ∧ (Q (columnSum d L) L 19) = 14 ∧ (carry (columnSum d L) (L - 20)) = 1 ∧ (carry (T (columnSum d L) L) (L - 20)) = 1 ∧ (carry (R (columnSum d L) L) (L - 20)) = 0))))) ∧
      (Q (columnSum d L) L 17 = 8 →
        carry (columnSum d L) 19 = 0 ∧ carry (T (columnSum d L) L) 19 = 0 ∧
        carry (R (columnSum d L) L) 19 = 1 ∧
        (columnSum d L 18 = 2 →
          2 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 4 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 0 ∧
          carry (R (columnSum d L) L) (L - 19) = 1) ∧
        (columnSum d L 18 = 3 →
          4 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 7 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 1 ∧
          carry (R (columnSum d L) L) (L - 19) = 0))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 005_before_LiteralShare_FullAudit_005
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/005_before_LiteralShare_FullAudit_005.txt" "005_before_LiteralShare_FullAudit_005\n"
-- HIGH100_LOCALIZATION_MARKER_END 005_before_LiteralShare_FullAudit_005
private abbrev LiteralShare_FullAudit_005 (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
    (
    (
    (
    (LiteralShare_FullAudit_003 d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      20 ≤ L ∧
      Q (columnSum d L) L 14 = 18 ∧ Q (columnSum d L) L 15 = 0 ∧
      columnSum d L 16 = 18 ∧ T (columnSum d L) L 16 = 17 ∧
      R (columnSum d L) L 16 = 14 ∧ Q (columnSum d L) L 16 = 9 ∧
      carry (columnSum d L) (L - 17) = 1 ∧
      carry (T (columnSum d L) L) (L - 17) = 0 ∧
      carry (R (columnSum d L) L) (L - 17) = 0 ∧
      carry (Q (columnSum d L) L) (L - 17) = 0 ∧
      columnSum d L 17 = 10 ∧ T (columnSum d L) L 17 = 1 ∧
      R (columnSum d L) L 17 = 3 ∧
      (Q (columnSum d L) L 17 = 7 ∨ Q (columnSum d L) L 17 = 8) ∧
      carry (columnSum d L) (L - 18) = 0 ∧
      carry (T (columnSum d L) L) (L - 18) = 0 ∧
      Q (columnSum d L) L 17 = 7 + carry (R (columnSum d L) L) (L - 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        21 ≤ L ∧ columnSum d L 18 = 1 ∧ T (columnSum d L) L 18 = 4 ∧
        (R (columnSum d L) L 18 = 8 ∨ R (columnSum d L) L 18 = 9) ∧
        (Q (columnSum d L) L 18 = 16 ∨ Q (columnSum d L) L 18 = 17 ∨
          Q (columnSum d L) L 18 = 18) ∧
        carry (columnSum d L) (L - 19) = 1 ∧ 9 ≤ columnSum d L 19) ∧
      (Q (columnSum d L) L 17 = 8 →
        (columnSum d L 18 = 2 ∧ T (columnSum d L) L 18 = 5 ∧
          R (columnSum d L) L 18 = 10 ∧ Q (columnSum d L) L 18 = 1) ∨
        (columnSum d L 18 = 3 ∧ T (columnSum d L) L 18 = 7 ∧
          R (columnSum d L) L 18 = 15 ∧ Q (columnSum d L) L 18 = 10)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (LiteralShare_FullAudit_004 d L))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧
      (columnSum d L 20 = 9 ∨
        (11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 9 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 006_before_LiteralShare_FullAudit_006
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/006_before_LiteralShare_FullAudit_006.txt" "006_before_LiteralShare_FullAudit_006\n"
-- HIGH100_LOCALIZATION_MARKER_END 006_before_LiteralShare_FullAudit_006
private abbrev LiteralShare_FullAudit_006 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L 20) = 11 ∧ (Q (columnSum d L) L 19) = 16 ∧ (Q (columnSum d L) L 20) = 11 ∧ (carry (columnSum d L) (L - 21)) = 0 ∧ (carry (T (columnSum d L) L) (L - 21)) = 1 ∧ (carry (R (columnSum d L) L) (L - 21)) = 0) ∨
        ((columnSum d L 20) = 11 ∧ (Q (columnSum d L) L 19) = 16 ∧ (Q (columnSum d L) L 20) = 12 ∧ (carry (columnSum d L) (L - 21)) = 0 ∧ (carry (T (columnSum d L) L) (L - 21)) = 1 ∧ (carry (R (columnSum d L) L) (L - 21)) = 1) ∨
        ((columnSum d L 20) = 11 ∧ (Q (columnSum d L) L 19) = 16 ∧ (Q (columnSum d L) L 20) = 13 ∧ (carry (columnSum d L) (L - 21)) = 1 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 0) ∨
        ((columnSum d L 20) = 12 ∧ (Q (columnSum d L) L 19) = 16 ∧ (Q (columnSum d L) L 20) = 9 ∧ (carry (columnSum d L) (L - 21)) = 0 ∧ (carry (T (columnSum d L) L) (L - 21)) = 1 ∧ (carry (R (columnSum d L) L) (L - 21)) = 0) ∨
        ((columnSum d L 20) = 12 ∧ (Q (columnSum d L) L 19) = 16 ∧ (Q (columnSum d L) L 20) = 18 ∧ (carry (columnSum d L) (L - 21)) = 0 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 1) ∨
        ((columnSum d L 20) = 12 ∧ (Q (columnSum d L) L 19) = 17 ∧ (Q (columnSum d L) L 20) = 1 ∧ (carry (columnSum d L) (L - 21)) = 1 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 0) ∨
        ((columnSum d L 20) = 12 ∧ (Q (columnSum d L) L 19) = 17 ∧ (Q (columnSum d L) L 20) = 2 ∧ (carry (columnSum d L) (L - 21)) = 1 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 1) ∨
        ((columnSum d L 20) = 13 ∧ (Q (columnSum d L) L 19) = 17 ∧ (Q (columnSum d L) L 20) = 6 ∧ (carry (columnSum d L) (L - 21)) = 0 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 1) ∨
        ((columnSum d L 20) = 13 ∧ (Q (columnSum d L) L 19) = 17 ∧ (Q (columnSum d L) L 20) = 10 ∧ (carry (columnSum d L) (L - 21)) = 1 ∧ (carry (T (columnSum d L) L) (L - 21)) = 0 ∧ (carry (R (columnSum d L) L) (L - 21)) = 1))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 007_before_LiteralShare_FullAudit_007
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/007_before_LiteralShare_FullAudit_007.txt" "007_before_LiteralShare_FullAudit_007\n"
-- HIGH100_LOCALIZATION_MARKER_END 007_before_LiteralShare_FullAudit_007
private abbrev LiteralShare_FullAudit_007 (d : Nat → Nat) (L : Nat) : Prop :=
(columnSum d L 21 = 7 ∧ T (columnSum d L) L 21 = 15 ∧ R (columnSum d L) L 21 = 11 ∧ Q (columnSum d L) L 21 = 2 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 0) ∨
       (columnSum d L 21 = 7 ∧ T (columnSum d L) L 21 = 15 ∧ R (columnSum d L) L 21 = 11 ∧ Q (columnSum d L) L 21 = 3 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 1) ∨
       (columnSum d L 21 = 7 ∧ T (columnSum d L) L 21 = 16 ∧ R (columnSum d L) L 21 = 13 ∧ Q (columnSum d L) L 21 = 6 ∧ carry (columnSum d L) (L - 22) = 1 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 0) ∨
       (columnSum d L 21 = 7 ∧ T (columnSum d L) L 21 = 16 ∧ R (columnSum d L) L 21 = 13 ∧ Q (columnSum d L) L 21 = 7 ∧ carry (columnSum d L) (L - 22) = 1 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 1) ∨
       (columnSum d L 21 = 8 ∧ T (columnSum d L) L 21 = 17 ∧ R (columnSum d L) L 21 = 14 ∧ Q (columnSum d L) L 21 = 8 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 0 ∧ carry (R (columnSum d L) L) (L - 22) = 0) ∨
       (columnSum d L 21 = 8 ∧ T (columnSum d L) L 21 = 17 ∧ R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 10 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 0) ∨
       (columnSum d L 21 = 8 ∧ T (columnSum d L) L 21 = 17 ∧ R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 11 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 1) ∨
       (columnSum d L 21 = 8 ∧ T (columnSum d L) L 21 = 18 ∧ R (columnSum d L) L 21 = 16 ∧ Q (columnSum d L) L 21 = 12 ∧ carry (columnSum d L) (L - 22) = 1 ∧ carry (T (columnSum d L) L) (L - 22) = 0 ∧ carry (R (columnSum d L) L) (L - 22) = 0) ∨
       (columnSum d L 21 = 8 ∧ T (columnSum d L) L 21 = 18 ∧ R (columnSum d L) L 21 = 17 ∧ Q (columnSum d L) L 21 = 15 ∧ carry (columnSum d L) (L - 22) = 1 ∧ carry (T (columnSum d L) L) (L - 22) = 1 ∧ carry (R (columnSum d L) L) (L - 22) = 1)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 008_before_LiteralShare_FullAudit_008
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/008_before_LiteralShare_FullAudit_008.txt" "008_before_LiteralShare_FullAudit_008\n"
-- HIGH100_LOCALIZATION_MARKER_END 008_before_LiteralShare_FullAudit_008
private abbrev LiteralShare_FullAudit_008 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
(
    (
    (LiteralShare_FullAudit_005 d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 14 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 13)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      (LiteralShare_FullAudit_006 d L) ∧
      (columnSum d L 20 = 11 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 11) ∧
      (columnSum d L 20 = 12 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 12) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 6 →
        columnSum d L 21 = 3 ∧ T (columnSum d L) L 21 = 7 ∧
        R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 12 ∧
        carry (columnSum d L) (L - 22) = 0 ∧
        carry (T (columnSum d L) L) (L - 22) = 1 ∧
        carry (R (columnSum d L) L) (L - 22) = 1) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 10 →
        11 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 13))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 = 11 → Q (columnSum d L) L 20 = 12 →
      (columnSum d L 21 = 7 ∨ columnSum d L 21 = 8) ∧
      ((columnSum d L 21 = 7 ∧ T (columnSum d L) L 21 = 15 ∧ R (columnSum d L) L 21 = 10 ∧ Q (columnSum d L) L 21 = 1 ∧ carry (columnSum d L) (L - 22) = 0 ∧ carry (T (columnSum d L) L) (L - 22) = 0 ∧ carry (R (columnSum d L) L) (L - 22) = 1) ∨
       (LiteralShare_FullAudit_007 d L)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      26 ≤ L ∧
      (((columnSum d L 21) = 7 ∧ (Q (columnSum d L) L 21) = 2 ∧ 5 ≤ (columnSum d L 22) ∧ (columnSum d L 22) ≤ 7) ∨
  ((columnSum d L 21) = 7 ∧ (Q (columnSum d L) L 21) = 3 ∧ 7 ≤ (columnSum d L 22) ∧ (columnSum d L 22) ≤ 9) ∨
  ((columnSum d L 21) = 8 ∧ (Q (columnSum d L) L 21) = 10 ∧ (columnSum d L 22) = 6) ∨
  ((columnSum d L 21) = 8 ∧ (Q (columnSum d L) L 21) = 11 ∧ 7 ≤ (columnSum d L 22) ∧ (columnSum d L 22) ≤ 9) ∨
  ((columnSum d L 21) = 8 ∧ (Q (columnSum d L) L 21) = 12 ∧ ((columnSum d L 22) = 9 ∨ (columnSum d L 22) = 10 ∨ (columnSum d L 22) = 11 ∨ (columnSum d L 22) = 12 ∨ (columnSum d L 22) = 14))) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1)
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 009_before_LiteralShare_FullAudit_009
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/009_before_LiteralShare_FullAudit_009.txt" "009_before_LiteralShare_FullAudit_009\n"
-- HIGH100_LOCALIZATION_MARKER_END 009_before_LiteralShare_FullAudit_009
private abbrev LiteralShare_FullAudit_009 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      Q (columnSum d L) L 21 = 10 →
      columnSum d L 21 = 8 ∧ columnSum d L 22 = 6 ∧
      carry (columnSum d L) (L - 23) = 1 ∧ T (columnSum d L) L 22 = 13 ∧
      ((R (columnSum d L) L 22 = 7 ∧ Q (columnSum d L) L 22 = 15 ∧
          carry (T (columnSum d L) L) (L - 23) = 0 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 17 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 18 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 1)) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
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
        9 ≤ columnSum d L 23)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 010_before_LiteralShare_FullAudit_010
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/010_before_LiteralShare_FullAudit_010.txt" "010_before_LiteralShare_FullAudit_010\n"
-- HIGH100_LOCALIZATION_MARKER_END 010_before_LiteralShare_FullAudit_010
private abbrev LiteralShare_FullAudit_010 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
(
(LiteralShare_FullAudit_008 t d L) ∧
    (columnSum d L 10 = 14 → (LiteralShare_FullAudit_009 t d L))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 ≠ 15 ∧
      (R (columnSum d L) L 22 = 8 ∧
        carry (T (columnSum d L) L) (L - 23) = 1 ∧
        ((Q (columnSum d L) L 22 = 17 ∧ carry (R (columnSum d L) L) (L - 23) = 0) ∨
         (Q (columnSum d L) L 22 = 18 ∧ carry (R (columnSum d L) L) (L - 23) = 1))) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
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
        2 ≤ columnSum p W 23)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      columnSum d L 23 ≠ 14 ∧ Q (columnSum d L) L 23 ≠ 3 ∧
      Q (columnSum d L) L 23 ≠ 4 ∧ Q (columnSum d L) L 23 ≠ 13 ∧
      Q (columnSum d L) L 23 ≠ 18)
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 011_before_LiteralShare_FullAudit_011
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/011_before_LiteralShare_FullAudit_011.txt" "011_before_LiteralShare_FullAudit_011\n"
-- HIGH100_LOCALIZATION_MARKER_END 011_before_LiteralShare_FullAudit_011
private abbrev LiteralShare_FullAudit_011 (d : Nat → Nat) (L : Nat) (p : Nat → Nat) (W : Nat) : Prop :=
(columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 012_before_LiteralShare_FullAudit_012
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/012_before_LiteralShare_FullAudit_012.txt" "012_before_LiteralShare_FullAudit_012\n"
-- HIGH100_LOCALIZATION_MARKER_END 012_before_LiteralShare_FullAudit_012
private abbrev LiteralShare_FullAudit_012 (t : Nat) (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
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
        (LiteralShare_FullAudit_011 d L p W))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 013_before_LiteralShare_FullAudit_013
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/013_before_LiteralShare_FullAudit_013.txt" "013_before_LiteralShare_FullAudit_013\n"
-- HIGH100_LOCALIZATION_MARKER_END 013_before_LiteralShare_FullAudit_013
private abbrev LiteralShare_FullAudit_013 (t : Nat) (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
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
        (LiteralShare_FullAudit_011 d L p W))
        )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 014_before_LiteralShare_FullAudit_014
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/014_before_LiteralShare_FullAudit_014.txt" "014_before_LiteralShare_FullAudit_014\n"
-- HIGH100_LOCALIZATION_MARKER_END 014_before_LiteralShare_FullAudit_014
private abbrev LiteralShare_FullAudit_014 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(
    (
    (LiteralShare_FullAudit_010 t d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (LiteralShare_FullAudit_012 t d L a p V W))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (LiteralShare_FullAudit_013 t d L a p V W) ∧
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
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 1))))
    )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 015_before_LiteralShare_FullAudit_015
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/015_before_LiteralShare_FullAudit_015.txt" "015_before_LiteralShare_FullAudit_015\n"
-- HIGH100_LOCALIZATION_MARKER_END 015_before_LiteralShare_FullAudit_015
private abbrev LiteralShare_FullAudit_015 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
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
            ))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 016_before_LiteralShare_FullAudit_016
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/016_before_LiteralShare_FullAudit_016.txt" "016_before_LiteralShare_FullAudit_016\n"
-- HIGH100_LOCALIZATION_MARKER_END 016_before_LiteralShare_FullAudit_016
private abbrev LiteralShare_FullAudit_016 (t : Nat) (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((
        (LiteralShare_FullAudit_013 t d L a p V W) ∧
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
          (LiteralShare_FullAudit_015 d L a p V W))) ∧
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
           (columnSum p W 25 = 11 ∧ columnSum a V 27 = 3 + 9 * carry (columnSum a V) (V - 27))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 017_before_LiteralShare_FullAudit_017
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/017_before_LiteralShare_FullAudit_017.txt" "017_before_LiteralShare_FullAudit_017\n"
-- HIGH100_LOCALIZATION_MARKER_END 017_before_LiteralShare_FullAudit_017
private abbrev LiteralShare_FullAudit_017 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(    (    (LiteralShare_FullAudit_014 t d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (
        (LiteralShare_FullAudit_013 t d L a p V W) ∧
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
          (LiteralShare_FullAudit_015 d L a p V W)))) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (LiteralShare_FullAudit_016 t d L a p V W)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 018_before_LiteralShare_FullAudit_018
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/018_before_LiteralShare_FullAudit_018.txt" "018_before_LiteralShare_FullAudit_018\n"
-- HIGH100_LOCALIZATION_MARKER_END 018_before_LiteralShare_FullAudit_018
private abbrev LiteralShare_FullAudit_018 (t : Nat) (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((
        (LiteralShare_FullAudit_013 t d L a p V W) ∧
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
          (LiteralShare_FullAudit_015 d L a p V W))) ∧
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
           (columnSum p W 25 = 11 ∧ columnSum a V 27 = 3 + 9 * carry (columnSum a V) (V - 27)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 019_before_LiteralShare_FullAudit_019
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/019_before_LiteralShare_FullAudit_019.txt" "019_before_LiteralShare_FullAudit_019\n"
-- HIGH100_LOCALIZATION_MARKER_END 019_before_LiteralShare_FullAudit_019
private abbrev LiteralShare_FullAudit_019 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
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
    32 ≤ V ∧ 34 ≤ L ∧ ((Q (columnSum d L) L 29 = 14 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 1 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 10)) ∨ (Q (columnSum d L) L 29 = 15 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 3 ∨ (columnSum p W) 30 = 4 ∨ (columnSum p W) 30 = 5)) ∨ (Q (columnSum d L) L 29 = 16 ∧ ((columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 6 ∨ (columnSum p W) 30 = 7))))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 020_before_LiteralShare_FullAudit_020
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/020_before_LiteralShare_FullAudit_020.txt" "020_before_LiteralShare_FullAudit_020\n"
-- HIGH100_LOCALIZATION_MARKER_END 020_before_LiteralShare_FullAudit_020
private abbrev LiteralShare_FullAudit_020 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
Q (columnSum d L) L 39=17 ∧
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
      carry (columnSum d L) (L-42)=0 ∧ carry (T (columnSum d L) L) (L-42)=1 ∧ carry (R (columnSum d L) L) (L-42)=0))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 021_before_LiteralShare_FullAudit_021
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/021_before_LiteralShare_FullAudit_021.txt" "021_before_LiteralShare_FullAudit_021\n"
-- HIGH100_LOCALIZATION_MARKER_END 021_before_LiteralShare_FullAudit_021
private abbrev LiteralShare_FullAudit_021 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((41≤V ∧ 43≤L ∧ (columnSum p W) 38=10 ∧ (columnSum d L) 38=9 ∧ T (columnSum d L) L 38=9 ∧ R (columnSum d L) L 38=0 ∧ Q (columnSum d L) L 38=1 ∧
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
    42≤V ∧ 44≤L ∧ (columnSum p W) 39=5 ∧ (LiteralShare_FullAudit_020 d L a p V W)) ∧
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
     ((columnSum p W) 40=11 ∧ (columnSum p W) 41=16 ∧ (columnSum a V) 41=8+9*carry (columnSum a V) (V-41) ∧ carry (columnSum a V) 42=carry (columnSum a V) (V-41) ∧ 43≤V ∧ 45≤L)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 022_before_LiteralShare_FullAudit_022
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/022_before_LiteralShare_FullAudit_022.txt" "022_before_LiteralShare_FullAudit_022\n"
-- HIGH100_LOCALIZATION_MARKER_END 022_before_LiteralShare_FullAudit_022
private abbrev LiteralShare_FullAudit_022 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_021 d L a p V W) ∧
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
     ((columnSum p W) 40=11 ∧ (columnSum a V) 43+1=(columnSum p W) 43+9*carry (columnSum a V) (V-43) ∧ carry (columnSum a V) 44=carry (columnSum a V) (V-43)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 023_before_LiteralShare_FullAudit_023
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/023_before_LiteralShare_FullAudit_023.txt" "023_before_LiteralShare_FullAudit_023\n"
-- HIGH100_LOCALIZATION_MARKER_END 023_before_LiteralShare_FullAudit_023
private abbrev LiteralShare_FullAudit_023 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=1 ∧ Q (columnSum d L) L 44=2 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=9 ∧ T (columnSum d L) L 44=0 ∧ R (columnSum d L) L 44=2 ∧ Q (columnSum d L) L 44=5 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=6 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=3 ∧ Q (columnSum d L) L 44=7 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=1 ∧ R (columnSum d L) L 44=4 ∧ Q (columnSum d L) L 44=9 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=10 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=10 ∧ T (columnSum d L) L 44=2 ∧ R (columnSum d L) L 44=5 ∧ Q (columnSum d L) L 44=11 ∧ carry (columnSum d L) (L-45)=1 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=14 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=0) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=7 ∧ Q (columnSum d L) L 44=15 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=0 ∧ carry (R (columnSum d L) L) (L-45)=1) ∨
     ((columnSum d L) 44=11 ∧ T (columnSum d L) L 44=3 ∧ R (columnSum d L) L 44=8 ∧ Q (columnSum d L) L 44=16 ∧ carry (columnSum d L) (L-45)=0 ∧ carry (T (columnSum d L) L) (L-45)=1 ∧ carry (R (columnSum d L) L) (L-45)=0))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 024_before_LiteralShare_FullAudit_024
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/024_before_LiteralShare_FullAudit_024.txt" "024_before_LiteralShare_FullAudit_024\n"
-- HIGH100_LOCALIZATION_MARKER_END 024_before_LiteralShare_FullAudit_024
private abbrev LiteralShare_FullAudit_024 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((((LiteralShare_FullAudit_022 d L a p V W) ∧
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
    (LiteralShare_FullAudit_023 d L))) ∧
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
       carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=0 ∧ carry (R (columnSum d L) L) (L-47)=0)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 025_before_LiteralShare_FullAudit_025
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/025_before_LiteralShare_FullAudit_025.txt" "025_before_LiteralShare_FullAudit_025\n"
-- HIGH100_LOCALIZATION_MARKER_END 025_before_LiteralShare_FullAudit_025
private abbrev LiteralShare_FullAudit_025 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_024 d L a p V W) ∧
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
        carry (columnSum d L) (L-47)=0 ∧ carry (T (columnSum d L) L) (L-47)=1 ∧ carry (R (columnSum d L) L) (L-47)=0))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 026_before_LiteralShare_FullAudit_026
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/026_before_LiteralShare_FullAudit_026.txt" "026_before_LiteralShare_FullAudit_026\n"
-- HIGH100_LOCALIZATION_MARKER_END 026_before_LiteralShare_FullAudit_026
private abbrev LiteralShare_FullAudit_026 (d : Nat → Nat) (L : Nat) : Prop :=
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
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 027_before_LiteralShare_FullAudit_027
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/027_before_LiteralShare_FullAudit_027.txt" "027_before_LiteralShare_FullAudit_027\n"
-- HIGH100_LOCALIZATION_MARKER_END 027_before_LiteralShare_FullAudit_027
private abbrev LiteralShare_FullAudit_027 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_025 d L a p V W) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 → (columnSum d L) 47=2 →
      50≤V ∧ 52≤L ∧ (columnSum p W) 47=9 ∧ (columnSum p W) 48=(columnSum d L) 48+9 ∧ carry (columnSum p W) 49=1 ∧
      carry (columnSum d L) 49=0 ∧ carry (T (columnSum d L) L) 49=0 ∧ carry (R (columnSum d L) L) 49=0 ∧
      (((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=0 ∧ Q (columnSum d L) L 48=1 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=0 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=2 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=0) ∨
       ((columnSum d L) 48=0 ∧ T (columnSum d L) L 48=0 ∧ R (columnSum d L) L 48=1 ∧ Q (columnSum d L) L 48=3 ∧
        carry (columnSum d L) (L-49)=0 ∧ carry (T (columnSum d L) L) (L-49)=1 ∧ carry (R (columnSum d L) L) (L-49)=1) ∨
       (LiteralShare_FullAudit_026 d L)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 48+3=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48))))) ∧
    (Q (columnSum d L) L 42=15 → Q (columnSum d L) L 44=15 → (columnSum d L) 46=4 →
      49≤V ∧ 51≤L ∧ (columnSum p W) 47=9 ∧ (columnSum d L) 47=1 ∧ T (columnSum d L) L 47=3 ∧ R (columnSum d L) L 47=7 ∧
      carry (columnSum p W) 48=1 ∧ carry (columnSum p W) (W-47)=0 ∧ carry (columnSum p W) (W-48)=0 ∧
      carry (columnSum d L) 48=0 ∧ carry (T (columnSum d L) L) 48=0 ∧ carry (R (columnSum d L) L) 48=0 ∧ 9≤(columnSum d L) 48 ∧
      ((Q (columnSum d L) L 47=15 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=0) ∨
       (Q (columnSum d L) L 47=16 ∧ carry (columnSum d L) (L-48)=1 ∧ carry (T (columnSum d L) L) (L-48)=1 ∧ carry (R (columnSum d L) L) (L-48)=1)) ∧
      (((columnSum p W) 40=2 ∧ (columnSum a V) 47=3+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)) ∨
       ((columnSum p W) 40=11 ∧ (columnSum a V) 47=5+9*carry (columnSum a V) (V-47) ∧ carry (columnSum a V) 48=carry (columnSum a V) (V-47)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 028_before_LiteralShare_FullAudit_028
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/028_before_LiteralShare_FullAudit_028.txt" "028_before_LiteralShare_FullAudit_028\n"
-- HIGH100_LOCALIZATION_MARKER_END 028_before_LiteralShare_FullAudit_028
private abbrev LiteralShare_FullAudit_028 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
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
    (LiteralShare_FullAudit_027 d L a p V W) ∧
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
       ((columnSum p W) 40=11 ∧ (columnSum a V) 48+5=(columnSum p W) 48+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48)))))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 029_before_LiteralShare_FullAudit_029
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/029_before_LiteralShare_FullAudit_029.txt" "029_before_LiteralShare_FullAudit_029\n"
-- HIGH100_LOCALIZATION_MARKER_END 029_before_LiteralShare_FullAudit_029
private abbrev LiteralShare_FullAudit_029 (d : Nat → Nat) (L : Nat) (p : Nat → Nat) (W : Nat) : Prop :=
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
          carry (columnSum d L) (L-50)=0 ∧ carry (T (columnSum d L) L) (L-50)=0 ∧ carry (R (columnSum d L) L) (L-50)=1))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 030_before_LiteralShare_FullAudit_030
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/030_before_LiteralShare_FullAudit_030.txt" "030_before_LiteralShare_FullAudit_030\n"
-- HIGH100_LOCALIZATION_MARKER_END 030_before_LiteralShare_FullAudit_030
private abbrev LiteralShare_FullAudit_030 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((LiteralShare_FullAudit_027 d L a p V W) ∧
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
      (LiteralShare_FullAudit_029 d L p W) ∧
      (∃ base, base≤3 ∧ (columnSum a V) 48=base+9*carry (columnSum a V) (V-48) ∧ carry (columnSum a V) 49=carry (columnSum a V) (V-48) ∧
        (columnSum p W) 49≤base+10 ∧ (((columnSum a V) 49+base=(columnSum p W) 49+9*carry (columnSum a V) (V-49) ∧ carry (columnSum a V) 50=carry (columnSum a V) (V-49)) ∨
         ((columnSum a V) 49=9 ∧ carry (columnSum a V) (V-48)=1 ∧ carry (columnSum a V) (V-49)=0 ∧ carry (columnSum a V) (V-50)=0 ∧ carry (columnSum a V) 50=1 ∧ (columnSum p W) 49+1=base) ∨
         ((columnSum a V) 49=9 ∧ carry (columnSum a V) (V-48)=0 ∧ carry (columnSum a V) (V-49)=1 ∧ carry (columnSum a V) (V-50)=1 ∧ carry (columnSum a V) 50=0 ∧ (columnSum p W) 49=base+10))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 031_before_LiteralShare_FullAudit_031
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/031_before_LiteralShare_FullAudit_031.txt" "031_before_LiteralShare_FullAudit_031\n"
-- HIGH100_LOCALIZATION_MARKER_END 031_before_LiteralShare_FullAudit_031
private abbrev LiteralShare_FullAudit_031 (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(    (    (    (LiteralShare_FullAudit_017 t d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W)))) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        ((LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          (LiteralShare_FullAudit_028 d L a p V W)))) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (((LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          (LiteralShare_FullAudit_028 d L a p V W))) ∧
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
    (LiteralShare_FullAudit_030 d L a p V W)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 032_before_LiteralShare_FullAudit_032
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/032_before_LiteralShare_FullAudit_032.txt" "032_before_LiteralShare_FullAudit_032\n"
-- HIGH100_LOCALIZATION_MARKER_END 032_before_LiteralShare_FullAudit_032
private abbrev LiteralShare_FullAudit_032 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(
    (
    (
    (columnSum p W) 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ (columnSum p W) 28 = 9 ∧ (columnSum p W) 29 = 9 ∧ Q (columnSum d L) L 29 = 16 ∧
    ((columnSum a V) 29 = 3 + 9 * carry (columnSum a V) (V - 29) ∧ carry (columnSum a V) (29 + 1) = carry (columnSum a V) (V - 29)) ∧ (columnSum d L) 30 = 12 ∧ (columnSum p W) 30 = 2 ∧ (columnSum a V) 30 = 9 ∧
    carry (columnSum a V) (V - 29) = 1 ∧ carry (columnSum a V) (V - 30) = 0 ∧ carry (columnSum a V) (V - 31) = 0 ∧
    carry (columnSum a V) 31 = 1 ∧ T (columnSum d L) L 30 = 4 ∧ carry (columnSum d L) (L - 31) = 0 ∧
    carry (columnSum d L) 30 = 0 ∧ carry (T (columnSum d L) L) 30 = 0 ∧ carry (R (columnSum d L) L) 30 = 1 ∧
    ((R (columnSum d L) L 30 = 8 ∧ Q (columnSum d L) L 30 = 17 ∧ carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 0) ∨
     (R (columnSum d L) L 30 = 8 ∧ Q (columnSum d L) L 30 = 18 ∧ carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 1) ∨
     (R (columnSum d L) L 30 = 9 ∧ Q (columnSum d L) L 30 = 9 ∧ carry (T (columnSum d L) L) (L - 31) = 1 ∧ carry (R (columnSum d L) L) (L - 31) = 0))) ∧
    ((R (columnSum d L) L 30 = 8 ∧ Q (columnSum d L) L 30 = 18 ∧
       carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 1) ∨
     (R (columnSum d L) L 30 = 9 ∧ Q (columnSum d L) L 30 = 9 ∧
       carry (T (columnSum d L) L) (L - 31) = 1 ∧ carry (R (columnSum d L) L) (L - 31) = 0))) ∧
    (3 ≤ (columnSum d L) 31 ∧ (columnSum d L) 31 ≤ 9 ∧ carry (columnSum p W) 31 = 0 ∧
     (Q (columnSum d L) L 30 = 18 → (columnSum d L) 31 = 3 ∨ (columnSum d L) 31 = 4 ∨ (columnSum d L) 31 = 9) ∧
     (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 4 ∨ (columnSum d L) 31 = 5 ∨ (columnSum d L) 31 = 6 ∨ (columnSum d L) 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ (columnSum d L) 31 = 3 ∧ (columnSum p W) 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ (columnSum a V) 31 + 3 = (columnSum d L) 31 ∧ (columnSum p W) 31 = (columnSum a V) 31 + 10 ∧
        ((columnSum a V) 31 = (columnSum a V) 31 + 9 * carry (columnSum a V) (V - 31) ∧
         carry (columnSum a V) 32 = carry (columnSum a V) (V - 31)))) ∧
     (Q (columnSum d L) L 30 = 9 → 33 ≤ V ∧ 35 ≤ L)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 033_before_LiteralShare_FullAudit_033
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/033_before_LiteralShare_FullAudit_033.txt" "033_before_LiteralShare_FullAudit_033\n"
-- HIGH100_LOCALIZATION_MARKER_END 033_before_LiteralShare_FullAudit_033
private abbrev LiteralShare_FullAudit_033 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(
    (
    (LiteralShare_FullAudit_032 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → Q (columnSum d L) L 31 = 9 →
      carry (Q (columnSum d L) L) 31 = 1 ∧
      nextColumns (Q (columnSum d L) L) L 31 = (9 + carry (Q (columnSum d L) L) (L - 31)) % 10 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 31 = 1 ∧
      Q (columnSum d L) L 32 ≠ 3 ∧ Q (columnSum d L) L 32 ≠ 8 ∧ Q (columnSum d L) L 32 ≠ 12 ∧ Q (columnSum d L) L 32 ≠ 17 ∧
      (Q (columnSum d L) L 32 = 9 →
        carry (Q (columnSum d L) L) 32 = 1 ∧
        carry (Q (columnSum d L) L) (L - 32) = carry (Q (columnSum d L) L) (L - 31) ∧
        nextColumns (Q (columnSum d L) L) L 32 = (9 + carry (Q (columnSum d L) L) (L - 31)) % 10 ∧
        carry (nextColumns (Q (columnSum d L) L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 32 =
          1 - carry (Q (columnSum d L) L) (L - 31)))) ∧
    (Q (columnSum d L) L 30 = 18 → (((columnSum d L) 31 = 3 ∧ T (columnSum d L) L 31 = 7 ∧ R (columnSum d L) L 31 = 14 ∧ Q (columnSum d L) L 31 = 9 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
     ((columnSum d L) 31 = 3 ∧ T (columnSum d L) L 31 = 7 ∧ R (columnSum d L) L 31 = 15 ∧ Q (columnSum d L) L 31 = 10 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
     ((columnSum d L) 31 = 3 ∧ T (columnSum d L) L 31 = 7 ∧ R (columnSum d L) L 31 = 15 ∧ Q (columnSum d L) L 31 = 11 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
     ((columnSum d L) 31 = 3 ∧ T (columnSum d L) L 31 = 8 ∧ R (columnSum d L) L 31 = 17 ∧ Q (columnSum d L) L 31 = 14 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
     ((columnSum d L) 31 = 3 ∧ T (columnSum d L) L 31 = 8 ∧ R (columnSum d L) L 31 = 17 ∧ Q (columnSum d L) L 31 = 15 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
     (((columnSum d L) 31 = 4 ∨ (columnSum d L) 31 = 9) ∧ T (columnSum d L) L 31 = 9 ∧ R (columnSum d L) L 31 = 18 ∧ Q (columnSum d L) L 31 = 16 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 0))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 034_before_LiteralShare_FullAudit_034
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/034_before_LiteralShare_FullAudit_034.txt" "034_before_LiteralShare_FullAudit_034\n"
-- HIGH100_LOCALIZATION_MARKER_END 034_before_LiteralShare_FullAudit_034
private abbrev LiteralShare_FullAudit_034 (d : Nat → Nat) (L : Nat) : Prop :=
((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 11 ∧ R (columnSum d L) L 31 = 2 ∧ Q (columnSum d L) L 31 = 5 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 11 ∧ R (columnSum d L) L 31 = 2 ∧ Q (columnSum d L) L 31 = 6 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
  ((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 11 ∧ R (columnSum d L) L 31 = 3 ∧ Q (columnSum d L) L 31 = 7 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 12 ∧ R (columnSum d L) L 31 = 4 ∧ Q (columnSum d L) L 31 = 9 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 12 ∧ R (columnSum d L) L 31 = 4 ∧ Q (columnSum d L) L 31 = 10 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
  ((columnSum d L) 31 = 5 ∧ T (columnSum d L) L 31 = 12 ∧ R (columnSum d L) L 31 = 5 ∧ Q (columnSum d L) L 31 = 11 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 6 ∧ T (columnSum d L) L 31 = 13 ∧ R (columnSum d L) L 31 = 6 ∧ Q (columnSum d L) L 31 = 13 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 6 ∧ T (columnSum d L) L 31 = 14 ∧ R (columnSum d L) L 31 = 9 ∧ Q (columnSum d L) L 31 = 9 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  (((columnSum d L) 31 = 4 ∨ (columnSum d L) 31 = 9) ∧ T (columnSum d L) L 31 = 9 ∧ R (columnSum d L) L 31 = 9 ∧ Q (columnSum d L) L 31 = 9 ∧ carry (columnSum d L) (L - 32) = 0 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 035_before_LiteralShare_FullAudit_035
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/035_before_LiteralShare_FullAudit_035.txt" "035_before_LiteralShare_FullAudit_035\n"
-- HIGH100_LOCALIZATION_MARKER_END 035_before_LiteralShare_FullAudit_035
private abbrev LiteralShare_FullAudit_035 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(
    (
    (
    (LiteralShare_FullAudit_033 d L a p V W) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ (columnSum a V) 31 + 3 = (columnSum d L) 31 ∧ (columnSum p W) 31 = (columnSum a V) 31 + 10 ∧
      ((columnSum a V) 31 = (columnSum a V) 31 + 9 * carry (columnSum a V) (V - 31) ∧ carry (columnSum a V) (31 + 1) = carry (columnSum a V) (V - 31)))) ∧
    (Q (columnSum d L) L 30 = 9 → (((columnSum d L) 31 = 4 ∧ T (columnSum d L) L 31 = 10 ∧ R (columnSum d L) L 31 = 0 ∧ Q (columnSum d L) L 31 = 1 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 0) ∨
  ((columnSum d L) 31 = 4 ∧ T (columnSum d L) L 31 = 10 ∧ R (columnSum d L) L 31 = 0 ∧ Q (columnSum d L) L 31 = 2 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 0 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
  ((columnSum d L) 31 = 4 ∧ T (columnSum d L) L 31 = 10 ∧ R (columnSum d L) L 31 = 1 ∧ Q (columnSum d L) L 31 = 4 ∧ carry (columnSum d L) (L - 32) = 1 ∧ carry (T (columnSum d L) L) (L - 32) = 1 ∧ carry (R (columnSum d L) L) (L - 32) = 1) ∨
  (LiteralShare_FullAudit_034 d L)))) ∧
    (Q (columnSum d L) L 30 = 9 →
      1 ≤ (columnSum a V) 31 ∧ (columnSum a V) 31 ≤ 6 ∧ (columnSum a V) 31 ≤ (columnSum p W) 32 ∧ (columnSum p W) 32 ≤ (columnSum a V) 31 + 10 ∧
      (columnSum a V) 31 ≤ (columnSum d L) 32 ∧ (columnSum d L) 32 ≤ (columnSum a V) 31 + 9 ∧
      (((columnSum a V) 32 = ((columnSum p W) 32 - (columnSum a V) 31) + 9 * carry (columnSum a V) (V - 32) ∧ carry (columnSum a V) 33 = carry (columnSum a V) (V - 32)) ∨
       ((columnSum a V) 32 = 9 ∧ (columnSum p W) 32 = (columnSum a V) 31 + 10 ∧ (columnSum d L) 32 = 2 * (columnSum a V) 31 + 2 ∧
        carry (columnSum a V) (V - 32) = 1 ∧ carry (columnSum a V) (V - 33) = 1 ∧ carry (columnSum a V) 33 = 0)) ∧
      ((carry (columnSum d L) (L - 32) = 1 ∨ (columnSum d L) 31 = 9) →
        ((columnSum a V) 32 = ((columnSum p W) 32 - (columnSum a V) 31) + 9 * carry (columnSum a V) (V - 32) ∧ carry (columnSum a V) 33 = carry (columnSum a V) (V - 32)) ∧ 34 ≤ V ∧ 36 ≤ L)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 036_before_LiteralShare_FullAudit_036
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/036_before_LiteralShare_FullAudit_036.txt" "036_before_LiteralShare_FullAudit_036\n"
-- HIGH100_LOCALIZATION_MARKER_END 036_before_LiteralShare_FullAudit_036
private abbrev LiteralShare_FullAudit_036 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((
    (LiteralShare_FullAudit_035 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 →
      (columnSum a V) 31 = 6 ∧ (columnSum p W) 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q (columnSum d L) L) 32 = 1 ∧
      (((columnSum d L) 32 = 6 ∧ T (columnSum d L) L 32 = 14 ∧ R (columnSum d L) L 32 = 8 ∧ Q (columnSum d L) L 32 = 18 ∧ carry (columnSum d L) (L - 33) = 1 ∧ carry (T (columnSum d L) L) (L - 33) = 0 ∧ carry (R (columnSum d L) L) (L - 33) = 1) ∨
  ((columnSum d L) 32 = 6 ∧ T (columnSum d L) L 32 = 14 ∧ R (columnSum d L) L 32 = 9 ∧ Q (columnSum d L) L 32 = 9 ∧ carry (columnSum d L) (L - 33) = 1 ∧ carry (T (columnSum d L) L) (L - 33) = 1 ∧ carry (R (columnSum d L) L) (L - 33) = 0) ∨
  ((columnSum d L) 32 = 9 ∧ T (columnSum d L) L 32 = 9 ∧ R (columnSum d L) L 32 = 9 ∧ Q (columnSum d L) L 32 = 9 ∧ carry (columnSum d L) (L - 33) = 0 ∧ carry (T (columnSum d L) L) (L - 33) = 1 ∧ carry (R (columnSum d L) L) (L - 33) = 0)) ∧
      ((columnSum d L) 32 = 6 → (columnSum p W) 32 = 9 ∧ ((columnSum a V) 32 = 3 + 9 * carry (columnSum a V) (V - 32) ∧ carry (columnSum a V) 33 = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) (W - 32) = 0) ∧
      ((columnSum d L) 32 = 9 → (columnSum p W) 32 = 11 ∧ ((columnSum a V) 32 = 5 + 9 * carry (columnSum a V) (V - 32) ∧ carry (columnSum a V) 33 = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) (W - 32) = 1))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → Q (columnSum d L) L 33 ≠ 9)) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 →
      12 ≤ (columnSum d L) 33 ∧ (columnSum d L) 33 ≤ 14 ∧ (columnSum d L) 33 = (columnSum p W) 33 + 10 ∧
      carry (columnSum p W) 33 = 1 ∧ carry (columnSum p W) (W - 33) = 0 ∧
      (((columnSum d L) 33 = 12 ∧ (columnSum p W) 33 = 2 ∧ (columnSum a V) 33 = 9 ∧
          carry (columnSum a V) (V - 32) = 1 ∧ carry (columnSum a V) (V - 33) = 0 ∧
          carry (columnSum a V) (V - 34) = 0 ∧ carry (columnSum a V) 34 = 1) ∨
       ((columnSum d L) 33 = 13 ∧ (columnSum p W) 33 = 3 ∧ (columnSum a V) 33 = 9 * carry (columnSum a V) (V - 33) ∧
          carry (columnSum a V) 34 = carry (columnSum a V) (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       ((columnSum d L) 33 = 14 ∧ (columnSum p W) 33 = 4 ∧ (columnSum a V) 33 = 1 + 9 * carry (columnSum a V) (V - 33) ∧
          carry (columnSum a V) 34 = carry (columnSum a V) (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 037_before_LiteralShare_FullAudit_037
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/037_before_LiteralShare_FullAudit_037.txt" "037_before_LiteralShare_FullAudit_037\n"
-- HIGH100_LOCALIZATION_MARKER_END 037_before_LiteralShare_FullAudit_037
private abbrev LiteralShare_FullAudit_037 (d : Nat → Nat) (L : Nat) : Prop :=
(
    ((columnSum d L) 33 = 12 ∧ T (columnSum d L) L 33 = 4 ∧ R (columnSum d L) L 33 = 10 ∧ Q (columnSum d L) L 33 = 0 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
    ((columnSum d L) 33 = 12 ∧ T (columnSum d L) L 33 = 5 ∧ R (columnSum d L) L 33 = 12 ∧ Q (columnSum d L) L 33 = 5 ∧ carry (columnSum d L) (L - 34) = 1 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = 1) ∨
    ((columnSum d L) 33 = 13 ∧ T (columnSum d L) L 33 = 6 ∧ R (columnSum d L) L 33 = 13 ∧ Q (columnSum d L) L 33 = 6 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
    ((columnSum d L) 33 = 13 ∧ T (columnSum d L) L 33 = 6 ∧ R (columnSum d L) L 33 = 13 ∧ Q (columnSum d L) L 33 = 7 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧ carry (R (columnSum d L) L) (L - 34) = 1) ∨
    ((columnSum d L) 33 = 13 ∧ T (columnSum d L) L 33 = 6 ∧ R (columnSum d L) L 33 = 14 ∧ Q (columnSum d L) L 33 = 8 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
    ((columnSum d L) 33 = 14 ∧ T (columnSum d L) L 33 = 8 ∧ R (columnSum d L) L 33 = 17 ∧ Q (columnSum d L) L 33 = 14 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
    ((columnSum d L) 33 = 14 ∧ T (columnSum d L) L 33 = 8 ∧ R (columnSum d L) L 33 = 17 ∧ Q (columnSum d L) L 33 = 15 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧ carry (R (columnSum d L) L) (L - 34) = 1) ∨
    ((columnSum d L) 33 = 14 ∧ T (columnSum d L) L 33 = 8 ∧ R (columnSum d L) L 33 = 18 ∧ Q (columnSum d L) L 33 = 16 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
    ((columnSum d L) 33 = 14 ∧ T (columnSum d L) L 33 = 8 ∧ R (columnSum d L) L 33 = 18 ∧ Q (columnSum d L) L 33 = 17 ∧ carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = 1))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 038_before_LiteralShare_FullAudit_038
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/038_before_LiteralShare_FullAudit_038.txt" "038_before_LiteralShare_FullAudit_038\n"
-- HIGH100_LOCALIZATION_MARKER_END 038_before_LiteralShare_FullAudit_038
private abbrev LiteralShare_FullAudit_038 (d : Nat → Nat) (L : Nat) : Prop :=
Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      (Q (columnSum d L) L 34 = 9 ∨ Q (columnSum d L) L 34 = 18) ∧ carry (Q (columnSum d L) L) 34 = 0 ∧
      nextColumns (Q (columnSum d L) L) L 34 = 9 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 34 = 0 ∧
      ((((columnSum d L) 34) = 4 ∧ (T (columnSum d L) L 34) = 9 ∧ (R (columnSum d L) L 34) = 9 ∧ (Q (columnSum d L) L 34) = 9 ∧ (carry (columnSum d L) (L - 35)) = 0 ∧ (carry (T (columnSum d L) L) (L - 35)) = 1 ∧ (carry (R (columnSum d L) L) (L - 35)) = 0) ∨
    (((columnSum d L) 34) = 5 ∧ (T (columnSum d L) L 34) = 12 ∧ (R (columnSum d L) L 34) = 4 ∧ (Q (columnSum d L) L 34) = 9 ∧ (carry (columnSum d L) (L - 35)) = 1 ∧ (carry (T (columnSum d L) L) (L - 35)) = 0 ∧ (carry (R (columnSum d L) L) (L - 35)) = 0) ∨
    (((columnSum d L) 34) = 6 ∧ (T (columnSum d L) L 34) = 14 ∧ (R (columnSum d L) L 34) = 8 ∧ (Q (columnSum d L) L 34) = 18 ∧ (carry (columnSum d L) (L - 35)) = 1 ∧ (carry (T (columnSum d L) L) (L - 35)) = 0 ∧ (carry (R (columnSum d L) L) (L - 35)) = 1) ∨
    (((columnSum d L) 34) = 6 ∧ (T (columnSum d L) L 34) = 14 ∧ (R (columnSum d L) L 34) = 9 ∧ (Q (columnSum d L) L 34) = 9 ∧ (carry (columnSum d L) (L - 35)) = 1 ∧ (carry (T (columnSum d L) L) (L - 35)) = 1 ∧ (carry (R (columnSum d L) L) (L - 35)) = 0) ∨
    (((columnSum d L) 34) = 9 ∧ (T (columnSum d L) L 34) = 9 ∧ (R (columnSum d L) L 34) = 9 ∧ (Q (columnSum d L) L 34) = 9 ∧ (carry (columnSum d L) (L - 35)) = 0 ∧ (carry (T (columnSum d L) L) (L - 35)) = 1 ∧ (carry (R (columnSum d L) L) (L - 35)) = 0)) ∧
      (Q (columnSum d L) L 34 = 9 → carry (Q (columnSum d L) L) (L - 34) = 0 ∧ carry (Q (columnSum d L) L) (L - 35) = 0) ∧
      (Q (columnSum d L) L 34 = 18 → carry (Q (columnSum d L) L) (L - 34) = 1)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 039_before_LiteralShare_FullAudit_039
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/039_before_LiteralShare_FullAudit_039.txt" "039_before_LiteralShare_FullAudit_039\n"
-- HIGH100_LOCALIZATION_MARKER_END 039_before_LiteralShare_FullAudit_039
private abbrev LiteralShare_FullAudit_039 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((((LiteralShare_FullAudit_036 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 →
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 33 = 0 ∧
      (Q (columnSum d L) L 33 = 0 ∨ (5 ≤ Q (columnSum d L) L 33 ∧ Q (columnSum d L) L 33 ≤ 8) ∨
        (14 ≤ Q (columnSum d L) L 33 ∧ Q (columnSum d L) L 33 ≤ 17)) ∧
      (LiteralShare_FullAudit_037 d L))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 →
      Q (columnSum d L) L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      ((columnSum d L) 33 = 12 → Q (columnSum d L) L 33 = 0 ∧ (columnSum p W) 33 = 2 ∧ carry (columnSum p W) 34 = 0 ∧
        (columnSum d L) 34 = (columnSum p W) 34 % 10 + 2 + carry (columnSum p W) (W - 34) ∧ (columnSum d L) 34 ≤ 12))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      ((columnSum d L) 34 = 4 ∨ (columnSum d L) 34 = 5 ∨ (columnSum d L) 34 = 6 ∨ (columnSum d L) 34 = 9) ∧
      (columnSum a V) 34 + 3 = (columnSum d L) 34 ∧ (columnSum p W) 34 = (columnSum a V) 34 + 10 ∧ ((columnSum a V) 34 = (columnSum a V) 34 + 9 * carry (columnSum a V) (V - 34) ∧ carry (columnSum a V) 35 = carry (columnSum a V) (V - 34)) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry (columnSum d L) 34 = 1 ∧ carry (T (columnSum d L) L) 34 = 0 ∧
      carry (R (columnSum d L) L) 34 = 1 ∧ carry (columnSum p W) (W - 34) = 1 ∧ carry (columnSum a V) 35 = 0 ∧ carry (columnSum p W) 35 = 1)) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → (LiteralShare_FullAudit_038 d L))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      (((Q (columnSum d L) L) 34 = 9 ∨ (Q (columnSum d L) L) 34 = 18) ∧
  ((Q (columnSum d L) L) 34 = 9 → carry (Q (columnSum d L) L) 34 = 0 ∧ carry (Q (columnSum d L) L) (L - 34) = 0) ∧
  nextColumns (Q (columnSum d L) L) L 34 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 34 = 0 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 34 = 0 ∧
  carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - (34 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - (34 + 1)) = 1) ∧
      ¬ ((Q (columnSum d L) L) 34 = 9 ∧ carry (Q (columnSum d L) L) 34 = 0 ∧ carry (Q (columnSum d L) L) (L - 34) = 1 ∧
  nextColumns (Q (columnSum d L) L) L 34 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 34 = 1 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 34 = 0) ∧
      (Q (columnSum d L) L 34 = 9 → Q (columnSum d L) L 35 = 0 ∨ (5 ≤ Q (columnSum d L) L 35 ∧ Q (columnSum d L) L 35 ≤ 8)) ∧
      (Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 0 ∨ (5 ≤ Q (columnSum d L) L 35 ∧ Q (columnSum d L) L 35 ≤ 9) ∨
        (14 ≤ Q (columnSum d L) L 35 ∧ Q (columnSum d L) L 35 ≤ 17)) ∧
      (Q (columnSum d L) L 35 = 0 → (((Q (columnSum d L) L) 36 = 9 ∨ (Q (columnSum d L) L) 36 = 18) ∧
  ((Q (columnSum d L) L) 36 = 9 → carry (Q (columnSum d L) L) 36 = 0 ∧ carry (Q (columnSum d L) L) (L - 36) = 0) ∧
  nextColumns (Q (columnSum d L) L) L 36 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 36 = 0 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 36 = 0 ∧
  carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - (36 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - (36 + 1)) = 1) ∧
        (Q (columnSum d L) L 36 = 9 ∨ Q (columnSum d L) L 36 = 18))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 040_before_LiteralShare_FullAudit_040
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/040_before_LiteralShare_FullAudit_040.txt" "040_before_LiteralShare_FullAudit_040\n"
-- HIGH100_LOCALIZATION_MARKER_END 040_before_LiteralShare_FullAudit_040
private abbrev LiteralShare_FullAudit_040 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_039 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      ((((columnSum d L) 34) = 4 ∧ ((columnSum d L) 35) = 5 ∧ ((columnSum p W) 35) = 3 ∧ ((columnSum p W) 35) - ((columnSum a V) 34) = 2) ∨
  (((columnSum d L) 34) = 5 ∧ ((columnSum d L) 35) = 10 ∧ ((columnSum p W) 35) = 7 ∧ ((columnSum p W) 35) - ((columnSum a V) 34) = 5) ∨
  (((columnSum d L) 34) = 6 ∧ (Q (columnSum d L) L 34) = 18 ∧
    ((((columnSum d L) 35) = 9 ∧ ((columnSum p W) 35) = 5 ∧ ((columnSum p W) 35) - ((columnSum a V) 34) = 2) ∨
     (((columnSum d L) 35) = 12 ∧ ((columnSum p W) 35) = 8 ∧ ((columnSum p W) 35) - ((columnSum a V) 34) = 5)))) ∧
      ((columnSum a V) 35 = ((columnSum p W) 35 - (columnSum a V) 34) + 9 * carry (columnSum a V) (V - 35) ∧ carry (columnSum a V) 36 = carry (columnSum a V) (V - 35)) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry (columnSum p W) 36 = 0 ∧ carry (columnSum p W) (W - 35) = 0 ∧
      (Q (columnSum d L) L 35 = 0 →
        (Q (columnSum d L) L 36 = 9 → Q (columnSum d L) L 37 = 0 ∨ (5 ≤ Q (columnSum d L) L 37 ∧ Q (columnSum d L) L 37 ≤ 8)) ∧
        (Q (columnSum d L) L 36 = 18 → Q (columnSum d L) L 37 = 0 ∨ (5 ≤ Q (columnSum d L) L 37 ∧ Q (columnSum d L) L 37 ≤ 9) ∨
          (14 ≤ Q (columnSum d L) L 37 ∧ Q (columnSum d L) L 37 ≤ 17)) ∧
        (Q (columnSum d L) L 37 = 0 → (((Q (columnSum d L) L) 38 = 9 ∨ (Q (columnSum d L) L) 38 = 18) ∧
  ((Q (columnSum d L) L) 38 = 9 → carry (Q (columnSum d L) L) 38 = 0 ∧ carry (Q (columnSum d L) L) (L - 38) = 0) ∧
  nextColumns (Q (columnSum d L) L) L 38 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 38 = 0 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 38 = 0 ∧
  carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - (38 + 1)) = 1 ∧
  carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - (38 + 1)) = 1))))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 35 ≠ 9 ∧ (columnSum d L) 35 ≠ 9 ∧
      (Q (columnSum d L) L 34 = 18 → (columnSum d L) 35 = 12 ∧ (columnSum p W) 35 = 8 ∧ ((columnSum a V) 35 = 5 + 9 * carry (columnSum a V) (V - 35) ∧ carry (columnSum a V) 36 = carry (columnSum a V) (V - 35)) ∧
        (((T (columnSum d L) L 35) = 4 ∧ (R (columnSum d L) L 35) = 10 ∧ (Q (columnSum d L) L 35) = 0 ∧ (carry (columnSum d L) (L - 36)) = 0 ∧ (carry (T (columnSum d L) L) (L - 36)) = 1 ∧ (carry (R (columnSum d L) L) (L - 36)) = 0) ∨
  ((T (columnSum d L) L 35) = 5 ∧ (R (columnSum d L) L 35) = 12 ∧ (Q (columnSum d L) L 35) = 5 ∧ (carry (columnSum d L) (L - 36)) = 1 ∧ (carry (T (columnSum d L) L) (L - 36)) = 1 ∧ (carry (R (columnSum d L) L) (L - 36)) = 1)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 041_before_LiteralShare_FullAudit_041
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/041_before_LiteralShare_FullAudit_041.txt" "041_before_LiteralShare_FullAudit_041\n"
-- HIGH100_LOCALIZATION_MARKER_END 041_before_LiteralShare_FullAudit_041
private abbrev LiteralShare_FullAudit_041 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_040 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 → Q (columnSum d L) L 34 = 18 →
      4 ≤ (columnSum p W) 36 ∧ (columnSum p W) 36 ≤ 15 ∧ 9 ≤ (columnSum d L) 36 ∧ (columnSum d L) 36 ≤ 18 ∧
      (Q (columnSum d L) L 35 = 0 →
        (columnSum d L) 36 = 9 ∧ T (columnSum d L) L 36 = 9 ∧ R (columnSum d L) L 36 = 9 ∧ Q (columnSum d L) L 36 = 9 ∧
        (columnSum p W) 36 = 10 ∧ ((columnSum a V) 36 = 5 + 9 * carry (columnSum a V) (V - 36) ∧ carry (columnSum a V) 37 = carry (columnSum a V) (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry (columnSum p W) 37 = 1 ∧ carry (columnSum p W) (W - 36) = 1 ∧
        carry (columnSum d L) 37 = 1 ∧ carry (T (columnSum d L) L) 37 = 0 ∧ carry (R (columnSum d L) L) 37 = 1 ∧
        carry (columnSum d L) (L - 37) = 0 ∧ carry (T (columnSum d L) L) (L - 37) = 1 ∧
        carry (R (columnSum d L) L) (L - 37) = 0) ∧
      (Q (columnSum d L) L 35 = 5 → 14 ≤ (columnSum d L) 36))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 →
      (columnSum d L) 36 = 18 ∧ T (columnSum d L) L 36 = 17 ∧ R (columnSum d L) L 36 = 14 ∧ Q (columnSum d L) L 36 = 9 ∧
      (columnSum p W) 36 = 9 ∧ ((columnSum a V) 36 = 4 + 9 * carry (columnSum a V) (V - 36) ∧ carry (columnSum a V) 37 = carry (columnSum a V) (V - 36)) ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry (columnSum p W) 37 = 0 ∧ carry (columnSum p W) (W - 36) = 1 ∧ carry (columnSum p W) (W - 37) = 1 ∧
      carry (columnSum d L) 37 = 1 ∧ carry (T (columnSum d L) L) 37 = 1 ∧ carry (R (columnSum d L) L) 37 = 1 ∧
      carry (columnSum d L) (L - 37) = 0 ∧ carry (T (columnSum d L) L) (L - 37) = 0 ∧ carry (R (columnSum d L) L) (L - 37) = 0 ∧
      carry (Q (columnSum d L) L) 36 = 0 ∧ carry (Q (columnSum d L) L) 37 = 0 ∧
      nextColumns (Q (columnSum d L) L) L 36 = 14 + carry (Q (columnSum d L) L) (L - 36) ∧
      carry (nextColumns (Q (columnSum d L) L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ (Q (columnSum d L) L 36 = 9 ∧ carry (Q (columnSum d L) L) 36 = 0 ∧ carry (Q (columnSum d L) L) (L - 36) = 1 ∧
      nextColumns (Q (columnSum d L) L) L 36 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 36 = 0)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 042_before_LiteralShare_FullAudit_042
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/042_before_LiteralShare_FullAudit_042.txt" "042_before_LiteralShare_FullAudit_042\n"
-- HIGH100_LOCALIZATION_MARKER_END 042_before_LiteralShare_FullAudit_042
private abbrev LiteralShare_FullAudit_042 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 37) = 0 ∧ (T (columnSum d L) L 37) = 1 ∧ (R (columnSum d L) L 37) = 4 ∧ (Q (columnSum d L) L 37) = 9 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 1 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (((columnSum d L) 37) = 0 ∧ (T (columnSum d L) L 37) = 1 ∧ (R (columnSum d L) L 37) = 4 ∧ (Q (columnSum d L) L 37) = 10 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 1 ∧ (carry (R (columnSum d L) L) (L - 38)) = 1) ∨
  (((columnSum d L) 37) = 0 ∧ (T (columnSum d L) L 37) = 2 ∧ (R (columnSum d L) L 37) = 5 ∧ (Q (columnSum d L) L 37) = 11 ∧ (carry (columnSum d L) (L - 38)) = 1 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (((columnSum d L) 37) = 0 ∧ (T (columnSum d L) L 37) = 2 ∧ (R (columnSum d L) L 37) = 6 ∧ (Q (columnSum d L) L 37) = 14 ∧ (carry (columnSum d L) (L - 38)) = 1 ∧ (carry (T (columnSum d L) L) (L - 38)) = 1 ∧ (carry (R (columnSum d L) L) (L - 38)) = 1) ∨
  (((columnSum d L) 37) = 1 ∧ (T (columnSum d L) L 37) = 3 ∧ (R (columnSum d L) L 37) = 7 ∧ (Q (columnSum d L) L 37) = 15 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (((columnSum d L) 37) = 1 ∧ (T (columnSum d L) L 37) = 3 ∧ (R (columnSum d L) L 37) = 7 ∧ (Q (columnSum d L) L 37) = 16 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 1) ∨
  (((columnSum d L) 37) = 1 ∧ (T (columnSum d L) L 37) = 4 ∧ (R (columnSum d L) L 37) = 9 ∧ (Q (columnSum d L) L 37) = 9 ∧ (carry (columnSum d L) (L - 38)) = 1 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (((columnSum d L) 37) = 4 ∧ (T (columnSum d L) L 37) = 9 ∧ (R (columnSum d L) L 37) = 9 ∧ (Q (columnSum d L) L 37) = 9 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (((columnSum d L) 37) = 9 ∧ (T (columnSum d L) L 37) = 9 ∧ (R (columnSum d L) L 37) = 9 ∧ (Q (columnSum d L) L 37) = 9 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 043_before_LiteralShare_FullAudit_043
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/043_before_LiteralShare_FullAudit_043.txt" "043_before_LiteralShare_FullAudit_043\n"
-- HIGH100_LOCALIZATION_MARKER_END 043_before_LiteralShare_FullAudit_043
private abbrev LiteralShare_FullAudit_043 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_041 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 →
      ((((columnSum d L) 37) = 0 ∧ (T (columnSum d L) L 37) = 1 ∧ (R (columnSum d L) L 37) = 3 ∧ (Q (columnSum d L) L 37) = 7 ∧ (carry (columnSum d L) (L - 38)) = 0 ∧ (carry (T (columnSum d L) L) (L - 38)) = 0 ∧ (carry (R (columnSum d L) L) (L - 38)) = 0) ∨
  (LiteralShare_FullAudit_042 d L)) ∧
      ((columnSum d L) 37 = 0 ∨ (columnSum d L) 37 = 1 ∨ (columnSum d L) 37 = 4 ∨ (columnSum d L) 37 = 9) ∧
      ((columnSum p W) 37 = 9 ∨ (columnSum p W) 37 = 10 ∨ (columnSum p W) 37 = 11 ∨ (columnSum p W) 37 = 14) ∧
      ((columnSum p W) 37 ≤ 11 → ((columnSum a V) 37 = (columnSum p W) 37 - 4 + 9 * carry (columnSum a V) (V - 37) ∧ carry (columnSum a V) 38 = carry (columnSum a V) (V - 37))) ∧
      ((columnSum p W) 37 = 14 → (columnSum a V) 37 = 9 ∧ carry (columnSum a V) 38 = 0 ∧
        carry (columnSum a V) (V - 36) = 0 ∧ carry (columnSum a V) (V - 37) = 1 ∧ carry (columnSum a V) (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry (columnSum p W) 38 = (columnSum p W) 37 / 10 ∧
      carry (nextColumns (Q (columnSum d L) L) L) 37 = 1 ∧
      (Q (columnSum d L) L 37 = 9 → carry (Q (columnSum d L) L) (L - 37) = 1 ∧
        nextColumns (Q (columnSum d L) L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 37 = 1) ∧
      ¬ (Q (columnSum d L) L 37 = 9 ∧ carry (Q (columnSum d L) L) 37 = 0 ∧ carry (Q (columnSum d L) L) (L - 37) = 1 ∧
      nextColumns (Q (columnSum d L) L) L 37 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 37 = 0))) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 →
      (Q (columnSum d L) L 37 = 9 →
        (Q (columnSum d L) L 38 = 9 ∨ Q (columnSum d L) L 38 = 10 ∨ Q (columnSum d L) L 38 = 11 ∨
          Q (columnSum d L) L 38 = 14 ∨ Q (columnSum d L) L 38 = 15 ∨ Q (columnSum d L) L 38 = 16) ∧
        carry (nextColumns (Q (columnSum d L) L) L) 38 = 1 ∧
        (Q (columnSum d L) L 38 = 9 → carry (Q (columnSum d L) L) (L - 38) = 1 ∧
          nextColumns (Q (columnSum d L) L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 39) = 1 →
            (Q (columnSum d L) L 38 = 9 ∧ carry (Q (columnSum d L) L) 38 = 0 ∧ carry (Q (columnSum d L) L) (L - 38) = 1 ∧
            nextColumns (Q (columnSum d L) L) L 38 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 38 = 1 ∧
            carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 38 = 0)))) ∧
      ((columnSum d L) 37 = 4 →
        (columnSum p W) 37 = 14 ∧ (columnSum d L) 38 = 4 ∧ T (columnSum d L) L 38 = 9 ∧ R (columnSum d L) L 38 = 9 ∧ Q (columnSum d L) L 38 = 9 ∧
        carry (columnSum d L) 38 = 0 ∧ carry (T (columnSum d L) L) 38 = 1 ∧ carry (R (columnSum d L) L) 38 = 1 ∧
        carry (columnSum d L) (L - 39) = 1 ∧ carry (T (columnSum d L) L) (L - 39) = 0 ∧
        carry (R (columnSum d L) L) (L - 39) = 0 ∧ (columnSum p W) 38 = 9 ∧ (columnSum a V) 38 = 9 ∧ carry (columnSum a V) 39 = 0 ∧
        carry (columnSum a V) (V - 38) = 1 ∧ carry (columnSum a V) (V - 39) = 1 ∧ carry (columnSum p W) 39 = 1 ∧
        carry (columnSum p W) (W - 38) = 0 ∧ carry (columnSum p W) (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        (columnSum d L) 39 = ((columnSum p W) 39 + 1) % 10 + 9 ∧ 9 ≤ (columnSum d L) 39)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 044_before_LiteralShare_FullAudit_044
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/044_before_LiteralShare_FullAudit_044.txt" "044_before_LiteralShare_FullAudit_044\n"
-- HIGH100_LOCALIZATION_MARKER_END 044_before_LiteralShare_FullAudit_044
private abbrev LiteralShare_FullAudit_044 (d : Nat → Nat) (L : Nat) : Prop :=
((((columnSum d L) 39) = 9 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 10 ∧ (T (columnSum d L) L 39) = 1 ∧ (R (columnSum d L) L 39) = 4 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 1 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 10 ∧ (T (columnSum d L) L 39) = 1 ∧ (R (columnSum d L) L 39) = 4 ∧ (Q (columnSum d L) L 39) = 10 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 1 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 5 ∧ (Q (columnSum d L) L 39) = 11 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 6 ∧ (Q (columnSum d L) L 39) = 14 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 1 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 3 ∧ (R (columnSum d L) L 39) = 7 ∧ (Q (columnSum d L) L 39) = 15 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 3 ∧ (R (columnSum d L) L 39) = 7 ∧ (Q (columnSum d L) L 39) = 16 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 12 ∧ (T (columnSum d L) L 39) = 4 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 14 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 045_before_LiteralShare_FullAudit_045
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/045_before_LiteralShare_FullAudit_045.txt" "045_before_LiteralShare_FullAudit_045\n"
-- HIGH100_LOCALIZATION_MARKER_END 045_before_LiteralShare_FullAudit_045
private abbrev LiteralShare_FullAudit_045 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((columnSum p W) 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ (columnSum p W) 28 = 9 ∧ (columnSum p W) 29 = 4 ∧ ((columnSum a V) 29 = 0 + 9 * carry (columnSum a V) (V - 29) ∧ carry (columnSum a V) (29 + 1) = carry (columnSum a V) (V - 29)) ∧ carry (columnSum d L) 30 = 1 ∧ carry (T (columnSum d L) L) 30 = 0 ∧ carry (R (columnSum d L) L) 30 = 1 ∧ ((Q (columnSum d L) L 29 = 14 ∧ ((columnSum d L) 30 = 4 ∨ (columnSum d L) 30 = 5 ∨ (columnSum d L) 30 = 6 ∨ (columnSum d L) 30 = 9)) ∨ (Q (columnSum d L) L 29 = 15 ∧ ((columnSum d L) 30 = 4 ∨ (columnSum d L) 30 = 6 ∨ (columnSum d L) 30 = 7 ∨ (columnSum d L) 30 = 8 ∨ (columnSum d L) 30 = 9)) ∨ (Q (columnSum d L) L 29 = 16 ∧ ((columnSum d L) 30 = 9 ∨ (columnSum d L) 30 = 10 ∨ (columnSum d L) 30 = 11))) ∧ ((32 ≤ V ∧ 34 ≤ L ∧ (columnSum p W) 30 ≤ 7 ∧ (columnSum d L) 30 = (columnSum p W) 30 + 4 ∧ carry (columnSum p W) (W - 30) = 0 ∧ ((columnSum a V) 30 = (columnSum p W) 30 + 9 * carry (columnSum a V) (V - 30) ∧ carry (columnSum a V) (30 + 1) = carry (columnSum a V) (V - 30))) ∨ (Q (columnSum d L) L 29 = 14 ∧ (columnSum p W) 30 = 10 ∧ (columnSum d L) 30 = 5 ∧ (columnSum a V) 30 = 9 ∧ carry (columnSum a V) (V - 29) = 0 ∧ carry (columnSum a V) (V - 30) = 1 ∧ carry (columnSum a V) (V - 31) = 1 ∧ carry (columnSum a V) 31 = 0 ∧ carry (columnSum p W) (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ ((Q (columnSum d L) L 29 = 14 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 1 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 10)) ∨ (Q (columnSum d L) L 29 = 15 ∧ ((columnSum p W) 30 = 0 ∨ (columnSum p W) 30 = 2 ∨ (columnSum p W) 30 = 3 ∨ (columnSum p W) 30 = 4 ∨ (columnSum p W) 30 = 5)) ∨ (Q (columnSum d L) L 29 = 16 ∧ ((columnSum p W) 30 = 5 ∨ (columnSum p W) 30 = 6 ∨ (columnSum p W) 30 = 7)))) ∧
    ¬ (((Q (columnSum d L) L 29) = 14 ∧ ((Q (columnSum d L) L 30) = 3 ∨ (Q (columnSum d L) L 30) = 8 ∨ (Q (columnSum d L) L 30) = 12 ∨ (Q (columnSum d L) L 30) = 17)) ∨
  ((Q (columnSum d L) L 29) = 15 ∧ ((Q (columnSum d L) L 30) = 2 ∨ (Q (columnSum d L) L 30) = 7 ∨ (Q (columnSum d L) L 30) = 11 ∨ (Q (columnSum d L) L 30) = 16)) ∨
  ((Q (columnSum d L) L 29) = 16 ∧ ((Q (columnSum d L) L 30) = 1 ∨ (Q (columnSum d L) L 30) = 6 ∨ (Q (columnSum d L) L 30) = 10 ∨ (Q (columnSum d L) L 30) = 15))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 046_before_LiteralShare_FullAudit_046
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/046_before_LiteralShare_FullAudit_046.txt" "046_before_LiteralShare_FullAudit_046\n"
-- HIGH100_LOCALIZATION_MARKER_END 046_before_LiteralShare_FullAudit_046
private abbrev LiteralShare_FullAudit_046 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 5 ∧ (Q (columnSum d L) L 30) = 11 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 6 ∧ (Q (columnSum d L) L 30) = 13 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 6 ∧ (Q (columnSum d L) L 30) = 14 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 7 ∧ (Q (columnSum d L) L 30) = 15 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 7 ∧ (Q (columnSum d L) L 30) = 16 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 14 ∧ (R (columnSum d L) L 30) = 8 ∧ (Q (columnSum d L) L 30) = 18 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 14 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 047_before_LiteralShare_FullAudit_047
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/047_before_LiteralShare_FullAudit_047.txt" "047_before_LiteralShare_FullAudit_047\n"
-- HIGH100_LOCALIZATION_MARKER_END 047_before_LiteralShare_FullAudit_047
private abbrev LiteralShare_FullAudit_047 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 30) = 4 ∧ (T (columnSum d L) L 30) = 10 ∧ (R (columnSum d L) L 30) = 0 ∧ (Q (columnSum d L) L 30) = 1 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 4 ∧ (T (columnSum d L) L 30) = 10 ∧ (R (columnSum d L) L 30) = 0 ∧ (Q (columnSum d L) L 30) = 2 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 4 ∧ (T (columnSum d L) L 30) = 10 ∧ (R (columnSum d L) L 30) = 1 ∧ (Q (columnSum d L) L 30) = 4 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 5 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 6 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 3 ∧ (Q (columnSum d L) L 30) = 7 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 10 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (LiteralShare_FullAudit_046 d L)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 048_before_LiteralShare_FullAudit_048
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/048_before_LiteralShare_FullAudit_048.txt" "048_before_LiteralShare_FullAudit_048\n"
-- HIGH100_LOCALIZATION_MARKER_END 048_before_LiteralShare_FullAudit_048
private abbrev LiteralShare_FullAudit_048 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 16 ∧ (R (columnSum d L) L 30) = 13 ∧ (Q (columnSum d L) L 30) = 8 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 17 ∧ (R (columnSum d L) L 30) = 14 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 17 ∧ (R (columnSum d L) L 30) = 14 ∧ (Q (columnSum d L) L 30) = 10 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 17 ∧ (R (columnSum d L) L 30) = 15 ∧ (Q (columnSum d L) L 30) = 12 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 16 ∧ (Q (columnSum d L) L 30) = 13 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 16 ∧ (Q (columnSum d L) L 30) = 14 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 17 ∧ (Q (columnSum d L) L 30) = 15 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 0 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 049_before_LiteralShare_FullAudit_049
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/049_before_LiteralShare_FullAudit_049.txt" "049_before_LiteralShare_FullAudit_049\n"
-- HIGH100_LOCALIZATION_MARKER_END 049_before_LiteralShare_FullAudit_049
private abbrev LiteralShare_FullAudit_049 (d : Nat → Nat) (L : Nat) : Prop :=
(((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 2 ∧ (R (columnSum d L) L 30) = 5 ∧ (Q (columnSum d L) L 30) = 11 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 2 ∧ (R (columnSum d L) L 30) = 5 ∧ (Q (columnSum d L) L 30) = 12 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 3 ∧ (R (columnSum d L) L 30) = 6 ∧ (Q (columnSum d L) L 30) = 13 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 3 ∧ (R (columnSum d L) L 30) = 6 ∧ (Q (columnSum d L) L 30) = 14 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 3 ∧ (R (columnSum d L) L 30) = 7 ∧ (Q (columnSum d L) L 30) = 16 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 4 ∧ (R (columnSum d L) L 30) = 8 ∧ (Q (columnSum d L) L 30) = 17 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 4 ∧ (R (columnSum d L) L 30) = 8 ∧ (Q (columnSum d L) L 30) = 18 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 4 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 050_before_LiteralShare_FullAudit_050
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/050_before_LiteralShare_FullAudit_050.txt" "050_before_LiteralShare_FullAudit_050\n"
-- HIGH100_LOCALIZATION_MARKER_END 050_before_LiteralShare_FullAudit_050
private abbrev LiteralShare_FullAudit_050 (d : Nat → Nat) (L : Nat) : Prop :=
((Q (columnSum d L) L 29) = 15 ∧ ((((columnSum d L) 30) = 4 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 0 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 14 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 0 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 10 ∧ (Q (columnSum d L) L 30) = 1 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 30) = 3 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 30) = 4 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 16 ∧ (R (columnSum d L) L 30) = 12 ∧ (Q (columnSum d L) L 30) = 5 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 16 ∧ (R (columnSum d L) L 30) = 12 ∧ (Q (columnSum d L) L 30) = 6 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (LiteralShare_FullAudit_048 d L))) ∨
  ((Q (columnSum d L) L 29) = 16 ∧ ((((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 0 ∧ (R (columnSum d L) L 30) = 0 ∧ (Q (columnSum d L) L 30) = 2 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 0 ∧ (R (columnSum d L) L 30) = 1 ∧ (Q (columnSum d L) L 30) = 3 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 0 ∧ (R (columnSum d L) L 30) = 1 ∧ (Q (columnSum d L) L 30) = 4 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 1 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 5 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 1 ∧ (R (columnSum d L) L 30) = 3 ∧ (Q (columnSum d L) L 30) = 7 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 1 ∧ (R (columnSum d L) L 30) = 3 ∧ (Q (columnSum d L) L 30) = 8 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      (((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 2 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (LiteralShare_FullAudit_049 d L)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 051_before_LiteralShare_FullAudit_051
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/051_before_LiteralShare_FullAudit_051.txt" "051_before_LiteralShare_FullAudit_051\n"
-- HIGH100_LOCALIZATION_MARKER_END 051_before_LiteralShare_FullAudit_051
private abbrev LiteralShare_FullAudit_051 (d : Nat → Nat) (L : Nat) : Prop :=
((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 30) = 3 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 30) = 4 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 17 ∧ (R (columnSum d L) L 30) = 15 ∧ (Q (columnSum d L) L 30) = 12 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 16 ∧ (Q (columnSum d L) L 30) = 13 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 16 ∧ (Q (columnSum d L) L 30) = 14 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 18 ∧ (R (columnSum d L) L 30) = 17 ∧ (Q (columnSum d L) L 30) = 15 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 16 ∧ ((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 0 ∧ (R (columnSum d L) L 30) = 0 ∧ (Q (columnSum d L) L 30) = 2 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 16 ∧ ((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 4 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 052_before_LiteralShare_FullAudit_052
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/052_before_LiteralShare_FullAudit_052.txt" "052_before_LiteralShare_FullAudit_052\n"
-- HIGH100_LOCALIZATION_MARKER_END 052_before_LiteralShare_FullAudit_052
private abbrev LiteralShare_FullAudit_052 (d : Nat → Nat) (L : Nat) : Prop :=
(((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 5 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 6 ∧ (Q (columnSum d L) L 30) = 14 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 7 ∧ (T (columnSum d L) L 30) = 15 ∧ (R (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 30) = 3 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 8 ∧ (T (columnSum d L) L 30) = 17 ∧ (R (columnSum d L) L 30) = 15 ∧ (Q (columnSum d L) L 30) = 12 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 15 ∧ ((columnSum d L) 30) = 9 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 0 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 16 ∧ ((columnSum d L) 30) = 10 ∧ (T (columnSum d L) L 30) = 2 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      ((Q (columnSum d L) L 29) = 16 ∧ ((columnSum d L) 30) = 11 ∧ (T (columnSum d L) L 30) = 4 ∧ (R (columnSum d L) L 30) = 8 ∧ (Q (columnSum d L) L 30) = 18 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 053_before_LiteralShare_FullAudit_053
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/053_before_LiteralShare_FullAudit_053.txt" "053_before_LiteralShare_FullAudit_053\n"
-- HIGH100_LOCALIZATION_MARKER_END 053_before_LiteralShare_FullAudit_053
private abbrev LiteralShare_FullAudit_053 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((LiteralShare_FullAudit_045 d L a p V W) ∧
    (((Q (columnSum d L) L 29) = 14 ∧ ((((columnSum d L) 30) = 4 ∧ (T (columnSum d L) L 30) = 9 ∧ (R (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (LiteralShare_FullAudit_047 d L))) ∨
  (LiteralShare_FullAudit_050 d L)) ∧
    ((columnSum p W) 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    ((columnSum p W) 30 ≤ 7 →     (columnSum p W) 30 ≤ (columnSum p W) (30 + 1) + 1 ∧ (columnSum p W) (30 + 1) ≤ (columnSum p W) 30 + 10 ∧
    (columnSum p W) 30 ≤ (columnSum d L) (30 + 1) ∧ (columnSum d L) (30 + 1) ≤ (columnSum p W) 30 + 10 ∧
    (((columnSum p W) 30 ≤ (columnSum p W) (30 + 1) ∧ (columnSum p W) (30 + 1) ≤ (columnSum p W) 30 + 9 ∧
      ((columnSum a V) (30 + 1) = (columnSum p W) (30 + 1) - (columnSum p W) 30 + 9 * carry (columnSum a V) (V - (30 + 1)) ∧ carry (columnSum a V) ((30 + 1) + 1) = carry (columnSum a V) (V - (30 + 1))) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < (columnSum p W) 30 ∧ (columnSum p W) (30 + 1) + 1 = (columnSum p W) 30 ∧ (columnSum d L) (30 + 1) + 1 = 2 * (columnSum p W) 30 ∧
      (columnSum a V) (30 + 1) = 9 ∧ carry (columnSum a V) (V - 30) = 1 ∧ carry (columnSum a V) (V - (30 + 1)) = 0 ∧
      carry (columnSum a V) (V - (30 + 2)) = 0 ∧ carry (columnSum a V) (30 + 2) = 1 ∧
      carry (columnSum p W) (W - (30 + 1)) = 0) ∨
     ((columnSum p W) (30 + 1) = (columnSum p W) 30 + 10 ∧ (columnSum d L) (30 + 1) = 2 * (columnSum p W) 30 + 1 ∧
      (columnSum a V) (30 + 1) = 9 ∧ carry (columnSum a V) (V - 30) = 0 ∧ carry (columnSum a V) (V - (30 + 1)) = 1 ∧
      carry (columnSum a V) (V - (30 + 2)) = 1 ∧ carry (columnSum a V) (30 + 2) = 0 ∧
      carry (columnSum p W) (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    ((columnSum p W) 30 ≤ 7 →
      ((columnSum p W) 31 = (columnSum p W) 30 + 10 → ((7 = 7 ∧ (((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 6 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 7 ∧ (Q (columnSum d L) L 30) = 15 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (LiteralShare_FullAudit_051 d L))) ∨
    (7 = 9 ∧ (LiteralShare_FullAudit_052 d L)))) ∧
      ((columnSum p W) 31 + 1 = (columnSum p W) 30 → ((9 = 7 ∧ (((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 5 ∧ (T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 6 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
      ((Q (columnSum d L) L 29) = 14 ∧ ((columnSum d L) 30) = 6 ∧ (T (columnSum d L) L 30) = 13 ∧ (R (columnSum d L) L 30) = 7 ∧ (Q (columnSum d L) L 30) = 15 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
      (LiteralShare_FullAudit_051 d L))) ∨
    (9 = 9 ∧ (LiteralShare_FullAudit_052 d L))))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 054_before_LiteralShare_FullAudit_054
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/054_before_LiteralShare_FullAudit_054.txt" "054_before_LiteralShare_FullAudit_054\n"
-- HIGH100_LOCALIZATION_MARKER_END 054_before_LiteralShare_FullAudit_054
private abbrev LiteralShare_FullAudit_054 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 5 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
  ((T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 2 ∧ (Q (columnSum d L) L 30) = 6 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
  ((T (columnSum d L) L 30) = 11 ∧ (R (columnSum d L) L 30) = 3 ∧ (Q (columnSum d L) L 30) = 7 ∧ (carry (columnSum d L) (L - 31)) = 0 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
  ((T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 9 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0) ∨
  ((T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 4 ∧ (Q (columnSum d L) L 30) = 10 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 0 ∧ (carry (R (columnSum d L) L) (L - 31)) = 1) ∨
  ((T (columnSum d L) L 30) = 12 ∧ (R (columnSum d L) L 30) = 5 ∧ (Q (columnSum d L) L 30) = 11 ∧ (carry (columnSum d L) (L - 31)) = 1 ∧ (carry (T (columnSum d L) L) (L - 31)) = 1 ∧ (carry (R (columnSum d L) L) (L - 31)) = 0)) ∧
    carry (columnSum d L) 31 = 0 ∧ carry (T (columnSum d L) L) 31 = 1 ∧ carry (R (columnSum d L) L) 31 = 0 ∧
    ((columnSum a V) 31 = 9 → (columnSum d L) 31 ≤ 1 ∧ T (columnSum d L) L 30 = 11 ∧ R (columnSum d L) L 30 = 2 ∧ Q (columnSum d L) L 30 = 5 ∧
      carry (columnSum d L) (L - 31) = 0 ∧ carry (T (columnSum d L) L) (L - 31) = 0 ∧ carry (R (columnSum d L) L) (L - 31) = 0) ∧
    (9 ≤ Q (columnSum d L) L 30 → (columnSum d L) 31 = 9 ∧ (columnSum a V) 31 = 18 ∧ (columnSum p W) 31 = 8 ∧
      ((columnSum a V) 31 = 9 + 9 * carry (columnSum a V) (V - 31) ∧
  carry (columnSum a V) (31 + 1) = carry (columnSum a V) (V - 31)) ∧ carry (columnSum p W) 32 = 0 ∧ carry (columnSum d L) (L - 32) = 1 ∧
      (((Q (columnSum d L) L 30) = 9 ∧ (T (columnSum d L) L 31) = 9 ∧ (R (columnSum d L) L 31) = 9 ∧ (Q (columnSum d L) L 31) = 18 ∧ (carry (columnSum d L) (L - 32)) = 1 ∧ (carry (T (columnSum d L) L) (L - 32)) = 0 ∧ (carry (R (columnSum d L) L) (L - 32)) = 0) ∨
  ((Q (columnSum d L) L 30) = 10 ∧ (T (columnSum d L) L 31) = 9 ∧ (R (columnSum d L) L 31) = 9 ∧ (Q (columnSum d L) L 31) = 9 ∧ (carry (columnSum d L) (L - 32)) = 1 ∧ (carry (T (columnSum d L) L) (L - 32)) = 0 ∧ (carry (R (columnSum d L) L) (L - 32)) = 1) ∨
  ((Q (columnSum d L) L 30) = 11 ∧ (T (columnSum d L) L 31) = 9 ∧ (R (columnSum d L) L 31) = 0 ∧ ((Q (columnSum d L) L 31) = 0 ∨ (Q (columnSum d L) L 31) = 1) ∧ (carry (columnSum d L) (L - 32)) = 1 ∧ (carry (T (columnSum d L) L) (L - 32)) = 1 ∧ (carry (R (columnSum d L) L) (L - 32)) = (Q (columnSum d L) L 31))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 055_before_LiteralShare_FullAudit_055
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/055_before_LiteralShare_FullAudit_055.txt" "055_before_LiteralShare_FullAudit_055\n"
-- HIGH100_LOCALIZATION_MARKER_END 055_before_LiteralShare_FullAudit_055
private abbrev LiteralShare_FullAudit_055 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((columnSum p W) (31 + 1) = 8 ∧ (columnSum d L) (31 + 1) = 16 ∧ ((columnSum a V) (31 + 1) = 9 ∧ carry (columnSum a V) ((31 + 1) + 1) = 1 ∧ carry (columnSum a V) (V - (31 + 1)) = 0) ∧
    carry (columnSum p W) (W - (31 + 1)) = 0 ∧ carry (columnSum p W) (31 + 2) = 0) ∨
  ((columnSum p W) (31 + 1) = 9 ∧ ((columnSum d L) (31 + 1) = 17 ∨ (columnSum d L) (31 + 1) = 18) ∧
    ((columnSum a V) (31 + 1) = 0 + 9 * carry (columnSum a V) (V - (31 + 1)) ∧
  carry (columnSum a V) ((31 + 1) + 1) = carry (columnSum a V) (V - (31 + 1))) ∧ carry (columnSum p W) (31 + 2) = 0 ∧ 31 + 2 < V ∧ 31 + 4 < L) ∨
  (10 ≤ (columnSum p W) (31 + 1) ∧ (columnSum p W) (31 + 1) = (columnSum d L) (31 + 1) + 1 ∧
    ((columnSum a V) (31 + 1) = ((columnSum d L) (31 + 1) - 8) + 9 * carry (columnSum a V) (V - (31 + 1)) ∧
  carry (columnSum a V) ((31 + 1) + 1) = carry (columnSum a V) (V - (31 + 1))) ∧ carry (columnSum p W) (W - (31 + 1)) = 1 ∧
    carry (columnSum p W) (31 + 2) = 1 ∧ 31 + 2 < V ∧ 31 + 4 < L)) ∧ (((Q (columnSum d L) L 30) = 9 ∧ (Q (columnSum d L) L 31) = 18 ∧ (((columnSum d L) 32) = 9 ∨ ((columnSum d L) 32) = 10 ∨ ((columnSum d L) 32) = 11 ∨ ((columnSum d L) 32) = 12 ∨ ((columnSum d L) 32) = 14)) ∨
  ((Q (columnSum d L) L 30) = 10 ∧ (Q (columnSum d L) L 31) = 9 ∧ (((columnSum d L) 32) = 9 ∨ ((columnSum d L) 32) = 12 ∨ ((columnSum d L) 32) = 13 ∨ ((columnSum d L) 32) = 14)) ∨
  ((Q (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 31) = 0 ∧ (((columnSum d L) 32) = 9 ∨ ((columnSum d L) 32) = 14 ∨ ((columnSum d L) 32) = 15 ∨ ((columnSum d L) 32) = 16 ∨ ((columnSum d L) 32) = 17)) ∨
  ((Q (columnSum d L) L 30) = 11 ∧ (Q (columnSum d L) L 31) = 1 ∧ (((columnSum d L) 32) = 17 ∨ ((columnSum d L) 32) = 18))) ∧
    ((Q (columnSum d L) L 30 = 9 ∨ Q (columnSum d L) L 30 = 10) →
      (columnSum p W) 32 = (columnSum d L) 32 + 1 ∧ ((columnSum a V) 32 = ((columnSum d L) 32 - 8) + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)) ∧
      carry (columnSum p W) (W - 32) = 1 ∧ carry (columnSum p W) 33 = 1 ∧ 34 ≤ V ∧ 36 ≤ L) ∧
    ((columnSum p W) 32 = 8 → Q (columnSum d L) L 30 = 11 ∧ Q (columnSum d L) L 31 = 0)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 056_before_LiteralShare_FullAudit_056
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/056_before_LiteralShare_FullAudit_056.txt" "056_before_LiteralShare_FullAudit_056\n"
-- HIGH100_LOCALIZATION_MARKER_END 056_before_LiteralShare_FullAudit_056
private abbrev LiteralShare_FullAudit_056 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((((LiteralShare_FullAudit_053 d L a p V W) ∧
    ((columnSum p W) 30 = 10 →
    9 ≤ (columnSum a V) 31 ∧ (columnSum p W) 31 ≤ 9 ∧ (columnSum d L) 31 ≤ 9 ∧
    (((columnSum a V) 31 = 9 ∧ (columnSum p W) 31 = 9 ∧ (columnSum d L) 31 ≤ 1 ∧
      carry (columnSum a V) (V - 32) = 1 ∧ carry (columnSum a V) 32 = 0 ∧
      carry (columnSum p W) (W - 31) = (columnSum d L) 31 ∧ carry (columnSum p W) 32 = 1 ∧
      34 ≤ V ∧ 36 ≤ L) ∨
     (10 ≤ (columnSum a V) 31 ∧ (columnSum p W) 31 + 10 = (columnSum a V) 31 ∧
      (columnSum d L) 31 + 9 = (columnSum a V) 31 ∧ carry (columnSum p W) (W - 31) = 0 ∧
      ((columnSum a V) 31 = ((columnSum a V) 31 - 9) + 9 * carry (columnSum a V) (V - 31) ∧ carry (columnSum a V) (31 + 1) = carry (columnSum a V) (V - 31)) ∧ carry (columnSum p W) 32 = 0 ∧
      32 < V ∧ 34 < L)))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 29 = 14 ∧ (columnSum d L) 30 = 5 ∧
    (LiteralShare_FullAudit_054 d L a p V W))) ∧
    ((columnSum p W) 30 = 10 → 9 ≤ Q (columnSum d L) L 30 →
    8 ≤ (columnSum p W) 32 ∧ (columnSum p W) 32 ≤ 18 ∧ 9 ≤ (columnSum d L) 32 ∧ (columnSum d L) 32 ≤ 18 ∧
    carry (columnSum d L) 32 = 0 ∧ carry (T (columnSum d L) L) 32 = 1 ∧ carry (R (columnSum d L) L) 32 = 0 ∧
    (LiteralShare_FullAudit_055 d L a p V W))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 9 →
    Q (columnSum d L) L 32 ≠ 4 ∧ Q (columnSum d L) L 32 ≠ 13 ∧ Q (columnSum d L) L 32 ≠ 18 ∧
    (((columnSum d L) 32 = 10 ∧ (columnSum p W) 32 = 11 ∧ ((columnSum a V) 32 = 2 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32))) ∨
     ((columnSum d L) 32 = 11 ∧ (columnSum p W) 32 = 12 ∧ ((columnSum a V) 32 = 3 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)))))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 →
    Q (columnSum d L) L 31 = 0 ∧ (columnSum d L) 32 ≠ 17 ∧ (columnSum d L) 32 ≠ 18 ∧
    Q (columnSum d L) L 32 ≠ 3 ∧ Q (columnSum d L) L 32 ≠ 8 ∧ Q (columnSum d L) L 32 ≠ 9 ∧
    Q (columnSum d L) L 32 ≠ 12 ∧ Q (columnSum d L) L 32 ≠ 17 ∧ Q (columnSum d L) L 32 ≠ 18 ∧
    (((columnSum d L) 32 = 9 ∧ (columnSum p W) 32 = 10 ∧ ((columnSum a V) 32 = 1 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) 33 = 1) ∨
     ((columnSum d L) 32 = 14 ∧ (columnSum p W) 32 = 15 ∧ ((columnSum a V) 32 = 6 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) 33 = 1) ∨
     ((columnSum d L) 32 = 15 ∧ (columnSum p W) 32 = 16 ∧ ((columnSum a V) 32 = 7 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) 33 = 1) ∨
     ((columnSum d L) 32 = 16 ∧ (columnSum p W) 32 = 8 ∧ ((columnSum a V) 32 = 9 ∧ carry (columnSum a V) (32 + 1) = 1 ∧ carry (columnSum a V) (V - 32) = 0) ∧
       carry (columnSum p W) (W - 32) = 0 ∧ carry (columnSum p W) 33 = 0) ∨
     ((columnSum d L) 32 = 16 ∧ (columnSum p W) 32 = 17 ∧ ((columnSum a V) 32 = 8 + 9 * carry (columnSum a V) (V - 32) ∧
  carry (columnSum a V) (32 + 1) = carry (columnSum a V) (V - 32)) ∧ carry (columnSum p W) 33 = 1))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 057_before_LiteralShare_FullAudit_057
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/057_before_LiteralShare_FullAudit_057.txt" "057_before_LiteralShare_FullAudit_057\n"
-- HIGH100_LOCALIZATION_MARKER_END 057_before_LiteralShare_FullAudit_057
private abbrev LiteralShare_FullAudit_057 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((columnSum d L) 32 = 9 → (columnSum d L) 33 = 9 ∧ T (columnSum d L) L 33 = 9 ∧ R (columnSum d L) L 33 = 0 ∧
      (Q (columnSum d L) L 33 = 0 ∨ Q (columnSum d L) L 33 = 1) ∧ (columnSum p W) 33 = 8 ∧ ((columnSum a V) 33 = 7 + 9 * carry (columnSum a V) (V - 33) ∧
  carry (columnSum a V) (33 + 1) = carry (columnSum a V) (V - 33)) ∧ carry (columnSum p W) 34 = 0 ∧
      carry (columnSum d L) (L - 34) = 1 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = Q (columnSum d L) L 33) ∧
    ((columnSum d L) 32 = 14 → Q (columnSum d L) L 32 = 0 ∧ (columnSum d L) 33 = 14 ∧ (columnSum p W) 33 = 8 ∧ ((columnSum a V) 33 = 2 + 9 * carry (columnSum a V) (V - 33) ∧
  carry (columnSum a V) (33 + 1) = carry (columnSum a V) (V - 33)) ∧ carry (columnSum p W) 34 = 0 ∧
      Q (columnSum d L) L 33 ≠ 3 ∧
      ((T (columnSum d L) L 33 = 9 ∧ R (columnSum d L) L 33 = 0 ∧ (Q (columnSum d L) L 33 = 0 ∨ Q (columnSum d L) L 33 = 1) ∧
        carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) = Q (columnSum d L) L 33) ∨
       (T (columnSum d L) L 33 = 10 ∧ R (columnSum d L) L 33 = 1 ∧ Q (columnSum d L) L 33 = 2 ∧
        carry (columnSum d L) (L - 34) = 1 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧ carry (R (columnSum d L) L) (L - 34) = 0) ∨
       (T (columnSum d L) L 33 = 10 ∧ R (columnSum d L) L 33 = 2 ∧ (Q (columnSum d L) L 33 = 4 ∨ Q (columnSum d L) L 33 = 5) ∧
        carry (columnSum d L) (L - 34) = 1 ∧ carry (T (columnSum d L) L) (L - 34) = 1 ∧ carry (R (columnSum d L) L) (L - 34) + 4 = Q (columnSum d L) L 33))) ∧
    ((columnSum d L) 32 = 16 → (columnSum d L) 33 = 9 ∧ T (columnSum d L) L 33 = 9 ∧ R (columnSum d L) L 33 = 9 ∧ (columnSum p W) 33 = 10 ∧ carry (columnSum p W) 34 = 1 ∧
      carry (columnSum d L) (L - 34) = 0 ∧ carry (T (columnSum d L) L) (L - 34) = 0 ∧
      carry (R (columnSum d L) L) (L - 34) = Q (columnSum d L) L 32 - 10 ∧
      (Q (columnSum d L) L 32 = 10 → Q (columnSum d L) L 33 = 18) ∧ (Q (columnSum d L) L 32 = 11 → Q (columnSum d L) L 33 = 9) ∧
      ((columnSum p W) 32 = 17 → 33 < V ∧ ((columnSum a V) 33 = 2 + 9 * carry (columnSum a V) (V - 33) ∧
  carry (columnSum a V) (33 + 1) = carry (columnSum a V) (V - 33))) ∧
      ((columnSum p W) 32 = 8 → ((33 < V ∧ ((columnSum a V) 33 = 0 + 9 * carry (columnSum a V) (V - 33) ∧
  carry (columnSum a V) (33 + 1) = carry (columnSum a V) (V - 33))) ∨ 33 = V)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 058_before_LiteralShare_FullAudit_058
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/058_before_LiteralShare_FullAudit_058.txt" "058_before_LiteralShare_FullAudit_058\n"
-- HIGH100_LOCALIZATION_MARKER_END 058_before_LiteralShare_FullAudit_058
private abbrev LiteralShare_FullAudit_058 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((LiteralShare_FullAudit_056 d L a p V W) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 →
    nextColumns (Q (columnSum d L) L) L 32 ≤ 2 ∧
    carry (nextColumns (Q (columnSum d L) L) L) 32 = 0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 32 = 0 ∧
    carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 32) = 0 ∧
    carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 32) = 0 ∧
    (Q (columnSum d L) L 32 = 0 ∨ Q (columnSum d L) L 32 = 1 ∨ Q (columnSum d L) L 32 = 2 ∨ Q (columnSum d L) L 32 = 10 ∨ Q (columnSum d L) L 32 = 11) ∧
    (((((columnSum d L) 32) = 9 ∨ ((columnSum d L) 32) = 14) ∧ (T (columnSum d L) L 32) = 9 ∧ (R (columnSum d L) L 32) = 0 ∧ ((Q (columnSum d L) L 32) = 0 ∨ (Q (columnSum d L) L 32) = 1) ∧ (carry (columnSum d L) (L - 33)) = 1 ∧ (carry (T (columnSum d L) L) (L - 33)) = 1 ∧ (carry (R (columnSum d L) L) (L - 33)) = (Q (columnSum d L) L 32)) ∨
  (((columnSum d L) 32) = 15 ∧ (T (columnSum d L) L 32) = 10 ∧ (R (columnSum d L) L 32) = 1 ∧ (Q (columnSum d L) L 32) = 2 ∧ (carry (columnSum d L) (L - 33)) = 0 ∧ (carry (T (columnSum d L) L) (L - 33)) = 0 ∧ (carry (R (columnSum d L) L) (L - 33)) = 0) ∨
  (((columnSum d L) 32) = 16 ∧ (T (columnSum d L) L 32) = 12 ∧ (R (columnSum d L) L 32) = 5 ∧ ((Q (columnSum d L) L 32) = 10 ∨ (Q (columnSum d L) L 32) = 11) ∧ (carry (columnSum d L) (L - 33)) = 0 ∧ (carry (T (columnSum d L) L) (L - 33)) = 0 ∧ (carry (R (columnSum d L) L) (L - 33)) = (Q (columnSum d L) L 32) - 10)))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 →
    (columnSum d L) 32 ≠ 15 ∧ Q (columnSum d L) L 32 ≠ 2 ∧ ((columnSum d L) 32 = 9 → Q (columnSum d L) L 32 = 0) ∧
    (((columnSum d L) 32 = 9 ∧ Q (columnSum d L) L 32 = 0) ∨
     ((columnSum d L) 32 = 14 ∧ (Q (columnSum d L) L 32 = 0 ∨ Q (columnSum d L) L 32 = 1)) ∨
     ((columnSum d L) 32 = 16 ∧ (Q (columnSum d L) L 32 = 10 ∨ Q (columnSum d L) L 32 = 11))))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 →
    Q (columnSum d L) L 32 ≠ 1 ∧
    (LiteralShare_FullAudit_057 d L a p V W)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 059_before_LiteralShare_FullAudit_059
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/059_before_LiteralShare_FullAudit_059.txt" "059_before_LiteralShare_FullAudit_059\n"
-- HIGH100_LOCALIZATION_MARKER_END 059_before_LiteralShare_FullAudit_059
private abbrev LiteralShare_FullAudit_059 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(((LiteralShare_FullAudit_058 d L a p V W) ∧
    (((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 →
  ((columnSum d L) 32 = 9 → Q (columnSum d L) L 33 = 1 →
    34 < V ∧ ((columnSum d L) 34 = 17 ∨ (columnSum d L) 34 = 18) ∧ (columnSum p W) 34 = 9 ∧ ((columnSum a V) 34 = 2 + 9 * carry (columnSum a V) (V - 34) ∧
  carry (columnSum a V) (34 + 1) = carry (columnSum a V) (V - 34)) ∧ carry (columnSum p W) 35 = 0) ∧
  ((columnSum d L) 32 = 14 → Q (columnSum d L) L 33 ≠ 1 ∧
    (Q (columnSum d L) L 33 = 0 →
      (columnSum d L) 34 = 9 ∧ T (columnSum d L) L 34 = 9 ∧ R (columnSum d L) L 34 = 0 ∧ (Q (columnSum d L) L 34 = 0 ∨ Q (columnSum d L) L 34 = 1) ∧
      carry (columnSum d L) (L - 35) = 0 ∧ carry (T (columnSum d L) L) (L - 35) = 1 ∧
      carry (R (columnSum d L) L) (L - 35) = Q (columnSum d L) L 34 ∧
      (((columnSum p W) 34 = 1 ∧ ((columnSum a V) 34 = 9 ∧ carry (columnSum a V) (34 + 1) = 1 ∧ carry (columnSum a V) (V - 34) = 0) ∧ carry (columnSum p W) 35 = 0) ∨
       ((columnSum p W) 34 = 10 ∧ ((columnSum a V) 34 = 8 + 9 * carry (columnSum a V) (V - 34) ∧
  carry (columnSum a V) (34 + 1) = carry (columnSum a V) (V - 34)) ∧ carry (columnSum p W) 35 = 1)))) ∧
  ((columnSum d L) 32 = 16 → (columnSum d L) 34 ≤ 9 ∧
    (33 = V → (columnSum d L) 34 = 1) ∧
    (Q (columnSum d L) L 32 = 10 → (columnSum d L) 34 = 0 ∨ (columnSum d L) 34 = 1) ∧
    (Q (columnSum d L) L 32 = 11 → (columnSum d L) 34 = 1 ∨ (columnSum d L) 34 = 2 ∨ (columnSum d L) 34 = 3 ∨ (columnSum d L) 34 = 4 ∨ (columnSum d L) 34 = 9))))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 → (columnSum d L) 32 = 16 → Q (columnSum d L) L 32 = 10 →
  Q (columnSum d L) L 33 = 18 ∧
  Q (columnSum d L) L 34 ≠ 4 ∧ Q (columnSum d L) L 34 ≠ 8 ∧ Q (columnSum d L) L 34 ≠ 12 ∧
  Q (columnSum d L) L 34 ≠ 13 ∧ Q (columnSum d L) L 34 ≠ 17 ∧ Q (columnSum d L) L 34 ≠ 18 ∧
  ((((columnSum d L) 34 = 0 ∧ T (columnSum d L) L 34 = 2 ∧ R (columnSum d L) L 34 = 5 ∧ Q (columnSum d L) L 34 = 10 ∧
      carry (columnSum d L) (L - 35) = 1 ∧ carry (T (columnSum d L) L) (L - 35) = 0 ∧ carry (R (columnSum d L) L) (L - 35) = 0) ∨
    ((columnSum d L) 34 = 0 ∧ T (columnSum d L) L 34 = 2 ∧ R (columnSum d L) L 34 = 5 ∧ Q (columnSum d L) L 34 = 11 ∧
      carry (columnSum d L) (L - 35) = 1 ∧ carry (T (columnSum d L) L) (L - 35) = 0 ∧ carry (R (columnSum d L) L) (L - 35) = 1) ∨
    ((columnSum d L) 34 = 1 ∧ T (columnSum d L) L 34 = 3 ∧ R (columnSum d L) L 34 = 7 ∧ Q (columnSum d L) L 34 = 14 ∧
      carry (columnSum d L) (L - 35) = 0 ∧ carry (T (columnSum d L) L) (L - 35) = 0 ∧ carry (R (columnSum d L) L) (L - 35) = 0) ∨
    ((columnSum d L) 34 = 1 ∧ T (columnSum d L) L 34 = 3 ∧ R (columnSum d L) L 34 = 7 ∧ Q (columnSum d L) L 34 = 15 ∧
      carry (columnSum d L) (L - 35) = 0 ∧ carry (T (columnSum d L) L) (L - 35) = 0 ∧ carry (R (columnSum d L) L) (L - 35) = 1) ∨
    ((columnSum d L) 34 = 1 ∧ T (columnSum d L) L 34 = 3 ∧ R (columnSum d L) L 34 = 8 ∧ Q (columnSum d L) L 34 = 16 ∧
      carry (columnSum d L) (L - 35) = 0 ∧ carry (T (columnSum d L) L) (L - 35) = 1 ∧ carry (R (columnSum d L) L) (L - 35) = 0)) ∧
   ((columnSum d L) 34 = 0 → 35 < V ∧ (columnSum p W) 34 = 9 ∧ carry (columnSum p W) 35 = 1 ∧
     carry (columnSum p W) (W - 34) = 0 ∧ carry (columnSum p W) (W - 35) = 0 ∧
     (((columnSum a V) 34 = 7 + 9 * carry (columnSum a V) (V - 34) ∧
  carry (columnSum a V) (34 + 1) = carry (columnSum a V) (V - 34)) ∨ ((columnSum a V) 34 = 9 + 9 * carry (columnSum a V) (V - 34) ∧
  carry (columnSum a V) (34 + 1) = carry (columnSum a V) (V - 34)))))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 060_before_LiteralShare_FullAudit_060
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/060_before_LiteralShare_FullAudit_060.txt" "060_before_LiteralShare_FullAudit_060\n"
-- HIGH100_LOCALIZATION_MARKER_END 060_before_LiteralShare_FullAudit_060
private abbrev LiteralShare_FullAudit_060 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(37 < V ∧ ∃ base, base ≤ 2 ∧ (columnSum p W) 36 = base + 2 ∧ ((columnSum a V) 36 = base + 9 * carry (columnSum a V) (V - 36) ∧
  carry (columnSum a V) (36 + 1) = carry (columnSum a V) (V - 36)) ∧
    (base ≤ (columnSum p W) (36 + 1) + 1 ∧ (columnSum p W) (36 + 1) ≤ base + 10 ∧
    base + 2 ≤ (columnSum d L) (36 + 1) ∧ (columnSum d L) (36 + 1) ≤ base + 12 ∧
    ((base ≤ (columnSum p W) (36 + 1) ∧ (columnSum p W) (36 + 1) ≤ base + 9 ∧
      ((columnSum a V) (36 + 1) = ((columnSum p W) (36 + 1) - base) + 9 * carry (columnSum a V) (V - (36 + 1)) ∧
  carry (columnSum a V) ((36 + 1) + 1) = carry (columnSum a V) (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L ∧
      (((columnSum p W) (36 + 1) ≤ 8 ∧ (columnSum d L) (36 + 1) = (columnSum p W) (36 + 1) + base + 2 ∧ carry (columnSum p W) (W - (36 + 1)) = 0) ∨
       ((columnSum p W) (36 + 1) = 9 ∧ (columnSum d L) (36 + 1) = base + 11 + carry (columnSum p W) (W - (36 + 1))) ∨
       (10 ≤ (columnSum p W) (36 + 1) ∧ (columnSum d L) (36 + 1) + 7 = (columnSum p W) (36 + 1) + base ∧ carry (columnSum p W) (W - (36 + 1)) = 1))) ∨
     (0 < base ∧ (columnSum p W) (36 + 1) + 1 = base ∧ (columnSum d L) (36 + 1) = 2 * base + 1 ∧
      ((columnSum a V) (36 + 1) = 9 ∧ carry (columnSum a V) ((36 + 1) + 1) = 1 ∧ carry (columnSum a V) (V - (36 + 1)) = 0) ∧ carry (columnSum p W) (W - (36 + 1)) = 0) ∨
     ((columnSum p W) (36 + 1) = base + 10 ∧ (columnSum d L) (36 + 1) = 2 * base + 3 ∧
      ((columnSum a V) (36 + 1) = 9 ∧ carry (columnSum a V) ((36 + 1) + 1) = 0 ∧ carry (columnSum a V) (V - (36 + 1)) = 1) ∧ carry (columnSum p W) (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (Q (columnSum d L) L 35 = 16 ∧ (columnSum d L) 36 = 11 ∧ (columnSum p W) 36 = 1 ∧ ((columnSum a V) 36 = 9 ∧ carry (columnSum a V) (36 + 1) = 1 ∧ carry (columnSum a V) (V - 36) = 0) ∧
    (((36 + 1 = V ∧ (columnSum p W) (36 + 1) = 10 ∧ (columnSum d L) (36 + 1) = 2 ∧
      carry (columnSum p W) (W - (36 + 1)) = 1 ∧ carry (columnSum p W) (36 + 2) = 1) ∨
     (36 + 1 < V ∧ ∃ base, base ≤ 8 ∧ ((columnSum a V) (36 + 1) = base + 9 * carry (columnSum a V) (V - (36 + 1)) ∧
  carry (columnSum a V) ((36 + 1) + 1) = carry (columnSum a V) (V - (36 + 1))) ∧
      (columnSum p W) (36 + 1) = base + 10 ∧ (columnSum d L) (36 + 1) = base + 2 ∧
      carry (columnSum p W) (W - (36 + 1)) = 1 ∧ carry (columnSum p W) (36 + 2) = 1 ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (36 + 1 < V ∧ ((columnSum a V) (36 + 1) = 9 ∧ carry (columnSum a V) ((36 + 1) + 1) = 1 ∧ carry (columnSum a V) (V - (36 + 1)) = 0) ∧ (columnSum p W) (36 + 1) = 9 ∧
      ((columnSum d L) (36 + 1) = 10 ∨ (columnSum d L) (36 + 1) = 11) ∧
      carry (columnSum p W) (36 + 2) = 0 ∧ carry (columnSum a V) (V - (36 + 2)) = 0))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 061_before_LiteralShare_FullAudit_061
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/061_before_LiteralShare_FullAudit_061.txt" "061_before_LiteralShare_FullAudit_061\n"
-- HIGH100_LOCALIZATION_MARKER_END 061_before_LiteralShare_FullAudit_061
private abbrev LiteralShare_FullAudit_061 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((((LiteralShare_FullAudit_059 d L a p V W) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 → (columnSum d L) 32 = 16 → Q (columnSum d L) L 32 = 10 →
  Q (columnSum d L) L 34 ≠ 10 ∧
  (Q (columnSum d L) L 34 = 11 ∨ Q (columnSum d L) L 34 = 14 ∨ Q (columnSum d L) L 34 = 15 ∨ Q (columnSum d L) L 34 = 16) ∧
  ((columnSum d L) 34 = 0 → Q (columnSum d L) L 34 = 11 ∧ 36 < V ∧
    (columnSum p W) 35 = 9 ∧ (columnSum d L) 35 = 9 ∧ T (columnSum d L) L 35 = 9 ∧ R (columnSum d L) L 35 = 18 ∧
    (Q (columnSum d L) L 35 = 16 ∨ Q (columnSum d L) L 35 = 17) ∧
    carry (columnSum d L) 35 = 0 ∧ carry (T (columnSum d L) L) 35 = 0 ∧ carry (R (columnSum d L) L) 35 = 0 ∧
    carry (columnSum p W) 36 = 1 ∧ carry (columnSum p W) (W - 36) = 0 ∧
    carry (columnSum d L) (L - 36) = 1 ∧ carry (T (columnSum d L) L) (L - 36) = 0 ∧
    carry (R (columnSum d L) L) (L - 35) = 1 ∧
    (((columnSum a V) 35 = 2 + 9 * carry (columnSum a V) (V - 35) ∧
  carry (columnSum a V) (35 + 1) = carry (columnSum a V) (V - 35)) ∨ ((columnSum a V) 35 = 0 + 9 * carry (columnSum a V) (V - 35) ∧
  carry (columnSum a V) (35 + 1) = carry (columnSum a V) (V - 35)))))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 → (columnSum d L) 32 = 16 → Q (columnSum d L) L 32 = 10 → (columnSum d L) 34 = 0 →
  (columnSum d L) 36 ≠ 9 ∧ 10 ≤ (columnSum d L) 36 ∧ (columnSum d L) 36 ≤ 14 ∧ (columnSum p W) 36 + 10 = (columnSum d L) 36 ∧ (columnSum p W) 36 ≤ 4 ∧ carry (columnSum p W) 37 = 0 ∧
  (Q (columnSum d L) L 35 = 16 → (columnSum d L) 36 ≤ 12) ∧ (Q (columnSum d L) L 35 = 17 → 12 ≤ (columnSum d L) 36) ∧
  ((37 < V ∧ ∃ base, base ≤ 4 ∧ ((columnSum a V) 36 = base + 9 * carry (columnSum a V) (V - 36) ∧
  carry (columnSum a V) (36 + 1) = carry (columnSum a V) (V - 36)) ∧ ((columnSum p W) 36 = base ∨ (columnSum p W) 36 = base + 2)) ∨
    (Q (columnSum d L) L 35 = 16 ∧ (columnSum d L) 36 = 11 ∧ (columnSum p W) 36 = 1 ∧ ((columnSum a V) 36 = 9 ∧ carry (columnSum a V) (36 + 1) = 1 ∧ carry (columnSum a V) (V - 36) = 0))))) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 → (columnSum d L) 32 = 16 → Q (columnSum d L) L 32 = 10 → (columnSum d L) 34 = 0 →
    ((37 < V ∧ ((columnSum a V) 36 = ((columnSum p W) 36) + 9 * carry (columnSum a V) (V - 36) ∧
  carry (columnSum a V) (36 + 1) = carry (columnSum a V) (V - 36)) ∧
    ((columnSum p W) 36 ≤ (columnSum p W) (36 + 1) + 1 ∧ (columnSum p W) (36 + 1) ≤ (columnSum p W) 36 + 10 ∧
    (columnSum p W) 36 ≤ (columnSum d L) (36 + 1) ∧ (columnSum d L) (36 + 1) ≤ (columnSum p W) 36 + 10 ∧
    (((columnSum p W) 36 ≤ (columnSum p W) (36 + 1) ∧ (columnSum p W) (36 + 1) ≤ (columnSum p W) 36 + 9 ∧
      ((columnSum a V) (36 + 1) = ((columnSum p W) (36 + 1) - (columnSum p W) 36) + 9 * carry (columnSum a V) (V - (36 + 1)) ∧
  carry (columnSum a V) ((36 + 1) + 1) = carry (columnSum a V) (V - (36 + 1))) ∧ 36 + 2 < V ∧ 36 + 4 < L) ∨
     (0 < (columnSum p W) 36 ∧ (columnSum p W) (36 + 1) + 1 = (columnSum p W) 36 ∧ (columnSum d L) (36 + 1) + 1 = 2 * (columnSum p W) 36 ∧
      (columnSum a V) (36 + 1) = 9 ∧ carry (columnSum a V) (V - 36) = 1 ∧ carry (columnSum a V) (V - (36 + 1)) = 0 ∧
      carry (columnSum a V) (V - (36 + 2)) = 0 ∧ carry (columnSum a V) (36 + 2) = 1 ∧
      carry (columnSum p W) (W - (36 + 1)) = 0) ∨
     ((columnSum p W) (36 + 1) = (columnSum p W) 36 + 10 ∧ (columnSum d L) (36 + 1) = 2 * (columnSum p W) 36 + 1 ∧
      (columnSum a V) (36 + 1) = 9 ∧ carry (columnSum a V) (V - 36) = 0 ∧ carry (columnSum a V) (V - (36 + 1)) = 1 ∧
      carry (columnSum a V) (V - (36 + 2)) = 1 ∧ carry (columnSum a V) (36 + 2) = 0 ∧
      carry (columnSum p W) (W - (36 + 1)) = 1 ∧ 36 + 4 ≤ V ∧ 36 + 6 ≤ L)))) ∨
    (LiteralShare_FullAudit_060 d L a p V W))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 062_before_LiteralShare_FullAudit_062
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/062_before_LiteralShare_FullAudit_062.txt" "062_before_LiteralShare_FullAudit_062\n"
-- HIGH100_LOCALIZATION_MARKER_END 062_before_LiteralShare_FullAudit_062
private abbrev LiteralShare_FullAudit_062 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
((columnSum d L 29 = 9 →
            ((LiteralShare_FullAudit_043 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 → (columnSum d L) 37 = 4 →
      (LiteralShare_FullAudit_044 d L) ∧
      ((columnSum d L) 39 = 9 ∨ (columnSum d L) 39 = 10 ∨ (columnSum d L) 39 = 11 ∨ (columnSum d L) 39 = 12 ∨ (columnSum d L) 39 = 14) ∧
      ((columnSum p W) 39 = 9 ∨ (columnSum p W) 39 = 0 ∨ (columnSum p W) 39 = 1 ∨ (columnSum p W) 39 = 2 ∨ (columnSum p W) 39 = 4) ∧
      carry (columnSum d L) 39 = 0 ∧ carry (T (columnSum d L) L) 39 = 1 ∧ carry (R (columnSum d L) L) 39 = 1 ∧
      ((columnSum d L) 39 = 9 → (columnSum a V) 39 = 9 ∧ (columnSum p W) 39 = 9 ∧ carry (columnSum a V) 40 = 0 ∧
        carry (columnSum a V) (V - 40) = 1 ∧ carry (columnSum p W) 40 = 1 ∧ carry (columnSum p W) (W - 40) = 0) ∧
      ((columnSum d L) 39 ≠ 9 → (columnSum a V) 39 = (columnSum d L) 39 ∧ (columnSum p W) 39 + 10 = (columnSum d L) 39 ∧
        ((columnSum a V) 39 = ((columnSum d L) 39 - 9) + 9 * carry (columnSum a V) (V - 39) ∧ carry (columnSum a V) 40 = carry (columnSum a V) (V - 39)) ∧ carry (columnSum p W) 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q (columnSum d L) L) L) 39 = 1 ∧
      (Q (columnSum d L) L 39 = 9 → carry (Q (columnSum d L) L) (L - 39) = 1 ∧
        nextColumns (Q (columnSum d L) L) L 39 = 9 ∧
        (carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 40) = 1 →
          (Q (columnSum d L) L 39 = 9 ∧ carry (Q (columnSum d L) L) 39 = 0 ∧ carry (Q (columnSum d L) L) (L - 39) = 1 ∧
            nextColumns (Q (columnSum d L) L) L 39 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 39 = 1 ∧
            carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 39 = 0)))))) ∧
           (columnSum d L 29 = 14 →
            ((LiteralShare_FullAudit_061 d L a p V W) ∧
    ((columnSum p W) 30 = 10 → Q (columnSum d L) L 30 = 11 → (columnSum d L) 32 = 16 → Q (columnSum d L) L 32 = 10 → (columnSum d L) 34 = 0 →
  37 < V ∧
  (Q (columnSum d L) L 35 = 16 → (columnSum d L) 36 = 11 → (columnSum d L) 37 ≠ 2) ∧
  (((columnSum a V) 36 = 9 ∧ carry (columnSum a V) (36 + 1) = 1 ∧ carry (columnSum a V) (V - 36) = 0) →
    ((∃ base, 1 ≤ base ∧ base ≤ 8 ∧ ((columnSum a V) 37 = base + 9 * carry (columnSum a V) (V - 37) ∧
  carry (columnSum a V) (37 + 1) = carry (columnSum a V) (V - 37)) ∧
      (columnSum p W) 37 = base + 10 ∧ (columnSum d L) 37 = base + 2 ∧
      carry (columnSum p W) (W - 37) = 1 ∧ carry (columnSum p W) 38 = 1 ∧ 38 < V ∧ 40 < L) ∨
     (((columnSum a V) 37 = 9 ∧ carry (columnSum a V) (37 + 1) = 1 ∧ carry (columnSum a V) (V - 37) = 0) ∧ (columnSum p W) 37 = 9 ∧ ((columnSum d L) 37 = 10 ∨ (columnSum d L) 37 = 11) ∧
      carry (columnSum p W) 38 = 0 ∧ carry (columnSum a V) (V - 38) = 0)))))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 063_before_LiteralShare_FullAudit_063
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/063_before_LiteralShare_FullAudit_063.txt" "063_before_LiteralShare_FullAudit_063\n"
-- HIGH100_LOCALIZATION_MARKER_END 063_before_LiteralShare_FullAudit_063
private abbrev LiteralShare_FullAudit_063 (d : Nat → Nat) (L : Nat) (p : Nat → Nat) (W : Nat) : Prop :=
(columnSum p W) 39 ≠ 0 ∧ Q (columnSum d L) L 39 ≠ 10 ∧
      ((columnSum d L) 39 = 9 ∨ (columnSum d L) 39 = 11 ∨ (columnSum d L) 39 = 12 ∨ (columnSum d L) 39 = 14) ∧
      ((columnSum p W) 39 = 9 ∨ (columnSum p W) 39 = 1 ∨ (columnSum p W) 39 = 2 ∨ (columnSum p W) 39 = 4) ∧
      (  (((columnSum d L) 39) = 9 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 5 ∧ (Q (columnSum d L) L 39) = 11 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 6 ∧ (Q (columnSum d L) L 39) = 14 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 1 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 3 ∧ (R (columnSum d L) L 39) = 7 ∧ (Q (columnSum d L) L 39) = 15 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 3 ∧ (R (columnSum d L) L 39) = 7 ∧ (Q (columnSum d L) L 39) = 16 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 12 ∧ (T (columnSum d L) L 39) = 4 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 14 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 064_before_LiteralShare_FullAudit_064
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/064_before_LiteralShare_FullAudit_064.txt" "064_before_LiteralShare_FullAudit_064\n"
-- HIGH100_LOCALIZATION_MARKER_END 064_before_LiteralShare_FullAudit_064
private abbrev LiteralShare_FullAudit_064 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
(
  (
    (LiteralShare_FullAudit_043 d L a p V W) ∧
    (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 → (columnSum d L) 37 = 4 →
      (LiteralShare_FullAudit_044 d L) ∧
      ((columnSum d L) 39 = 9 ∨ (columnSum d L) 39 = 10 ∨ (columnSum d L) 39 = 11 ∨ (columnSum d L) 39 = 12 ∨ (columnSum d L) 39 = 14) ∧
      ((columnSum p W) 39 = 9 ∨ (columnSum p W) 39 = 0 ∨ (columnSum p W) 39 = 1 ∨ (columnSum p W) 39 = 2 ∨ (columnSum p W) 39 = 4) ∧
      carry (columnSum d L) 39 = 0 ∧ carry (T (columnSum d L) L) 39 = 1 ∧ carry (R (columnSum d L) L) 39 = 1 ∧
      ((columnSum d L) 39 = 9 → (columnSum a V) 39 = 9 ∧ (columnSum p W) 39 = 9 ∧ carry (columnSum a V) 40 = 0 ∧
        carry (columnSum a V) (V - 40) = 1 ∧ carry (columnSum p W) 40 = 1 ∧ carry (columnSum p W) (W - 40) = 0) ∧
      ((columnSum d L) 39 ≠ 9 → (columnSum a V) 39 = (columnSum d L) 39 ∧ (columnSum p W) 39 + 10 = (columnSum d L) 39 ∧
        ((columnSum a V) 39 = ((columnSum d L) 39 - 9) + 9 * carry (columnSum a V) (V - 39) ∧ carry (columnSum a V) 40 = carry (columnSum a V) (V - 39)) ∧ carry (columnSum p W) 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q (columnSum d L) L) L) 39 = 1 ∧
      (Q (columnSum d L) L 39 = 9 → carry (Q (columnSum d L) L) (L - 39) = 1 ∧
        nextColumns (Q (columnSum d L) L) L 39 = 9 ∧
        (carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 40) = 1 →
          (Q (columnSum d L) L 39 = 9 ∧ carry (Q (columnSum d L) L) 39 = 0 ∧ carry (Q (columnSum d L) L) (L - 39) = 1 ∧
            nextColumns (Q (columnSum d L) L) L 39 = 9 ∧ carry (nextColumns (Q (columnSum d L) L) L) 39 = 1 ∧
            carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) 39 = 0))))
  ) ∧ (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 → (columnSum d L) 37 = 4 →
      (columnSum d L) 39 ≠ 10 ∧ (LiteralShare_FullAudit_063 d L p W))
  )


-- HIGH100_LOCALIZATION_MARKER_BEGIN 065_before_LiteralShare_FullAudit_065
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/065_before_LiteralShare_FullAudit_065.txt" "065_before_LiteralShare_FullAudit_065\n"
-- HIGH100_LOCALIZATION_MARKER_END 065_before_LiteralShare_FullAudit_065
private abbrev LiteralShare_FullAudit_065 (d : Nat → Nat) (L : Nat) (a : Nat → Nat) (p : Nat → Nat) (V : Nat) (W : Nat) : Prop :=
Q (columnSum d L) L 24 = 9 →
  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 →
  columnSum d L 28 = 1 → columnSum d L 29 = 9 →
  ((LiteralShare_FullAudit_064 d L a p V W) ∧ (Q (columnSum d L) L 30 = 9 → (columnSum d L) 31 = 9 → Q (columnSum d L) L 32 = 18 → (columnSum d L) 33 = 12 →
      Q (columnSum d L) L 34 = 18 → Q (columnSum d L) L 35 = 5 → (columnSum d L) 37 = 4 →
      Q (columnSum d L) L 39 ≠ 16 ∧
      (Q (columnSum d L) L 39 = 9 ∨ Q (columnSum d L) L 39 = 11 ∨ Q (columnSum d L) L 39 = 14 ∨ Q (columnSum d L) L 39 = 15) ∧
      (  (((columnSum d L) 39) = 9 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 5 ∧ (Q (columnSum d L) L 39) = 11 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 2 ∧ (R (columnSum d L) L 39) = 6 ∧ (Q (columnSum d L) L 39) = 14 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 1 ∧ (carry (R (columnSum d L) L) (L - 40)) = 1) ∨
  (((columnSum d L) 39) = 11 ∧ (T (columnSum d L) L 39) = 3 ∧ (R (columnSum d L) L 39) = 7 ∧ (Q (columnSum d L) L 39) = 15 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 12 ∧ (T (columnSum d L) L 39) = 4 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 0 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0) ∨
  (((columnSum d L) 39) = 14 ∧ (T (columnSum d L) L 39) = 9 ∧ (R (columnSum d L) L 39) = 9 ∧ (Q (columnSum d L) L 39) = 9 ∧ (carry (columnSum d L) (L - 40)) = 1 ∧ (carry (T (columnSum d L) L) (L - 40)) = 0 ∧ (carry (R (columnSum d L) L) (L - 40)) = 0))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 066_before_LiteralPriorConclusion
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/066_before_LiteralPriorConclusion.txt" "066_before_LiteralPriorConclusion\n"
-- HIGH100_LOCALIZATION_MARKER_END 066_before_LiteralPriorConclusion
private abbrev LiteralPriorConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(((LiteralShare_FullAudit_031 t d L) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        ((((LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          (LiteralShare_FullAudit_028 d L a p V W))) ∧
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
    (LiteralShare_FullAudit_030 d L a p V W)))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_062 d L a p V W)))) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        ((((((LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          (LiteralShare_FullAudit_028 d L a p V W))) ∧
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
    (LiteralShare_FullAudit_030 d L a p V W)))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_062 d L a p V W))) ∧
       (Q (columnSum d L) L 23 = 1 → (LiteralShare_FullAudit_065 d L a p V W)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 067_before_LiteralExtendedWitness
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/067_before_LiteralExtendedWitness.txt" "067_before_LiteralExtendedWitness\n"
-- HIGH100_LOCALIZATION_MARKER_END 067_before_LiteralExtendedWitness
private abbrev LiteralExtendedWitness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=
((((((LiteralShare_FullAudit_018 t d L a p V W) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_019 d L a p V W))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
          (LiteralShare_FullAudit_028 d L a p V W))) ∧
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
    (LiteralShare_FullAudit_030 d L a p V W)))) ∧
        (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →
          (LiteralShare_FullAudit_062 d L a p V W))) ∧
       (Q (columnSum d L) L 23 = 1 → (LiteralShare_FullAudit_065 d L a p V W)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 068_before_LiteralShare_High100Audit_001
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/068_before_LiteralShare_High100Audit_001.txt" "068_before_LiteralShare_High100Audit_001\n"
-- HIGH100_LOCALIZATION_MARKER_END 068_before_LiteralShare_High100Audit_001
private abbrev LiteralShare_High100Audit_001 (A : Nat → Nat) (P : Nat → Nat) (U : Nat → Nat) (V : Nat) (W : Nat) (L : Nat) : Prop :=
  (((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ P 39=5 ∧ Q U L 39=17 ∧
    U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
    carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 ∧
    carry U 41=0 ∧ carry (T U L) 41=1 ∧ carry (R U L) 41=1 ∧
    carry (Q U L) 40=1 ∧
    nextColumns (Q U L) L 40=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q U L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q U L) 41=0 ∧
    nextColumns (Q U L) L 41=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q U L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-42)=1 ∧
    ((P 40=2 ∧ A 40=9 ∧ carry A (V-39)=1 ∧ carry A (V-40)=0 ∧
      carry A (V-41)=0 ∧ carry A 41=1) ∨
     (P 40=11 ∧ A 40=8+9*carry A (V-40) ∧ carry A 41=carry A (V-40))) ∧
    (P 41=6 ∨ P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((U 41=8 ∧ T U L 41=16 ∧ R U L 41=13 ∧ Q U L 41=8 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=0 ∧ carry (R U L) (L-42)=1) ∨
     (U 41=9 ∧ T U L 41=18 ∧ R U L 41=18 ∧ Q U L 41=17 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0))) ∧
    (P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((P 41=7 ∧ carry P 42=0 ∧ carry P (W-41)=0) ∨
     ((P 41=15 ∨ P 41=16) ∧ carry P 42=1 ∧ carry P (W-41)=1)) ∧
    (P 41=15 → U 41=8 ∧ Q U L 41=8) ∧
    (P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17) ∧
    ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 069_before_LiteralShare_High100Audit_002
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/069_before_LiteralShare_High100Audit_002.txt" "069_before_LiteralShare_High100Audit_002\n"
-- HIGH100_LOCALIZATION_MARKER_END 069_before_LiteralShare_High100Audit_002
private abbrev LiteralShare_High100Audit_002 (A : Nat → Nat) (P : Nat → Nat) (U : Nat → Nat) (V : Nat) (W : Nat) (L : Nat) : Prop :=
  ((((LiteralShare_High100Audit_001 A P U V W L) ∧
    44≤V ∧ 46≤L ∧ P 41=16 ∧ U 41=9 ∧ Q U L 41=17 ∧
    P 42=9 ∧ carry P 43=1 ∧ carry P (W-42)=0 ∧ carry P (W-43)=0 ∧
    U 42=6 ∧ T U L 42=13 ∧ carry U (L-43)=1 ∧
    carry U 43=0 ∧ carry (T U L) 43=1 ∧ carry (R U L) 43=0 ∧
    carry (Q U L) 42=1 ∧ carry (Q U L) 43=1 ∧
    carry (nextColumns (Q U L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 42=0 ∧
    nextColumns (Q U L) L 42+1=Q U L 42 ∧
    ((R U L 42=7 ∧ Q U L 42=15 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=7 ∧ Q U L 42=16 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=1) ∨
     (R U L 42=8 ∧ Q U L 42=17 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=8 ∧ Q U L 42=18 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=1)) ∧
    ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
     (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42)))) ∧
    (Q U L 42=15 →
    45≤V ∧ 47≤L ∧ T U L 43=9 ∧ R U L 43=9 ∧ Q U L 43=18 ∧
    carry U (L-44)=1 ∧ carry (T U L) (L-44)=0 ∧ carry (R U L) (L-44)=0 ∧
    carry (T U L) 44=1 ∧ carry (R U L) 44=0 ∧ carry (Q U L) 44=1 ∧
    nextColumns (Q U L) L 43=15 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 43=11+carry (nextColumns (Q U L) L) ((L+1)-44) ∧
    carry (nextColumns (Q U L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 42=9 ∧
    ((U 43=9 ∧ P 43=9 ∧ carry U 44=0) ∨ (U 43=14 ∧ P 43=4 ∧ carry U 44=1)) ∧
    ((P 40=2 ∧ A 43+3=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)) ∨
     (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43))))) ∧
    (Q U L 42=15 →
    46≤V ∧ 48≤L ∧ U 43=14 ∧ P 43=4 ∧
    9≤U 44 ∧ U 44≤11 ∧ 5≤P 44 ∧ P 44≤7 ∧ P 44+4=U 44 ∧
    carry P (W-44)=0 ∧ carry P 44=0 ∧ carry P 45=0 ∧ carry U 44=1 ∧
    carry (nextColumns (Q U L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 44=1 ∧
    Q U L 44≠17 ∧ Q U L 44≠18 ∧
    ((P 40=2 ∧ A 44+1=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)) ∨
     (P 40=11 ∧ A 44+3=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 070_before_LiteralShare_High100Audit_003
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/070_before_LiteralShare_High100Audit_003.txt" "070_before_LiteralShare_High100Audit_003\n"
-- HIGH100_LOCALIZATION_MARKER_END 070_before_LiteralShare_High100Audit_003
private abbrev LiteralShare_High100Audit_003 (A : Nat → Nat) (P : Nat → Nat) (U : Nat → Nat) (V : Nat) (W : Nat) (L : Nat) : Prop :=
  (((((LiteralShare_High100Audit_002 A P U V W L) ∧
    (Q U L 42=15 →
    carry U 45=1 ∧ carry (T U L) 45=0 ∧ carry (R U L) 45=0 ∧
    ((U 44=9 ∧ T U L 44=0 ∧ R U L 44=1 ∧ Q U L 44=2 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=9 ∧ T U L 44=0 ∧ R U L 44=2 ∧ Q U L 44=5 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=6 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=7 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=4 ∧ Q U L 44=9 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=10 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=11 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=14 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=15 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=8 ∧ Q U L 44=16 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=0)))) ∧
    (Q U L 42=15 → Q U L 44≠16)) ∧
    (Q U L 42=15 → Q U L 44=15 →
      47≤V ∧ 49≤L ∧ P 44=7 ∧ P 45=11 ∧ carry P 45=0 ∧ carry P 46=1 ∧
      carry P (W-45)=1 ∧ U 45=9 ∧ T U L 45=9 ∧ R U L 45=18 ∧ Q U L 45=17 ∧
      carry U 46=1 ∧ carry (T U L) 46=0 ∧ carry (R U L) 46=1 ∧
      carry U (L-46)=0 ∧ carry (T U L) (L-46)=0 ∧ carry (R U L) (L-46)=1 ∧
      ((P 40=2 ∧ A 45=5+9*carry A (V-45) ∧ carry A 46=carry A (V-45)) ∨
       (P 40=11 ∧ A 45=7+9*carry A (V-45) ∧ carry A 46=carry A (V-45))))) ∧
    (Q U L 42=15 → Q U L 44=15 →
      48≤V ∧ 50≤L ∧ (U 46=2 ∨ U 46=3 ∨ U 46=4) ∧
      (Q U L 46=1 ∨ Q U L 46=2 ∨ Q U L 46=3 ∨ Q U L 46=6 ∨ Q U L 46=7 ∨ Q U L 46=8 ∨ Q U L 46=10 ∨ Q U L 46=11 ∨ Q U L 46=12 ∨ Q U L 46=15 ∨ Q U L 46=16 ∨ Q U L 46=17) ∧
      nextColumns (Q U L) L 45=14 ∧
      (nextColumns (nextColumns (Q U L) L) (L+1) 45=9 ∨
        nextColumns (nextColumns (Q U L) L) (L+1) 45=10) ∧
      carry (nextColumns (Q U L) L) 46=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 46=1 ∧
      ((U 46=2 ∧ P 46=9) ∨ (U 46=3 ∧ P 46=10) ∨ (U 46=4 ∧ P 46=11)) ∧
      carry P 47=1 ∧ carry P (W-46)=1 ∧
      ((P 40=2 ∧ A 46+5=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46)) ∨
       (P 40=11 ∧ A 46+7=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46))) ∧
      (U 46=4 → T U L 46=9 ∧ R U L 46=18 ∧ Q U L 46=17 ∧
       carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
       carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0)))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 071_before_LiteralShare_High100Audit_004
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/071_before_LiteralShare_High100Audit_004.txt" "071_before_LiteralShare_High100Audit_004\n"
-- HIGH100_LOCALIZATION_MARKER_END 071_before_LiteralShare_High100Audit_004
private abbrev LiteralShare_High100Audit_004 (A : Nat → Nat) (P : Nat → Nat) (U : Nat → Nat) (V : Nat) (L : Nat) : Prop :=
  (Q U L 42=15 → Q U L 44=15 → U 46=4 → U 47=2 →
      50≤V ∧ 52≤L ∧ P 47=9 ∧ P 48=U 48+9 ∧ carry P 49=1 ∧
      carry U 49=0 ∧ carry (T U L) 49=0 ∧ carry (R U L) 49=0 ∧
      ((U 48=0 ∧ T U L 48=0 ∧ R U L 48=0 ∧ Q U L 48=1 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=2 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=3 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=7 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=4 ∧ Q U L 48=8 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=10 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=11 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=6 ∧ Q U L 48=12 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=7 ∧ Q U L 48=15 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=16 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=17 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 072_before_LiteralShare_High100Audit_005
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/072_before_LiteralShare_High100Audit_005.txt" "072_before_LiteralShare_High100Audit_005\n"
-- HIGH100_LOCALIZATION_MARKER_END 072_before_LiteralShare_High100Audit_005
private abbrev LiteralShare_High100Audit_005 (A : Nat → Nat) (P : Nat → Nat) (U : Nat → Nat) (V : Nat) (W : Nat) (L : Nat) : Prop :=
  ((((((LiteralShare_High100Audit_003 A P U V W L) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 46=11 ∧ P 47=9 ∧ carry P 48=1 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧
      ((U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=15 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=16 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=2 ∧ T U L 47=4 ∧ R U L 47=8 ∧ Q U L 47=17 ∧
        carry U (L-48)=0 ∧ carry (T U L) (L-48)=0 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=1 ∧ carry P (W-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=2 →
      48≤V ∧ 50≤L ∧ P 46=9 ∧ carry P (W-47)=1 ∧
      9≤P 47 ∧ P 47≤14 ∧ P 47=U 47+9 ∧ U 47≤5 ∧ carry P 48=1 ∧
      carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
      ((U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=1 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=2 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=1) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=11 ∧ Q U L 46=3 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=1 ∧ carry (R U L) (L-47)=0)))) ∧
    (LiteralShare_High100Audit_004 A P U V L)) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 47=9 ∧ U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧
      carry P 48=1 ∧ carry P (W-47)=0 ∧ carry P (W-48)=0 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧ 9≤U 48 ∧
      ((Q U L 47=15 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0) ∨
       (Q U L 47=16 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      50≤V ∧ 52≤L ∧ Q U L 47=15 ∧ carry P 49=0 ∧
      carry U 49=1 ∧ carry (T U L) 49=1 ∧ carry (R U L) 49=0 ∧
      nextColumns (Q U L) L 48=9 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 48=9 ∧
      carry (nextColumns (Q U L) L) 49=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 49=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-49)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-49)=0 ∧
      ((U 48=15 ∧ T U L 48=10 ∧ R U L 48=1 ∧ Q U L 48=3 ∧ P 48=5 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=16 ∧ T U L 48=13 ∧ R U L 48=6 ∧ Q U L 48=12 ∧ P 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)))))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 073_before_LiteralHigh100Result
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/073_before_LiteralHigh100Result.txt" "073_before_LiteralHigh100Result\n"
-- HIGH100_LOCALIZATION_MARKER_END 073_before_LiteralHigh100Result
private abbrev LiteralHigh100Result (A P U : Nat → Nat) (V W L : Nat) : Prop :=
U 28=12 →
    U 29=9 →
    U 31=9 →
    P 31=16 →
    U 32=6 →
    Q U L 32=9 →
    U 33=9 →
    U 35=9 →
    Q U L 35=0 →
    Q U L 36=1 →
    Q U L 37=8 →
    Q U L 40=1 →
    (
    (LiteralShare_High100Audit_005 A P U V W L) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      P 49≤13 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 49=9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 50=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-50)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-50)=0 ∧
      ((Q U L 49=1 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=6 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1) ∨
       (Q U L 49=10 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=15 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1)) ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=6 ∧ T U L 49=14 ∧ R U L 49=10 ∧ Q U L 49=1 ∧ (P 49=1 ∨ P 49=10) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=1 ∧ carry (R U L) (L-50)=1) ∨
         (U 49=7 ∧ T U L 49=16 ∧ R U L 49=13 ∧ Q U L 49=6 ∧ (P 49=2 ∨ P 49=11) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))) ∧
      (∃ base, base≤3 ∧ A 48=base+9*carry A (V-48) ∧ carry A 49=carry A (V-48) ∧
        P 49≤base+10 ∧ ((A 49+base=P 49+9*carry A (V-49) ∧ carry A 50=carry A (V-49)) ∨
         (A 49=9 ∧ carry A (V-48)=1 ∧ carry A (V-49)=0 ∧ carry A (V-50)=0 ∧ carry A 50=1 ∧ P 49+1=base) ∨
         (A 49=9 ∧ carry A (V-48)=0 ∧ carry A (V-49)=1 ∧ carry A (V-50)=1 ∧ carry A 50=0 ∧ P 49=base+10))))
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      U 49≠7 ∧ (Q U L 48=3 → Q U L 49≠6))


-- HIGH100_LOCALIZATION_MARKER_BEGIN 074_before_LiteralHigh100Witness
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/074_before_LiteralHigh100Witness.txt" "074_before_LiteralHigh100Witness\n"
-- HIGH100_LOCALIZATION_MARKER_END 074_before_LiteralHigh100Witness
private abbrev LiteralHigh100Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=
  LiteralExtendedWitness t d a p L V W ∧
  (Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
  columnSum d L 27 = 9 →
  LiteralHigh100Result (columnSum a V) (columnSum p W) (columnSum d L) V W L)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 075_before_LiteralHigh100Conclusion
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/075_before_LiteralHigh100Conclusion.txt" "075_before_LiteralHigh100Conclusion\n"
-- HIGH100_LOCALIZATION_MARKER_END 075_before_LiteralHigh100Conclusion
private abbrev LiteralHigh100Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  LiteralPriorConclusion t d L ∧
  (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        LiteralHigh100Witness t d a p L V W)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 076_before_full_quantified_high100_exact_iff
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/076_before_full_quantified_high100_exact_iff.txt" "076_before_full_quantified_high100_exact_iff\n"
-- HIGH100_LOCALIZATION_MARKER_END 076_before_full_quantified_high100_exact_iff
theorem full_quantified_high100_exact_iff
    (t : Nat) (d : Nat → Nat) (L : Nat)
    : FullHigh100Conclusion t d L ↔ LiteralHigh100Conclusion t d L := Iff.rfl


-- HIGH100_LOCALIZATION_MARKER_BEGIN 077_before_original17_literal_example
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/077_before_original17_literal_example.txt" "077_before_original17_literal_example\n"
-- HIGH100_LOCALIZATION_MARKER_END 077_before_original17_literal_example
example
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    LiteralHigh100Conclusion t d L := by
  intro hUfour hUfive hUseven hUeight hUnine
  exact (full_quantified_high100_exact_iff t d L).mp
    (P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine)


-- HIGH100_LOCALIZATION_MARKER_BEGIN 078_before_axiom_query_1
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/078_before_axiom_query_1.txt" "078_before_axiom_query_1\n"
-- HIGH100_LOCALIZATION_MARKER_END 078_before_axiom_query_1
#print axioms full_quantified_high100_exact_iff

-- HIGH100_LOCALIZATION_MARKER_BEGIN 079_before_axiom_query_2
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/079_before_axiom_query_2.txt" "079_before_axiom_query_2\n"
-- HIGH100_LOCALIZATION_MARKER_END 079_before_axiom_query_2
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support

-- HIGH100_LOCALIZATION_MARKER_BEGIN 080_after_all_declarations_and_queries
#eval IO.FS.writeFile "/workspace/scratch/uniform-high100-literal-interface-localization-0001/markers/080_after_all_declarations_and_queries.txt" "080_after_all_declarations_and_queries\n"
-- HIGH100_LOCALIZATION_MARKER_END 080_after_all_declarations_and_queries
end P196.Research.Original17SameWitnessHigh100LiteralAudit
