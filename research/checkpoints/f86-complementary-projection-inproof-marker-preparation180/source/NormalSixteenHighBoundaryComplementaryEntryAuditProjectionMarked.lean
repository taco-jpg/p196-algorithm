import NormalSixteenHighBoundaryComplementaryEntry
import Lean.Elab.Tactic.Basic
import Lean.Elab.ElabRules
#eval IO.FS.writeFile "projection180_markers/001_AFTER_DIAGNOSTIC_IMPORTS.txt" "001_AFTER_DIAGNOSTIC_IMPORTS\n"

namespace CapProjectionDiagnostic180
open Lean Elab Tactic
elab "cap_projection180_mark " label:str : tactic => do
  IO.FS.writeFile ("projection180_markers/" ++ label.getString ++ ".txt")
    (label.getString ++ "\n")
end CapProjectionDiagnostic180

#eval IO.FS.writeFile "projection180_markers/002_AFTER_MARKER_HELPER.txt" "002_AFTER_MARKER_HELPER\n"

namespace P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

open P196.Research.NormalSixteenZeroReturnRecurrence

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

open P196.Research.NormalSixteenEighteenReturnSuccessor

open P196.Research.NormalSixteenEighteenFiveReturn

open P196.Research.NormalSixteenFiveNextPorts

open P196.Research.NormalSixteenFiveUpperFour

open P196.Research.NormalSixteenUpperFourSuccessor

open P196.Research.NormalSixteenUpperFourTenExclusion

open P196.Research.NormalSixteenUpperFourSixteenExclusion

open P196.Research.NormalSixteenSixRowsFutureCut

open P196.Research.NormalSixteenSixRowsLowCarryPersistence
open P196.Research.ActualAncestorPhaseClosure

open P196.Research.NormalSixteenSixRowsAncestorTransition

open P196.Research.NormalSixteenUpperNineAncestorRun

open P196.Research.NormalSixteenUpperNineMatchedReturn

open P196.Research.NormalSixteenMatchedReturnPositiveNext

open P196.Research.NormalSixteenMatchedReturnHighBoundary

open P196.Research.NormalSixteenHighBoundaryComplementaryEntry

#eval IO.FS.writeFile "projection180_markers/003_BEFORE_LITERAL_13.txt" "003_BEFORE_LITERAL_13\n"
theorem literal_high_future_nine_keeps_lower_one
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (room : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (entry : (carry (q) (i) = 0 ∧ carry (q) ((L) - (i)) = 1 ∧
  nextColumns (q) (L) (i) = (q) (i) % 10 ∧ carry (nextColumns (q) (L)) (i) = 1 ∧
  carry (nextColumns (nextColumns (q) (L)) ((L) + 1)) (i) = 1 ∧
  carry (nextColumns (q) (L)) (((L) + 1) - (i)) = 0 ∧
  ((q) (i) = 9 ∨ (q) (i) = 10 ∨ (q) (i) = 11 ∨ (q) (i) = 14 ∨ (q) (i) = 15 ∨ (q) (i) = 16))) (high : q i = 14 ∨ q i = 15)
    (nextNine : q (i + 1) = 9) :
    carry q (i + 1) = 1 ∧ carry (nextColumns q L) (i + 1) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 1 ∧
    4 ≤ nextColumns q L (i + 1) ∧ nextColumns q L (i + 1) ≤ 6 ∧
    9 ≤ nextColumns (nextColumns q L) (L + 1) (i + 1) ∧
    nextColumns (nextColumns q L) (L + 1) (i + 1) ≤ 13 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 2) = 1 :=
  P196.Research.NormalSixteenHighBoundaryComplementaryEntry.high_future_nine_keeps_lower_one q L i hq hB room hg hB0 hC0 hsmall entry high nextNine

#eval IO.FS.writeFile "projection180_markers/004_AFTER_LITERAL_13.txt" "004_AFTER_LITERAL_13\n"
#eval IO.FS.writeFile "projection180_markers/005_BEFORE_LITERAL_14.txt" "005_BEFORE_LITERAL_14\n"
theorem literal_high_future_two_nines_enter_complementary
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (room : i + 3 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (entry : (carry (q) (i) = 0 ∧ carry (q) ((L) - (i)) = 1 ∧
  nextColumns (q) (L) (i) = (q) (i) % 10 ∧ carry (nextColumns (q) (L)) (i) = 1 ∧
  carry (nextColumns (nextColumns (q) (L)) ((L) + 1)) (i) = 1 ∧
  carry (nextColumns (q) (L)) (((L) + 1) - (i)) = 0 ∧
  ((q) (i) = 9 ∨ (q) (i) = 10 ∨ (q) (i) = 11 ∨ (q) (i) = 14 ∨ (q) (i) = 15 ∨ (q) (i) = 16))) (high : q i = 14 ∨ q i = 15)
    (nextNine : q (i + 1) = 9)
    (afterNine : q (i + 2) = 9) :
    ∃ b, ((b) ≤ 1 ∧ (q) ((i + 2)) = 9 ∧ carry (q) ((i + 2)) = 1 ∧ carry (q) ((L) - ((i + 2))) = (b) ∧
  nextColumns (q) (L) ((i + 2)) = (9 + (b)) % 10 ∧ carry (nextColumns (q) (L)) ((i + 2)) = 0 ∧
  ((b) = 0 → carry (nextColumns (nextColumns (q) (L)) ((L) + 1)) ((i + 2)) = 1)) ∧
      carry (nextColumns (nextColumns q L) (L + 1)) (i + 2) = 1 ∧
      q (i + 3) ≠ 3 ∧ q (i + 3) ≠ 8 ∧
      q (i + 3) ≠ 12 ∧ q (i + 3) ≠ 17 ∧
      (q (i + 3) = 9 →
        ((b) ≤ 1 ∧ (q) ((i + 3)) = 9 ∧ carry (q) ((i + 3)) = 1 ∧ carry (q) ((L) - ((i + 3))) = (b) ∧
  nextColumns (q) (L) ((i + 3)) = (9 + (b)) % 10 ∧ carry (nextColumns (q) (L)) ((i + 3)) = 0 ∧
  ((b) = 0 → carry (nextColumns (nextColumns (q) (L)) ((L) + 1)) ((i + 3)) = 1)) ∧
        carry (nextColumns (nextColumns q L) (L + 1)) (i + 3) = 1 - b) :=
  P196.Research.NormalSixteenHighBoundaryComplementaryEntry.high_future_two_nines_enter_complementary q L i hq hB room hg hB0 hC0 hsmall entry high nextNine afterNine

#eval IO.FS.writeFile "projection180_markers/006_AFTER_LITERAL_14.txt" "006_AFTER_LITERAL_14\n"
#eval IO.FS.writeFile "projection180_markers/007_BEFORE_LITERAL_51.txt" "007_BEFORE_LITERAL_51\n"
theorem literal_same_u26_nine_one_nine_high_two_nines_enter_complementary
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
  ((((    (((
  (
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
  ((U 39) = 14 ∧ (T U L 39) = 9 ∧ (R U L 39) = 9 ∧ (Q U L 39) = 9 ∧ (carry U (L - 40)) = 1 ∧ (carry (T U L) (L - 40)) = 0 ∧ (carry (R U L) (L - 40)) = 0)))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → Q U L 39 = 9 →
      carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
      carry (nextColumns (Q U L) L) 40 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 =
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 ∧
      (carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0 →
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 40) = 1))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      carry (nextColumns (Q U L) L) ((L + 1) - 38) = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 39) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 37 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 38 = 9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 1 ∧
      (Q U L 39 = 9 →
        carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
        nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 = 1))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      42 ≤ V ∧ 44 ≤ L ∧ ¬ (A 40 = 9 ∧ carry A 41 = 1 ∧ carry A (V - 40) = 0) ∧
      (U 39 ≠ 9 →
        ∃ base, base ≤ 9 ∧ (A 40 = base + 9 * carry A (V - 40) ∧ carry A 41 = carry A (V - 40)) ∧ P 40 = (U 39 - 9) + base) ∧
      (U 39 = 9 →
        (∃ base, 1 ≤ base ∧ base ≤ 9 ∧ (A 40 = base + 9 * carry A (V - 40) ∧ carry A 41 = carry A (V - 40)) ∧ P 40 + 1 = base) ∨
        ((A 40 = 9 ∧ carry A 41 = 0 ∧ carry A (V - 40) = 1) ∧ P 40 = 9 ∧ carry A (V - 41) = 1)))) ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) 30 = 9 → U 31 = 9 → (nextColumns (nextColumns (nextColumns U L) L) L) 32 = 18 → U 33 = 12 →
      (nextColumns (nextColumns (nextColumns U L) L) L) 34 = 18 → (nextColumns (nextColumns (nextColumns U L) L) L) 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ j + 1 < V ∧ 1 ≤ base ∧ base ≤ 9 ∧
        (A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j)) ∧ P j + 1 = base ∧ U j = base + 9 ∧
        carry P (j + 1) = 0 ∧ (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) j = 0 ∧ carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L - j) = 1 ∧ nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L j = (nextColumns (nextColumns (nextColumns U L) L) L) j % 10 ∧ carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) j = 1 ∧ carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L + 1)) j = 1 ∧ carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L + 1) - j) = 0 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L) j = 9 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) j = 10 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) j = 11 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) j = 14 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) j = 15 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) j = 16)) ∧
        (∀ k, 39 ≤ k → k < j → ((A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1) ∧ P k = 9 ∧ carry P (k + 1) = 1 ∧ carry P (W - (k + 1)) = 0 ∧ U k = 9 ∧ (nextColumns U L) k = 9 ∧ (nextColumns (nextColumns U L) L) k = 9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) k = 9 ∧ carry U k = 0 ∧ carry ((nextColumns U L)) k = 1 ∧ carry ((nextColumns (nextColumns U L) L)) k = 1 ∧ carry U (L - (k + 1)) = 1 ∧ carry ((nextColumns U L)) (L - (k + 1)) = 0 ∧ carry ((nextColumns (nextColumns U L) L)) (L - (k + 1)) = 0 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L) k = 9 ∧ carry ((nextColumns (nextColumns (nextColumns U L) L) L)) k = 0 ∧ carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L - k) = 1 ∧ nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L k = 9 ∧ carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) k = 1) ∧ carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L + 1)) k = 1)) ∧
        ((A 40 = 9 ∧ carry A (40 + 1) = 0 ∧ carry A (V - 40) = 1) → 40 < j))) ∧
    ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 30 = 9 → U 31 = 9 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 32 = 18 → U 33 = 12 →
      (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 34 = 18 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ ((((A)) ((j)) = ((base)) + 9 * carry ((A)) (((V)) - ((j))) ∧ carry ((A)) (((j)) + 1) = carry ((A)) (((V)) - ((j)))) ∧ ((base) = 2 ∨ (base) = 3 ∨ (base) = 5) ∧
  (P) (j) + 1 = (base) ∧ (U) (j) = (base) + 9 ∧ (A) (j) = (U) (j) ∧
  carry (A) ((j) + 1) = 1 ∧ carry (A) ((V) - (j)) = 1 ∧ carry (P) ((j) + 1) = 0 ∧
  carry (U) (j) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (j) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (j) = 1 ∧
  carry (U) ((L) - (j)) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((L) - (j)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - (j)) = 0 ∧
  (((((U) (j))) = 9 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 5 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 11 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 6 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 14 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 1) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 3 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 7 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 15 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 12 ∧ (((nextColumns ((U)) ((L))) (j))) = 4 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 14 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0)) ∧
  (U) (j) ≠ 9 ∧ (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((j))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((j)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((j)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) ((j)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - ((j))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 16)) ∧ (j) + 2 < (V) ∧
  (∃ nextBase, nextBase ≤ 9 ∧ (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧
    (P) ((j) + 1) = (base) + nextBase) ∧
  ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 9 → (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - (((j) + 1))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) (((j) + 1)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((j) + 1)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) (((j) + 1)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - (((j) + 1))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 16)))) ∧
        (∀ k, 39 ≤ k → k < j → ((((A)) ((k)) = 9 ∧ carry ((A)) (((k)) + 1) = 0 ∧ carry ((A)) (((V)) - ((k))) = 1) ∧ (P) (k) = 9 ∧ carry (P) ((k) + 1) = 1 ∧
  carry (P) ((W) - ((k) + 1)) = 0 ∧
  (U) (k) = 9 ∧ (nextColumns ((U)) ((L))) (k) = 9 ∧ (nextColumns (nextColumns ((U)) ((L))) ((L))) (k) = 9 ∧ (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (k) = 9 ∧
  carry (U) (k) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (k) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (k) = 1 ∧
  carry (U) ((L) - ((k) + 1)) = 1 ∧
  carry ((nextColumns ((U)) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((k))) = 1 ∧ nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((k)) = 9 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((k)) = 1) ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) (k) = 1)) ∧
        (((A) (40) = 9 ∧ carry (A) ((40) + 1) = 0 ∧ carry (A) ((V) - (40)) = 1) → 40 < j))) ∧
    ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 30 = 9 → U 31 = 9 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 32 = 18 → U 33 = 12 →
      (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 34 = 18 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ ((((A)) ((j)) = ((base)) + 9 * carry ((A)) (((V)) - ((j))) ∧ carry ((A)) (((j)) + 1) = carry ((A)) (((V)) - ((j)))) ∧ ((base) = 2 ∨ (base) = 3 ∨ (base) = 5) ∧
  (P) (j) + 1 = (base) ∧ (U) (j) = (base) + 9 ∧ (A) (j) = (U) (j) ∧
  carry (A) ((j) + 1) = 1 ∧ carry (A) ((V) - (j)) = 1 ∧ carry (P) ((j) + 1) = 0 ∧
  carry (U) (j) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (j) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (j) = 1 ∧
  carry (U) ((L) - (j)) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((L) - (j)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - (j)) = 0 ∧
  (((((U) (j))) = 9 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 5 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 11 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 6 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 14 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 1) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 3 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 7 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 15 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 12 ∧ (((nextColumns ((U)) ((L))) (j))) = 4 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 14 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0)) ∧
  (U) (j) ≠ 9 ∧ (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((j))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((j)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((j)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) ((j)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - ((j))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 16)) ∧ (j) + 2 < (V) ∧
  (∃ nextBase, nextBase ≤ 9 ∧ (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧
    (P) ((j) + 1) = (base) + nextBase) ∧
  ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 9 → (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - (((j) + 1))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) (((j) + 1)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((j) + 1)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) (((j) + 1)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - (((j) + 1))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 16)))) ∧
        (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
          ((A) ((j + 1)) = (nextBase) + 9 * carry (A) ((V) - ((j + 1))) ∧ carry (A) (((j + 1)) + 1) = carry (A) ((V) - ((j + 1)))) ∧ P (j + 1) = base + nextBase) ∧
        (∀ k, 39 ≤ k → k < j → ((((A)) ((k)) = 9 ∧ carry ((A)) (((k)) + 1) = 0 ∧ carry ((A)) (((V)) - ((k))) = 1) ∧ (P) (k) = 9 ∧ carry (P) ((k) + 1) = 1 ∧
  carry (P) ((W) - ((k) + 1)) = 0 ∧
  (U) (k) = 9 ∧ (nextColumns ((U)) ((L))) (k) = 9 ∧ (nextColumns (nextColumns ((U)) ((L))) ((L))) (k) = 9 ∧ (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (k) = 9 ∧
  carry (U) (k) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (k) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (k) = 1 ∧
  carry (U) ((L) - ((k) + 1)) = 1 ∧
  carry ((nextColumns ((U)) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((k))) = 1 ∧ nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((k)) = 9 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((k)) = 1) ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) (k) = 1)) ∧
        (((A) (40) = 9 ∧ carry (A) ((40) + 1) = 0 ∧ carry (A) ((V) - (40)) = 1) → 40 < j))) ∧
    ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 30 = 9 → U 31 = 9 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 32 = 18 → U 33 = 12 →
      (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 34 = 18 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ ((((A)) ((j)) = ((base)) + 9 * carry ((A)) (((V)) - ((j))) ∧ carry ((A)) (((j)) + 1) = carry ((A)) (((V)) - ((j)))) ∧ ((base) = 2 ∨ (base) = 3 ∨ (base) = 5) ∧
  (P) (j) + 1 = (base) ∧ (U) (j) = (base) + 9 ∧ (A) (j) = (U) (j) ∧
  carry (A) ((j) + 1) = 1 ∧ carry (A) ((V) - (j)) = 1 ∧ carry (P) ((j) + 1) = 0 ∧
  carry (U) (j) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (j) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (j) = 1 ∧
  carry (U) ((L) - (j)) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((L) - (j)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - (j)) = 0 ∧
  (((((U) (j))) = 9 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 5 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 11 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 6 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 14 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 1) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 3 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 7 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 15 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 12 ∧ (((nextColumns ((U)) ((L))) (j))) = 4 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 14 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0)) ∧
  (U) (j) ≠ 9 ∧ (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((j))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((j)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((j)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) ((j)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - ((j))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 16)) ∧ (j) + 2 < (V) ∧
  (∃ nextBase, nextBase ≤ 9 ∧ (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧
    (P) ((j) + 1) = (base) + nextBase) ∧
  ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 9 → (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - (((j) + 1))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) (((j) + 1)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((j) + 1)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) (((j) + 1)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - (((j) + 1))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 16)))) ∧
        (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
          ((A) ((j + 1)) = (nextBase) + 9 * carry (A) ((V) - ((j + 1))) ∧ carry (A) (((j + 1)) + 1) = carry (A) ((V) - ((j + 1)))) ∧ P (j + 1) = base + nextBase) ∧
        (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j ≠ 11 ∧
        (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 14 ∨ (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 15) → ((base) = 2 ∧ (P) (j) = 1 ∧ (A) (j) = 11 ∧ (j) + 2 < (V) ∧
  carry (U) ((j) + 1) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((j) + 1) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((j) + 1) = 0 ∧
  carry ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) ((j) + 1) = 1 ∧
  carry (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((j) + 1) = 0 ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) ((j) + 1) = 1 ∧
  nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1) (j) =
    2 * ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) % 10) + 1 + carry (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) (((L) + 1) - ((j) + 1)) ∧
  nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L) ((j) + 1) =
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) ((j) + 1) + 1) % 10 + (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) % 10 + carry ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) ((L) - ((j) + 1)) ∧
  (P) ((j) + 1) ≤ 9 ∧ carry (P) ((j) + 2) = 0 ∧
  ∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
    (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧ (P) ((j) + 1) = 2 + nextBase ∧
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 14 →
      nextBase ≤ 6 ∧ nextBase ≠ 2 ∧ (U) ((j) + 1) = nextBase + 3 ∧
      carry (P) ((W) - ((j) + 1)) = 0) ∧
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 15 →
      (nextBase = 6 ∧ (U) ((j) + 1) = 9 ∧ (P) ((j) + 1) = 8 ∧ carry (P) ((W) - ((j) + 1)) = 0) ∨
      (nextBase = 7 ∧ (U) ((j) + 1) = 10 ∧ (P) ((j) + 1) = 9 ∧ carry (P) ((W) - ((j) + 1)) = 0) ∨
      (nextBase = 7 ∧ (U) ((j) + 1) = 11 ∧ (P) ((j) + 1) = 9 ∧ carry (P) ((W) - ((j) + 1)) = 1)))) ∧
        (∀ k, 39 ≤ k → k < j → ((((A)) ((k)) = 9 ∧ carry ((A)) (((k)) + 1) = 0 ∧ carry ((A)) (((V)) - ((k))) = 1) ∧ (P) (k) = 9 ∧ carry (P) ((k) + 1) = 1 ∧
  carry (P) ((W) - ((k) + 1)) = 0 ∧
  (U) (k) = 9 ∧ (nextColumns ((U)) ((L))) (k) = 9 ∧ (nextColumns (nextColumns ((U)) ((L))) ((L))) (k) = 9 ∧ (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (k) = 9 ∧
  carry (U) (k) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (k) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (k) = 1 ∧
  carry (U) ((L) - ((k) + 1)) = 1 ∧
  carry ((nextColumns ((U)) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((k))) = 1 ∧ nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((k)) = 9 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((k)) = 1) ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) (k) = 1)) ∧
        (((A) (40) = 9 ∧ carry (A) ((40) + 1) = 0 ∧ carry (A) ((V) - (40)) = 1) → 40 < j))) ∧
    ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 30 = 9 → U 31 = 9 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 32 = 18 → U 33 = 12 →
      (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 34 = 18 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ ((((A)) ((j)) = ((base)) + 9 * carry ((A)) (((V)) - ((j))) ∧ carry ((A)) (((j)) + 1) = carry ((A)) (((V)) - ((j)))) ∧ ((base) = 2 ∨ (base) = 3 ∨ (base) = 5) ∧
  (P) (j) + 1 = (base) ∧ (U) (j) = (base) + 9 ∧ (A) (j) = (U) (j) ∧
  carry (A) ((j) + 1) = 1 ∧ carry (A) ((V) - (j)) = 1 ∧ carry (P) ((j) + 1) = 0 ∧
  carry (U) (j) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (j) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (j) = 1 ∧
  carry (U) ((L) - (j)) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((L) - (j)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - (j)) = 0 ∧
  (((((U) (j))) = 9 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 5 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 11 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 2 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 6 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 14 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 1) ∨
  ((((U) (j))) = 11 ∧ (((nextColumns ((U)) ((L))) (j))) = 3 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 7 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 15 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 12 ∧ (((nextColumns ((U)) ((L))) (j))) = 4 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0) ∨
  ((((U) (j))) = 14 ∧ (((nextColumns ((U)) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns ((U)) ((L))) ((L))) (j))) = 9 ∧ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j))) = 9 ∧ ((carry (U) ((L) - ((j) + 1)))) = 1 ∧ ((carry ((nextColumns ((U)) ((L)))) ((L) - ((j) + 1)))) = 0 ∧ ((carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((j) + 1)))) = 0)) ∧
  (U) (j) ≠ 9 ∧ (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((j))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((j)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((j)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) ((j)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - ((j))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((j)) = 16)) ∧ (j) + 2 < (V) ∧
  (∃ nextBase, nextBase ≤ 9 ∧ (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧
    (P) ((j) + 1) = (base) + nextBase) ∧
  ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 9 → (carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - (((j) + 1))) = 1 ∧
  nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) (((j) + 1)) = (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((j) + 1)) = 1 ∧
  carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) (((L)) + 1)) (((j) + 1)) = 1 ∧
  carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((((L)) + 1) - (((j) + 1))) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 9 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 10 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 11 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 14 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 15 ∨ (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((j) + 1)) = 16)))) ∧
        (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
          ((A) ((j + 1)) = (nextBase) + 9 * carry (A) ((V) - ((j + 1))) ∧ carry (A) (((j + 1)) + 1) = carry (A) ((V) - ((j + 1)))) ∧ P (j + 1) = base + nextBase) ∧
        (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j ≠ 11 ∧
        (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 14 ∨ (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 15) → ((base) = 2 ∧ (P) (j) = 1 ∧ (A) (j) = 11 ∧ (j) + 2 < (V) ∧
  carry (U) ((j) + 1) = 1 ∧ carry ((nextColumns ((U)) ((L)))) ((j) + 1) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((j) + 1) = 0 ∧
  carry ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) ((j) + 1) = 1 ∧
  carry (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((j) + 1) = 0 ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) ((j) + 1) = 1 ∧
  nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1) (j) =
    2 * ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) % 10) + 1 + carry (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) (((L) + 1) - ((j) + 1)) ∧
  nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L) ((j) + 1) =
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) ((j) + 1) + 1) % 10 + (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) % 10 + carry ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) ((L) - ((j) + 1)) ∧
  (P) ((j) + 1) ≤ 9 ∧ carry (P) ((j) + 2) = 0 ∧
  ∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
    (((A)) (((j) + 1)) = (nextBase) + 9 * carry ((A)) (((V)) - (((j) + 1))) ∧ carry ((A)) ((((j) + 1)) + 1) = carry ((A)) (((V)) - (((j) + 1)))) ∧ (P) ((j) + 1) = 2 + nextBase ∧
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 14 →
      nextBase ≤ 6 ∧ nextBase ≠ 2 ∧ (U) ((j) + 1) = nextBase + 3 ∧
      carry (P) ((W) - ((j) + 1)) = 0) ∧
    ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (j) = 15 →
      (nextBase = 6 ∧ (U) ((j) + 1) = 9 ∧ (P) ((j) + 1) = 8 ∧ carry (P) ((W) - ((j) + 1)) = 0) ∨
      (nextBase = 7 ∧ (U) ((j) + 1) = 10 ∧ (P) ((j) + 1) = 9 ∧ carry (P) ((W) - ((j) + 1)) = 0) ∨
      (nextBase = 7 ∧ (U) ((j) + 1) = 11 ∧ (P) ((j) + 1) = 9 ∧ carry (P) ((W) - ((j) + 1)) = 1)))) ∧
        (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 14 ∨ (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) j = 15) →
          (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) (j + 1) = 9 → (nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)) (j + 2) = 9 →
          ∃ b, ((b) ≤ 1 ∧ (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((j + 2)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((j + 2)) = 1 ∧ carry (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((L) - ((j + 2))) = (b) ∧
  nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L) ((j + 2)) = (9 + (b)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L)) ((j + 2)) = 0 ∧
  ((b) = 0 → carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L)) ((L) + 1)) ((j + 2)) = 1)) ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) L) (L + 1)) (j + 2) = 1 ∧
      ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) (j + 3) ≠ 3 ∧ ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) (j + 3) ≠ 8 ∧
      ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) (j + 3) ≠ 12 ∧ ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) (j + 3) ≠ 17 ∧
      (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) (j + 3) = 9 →
        ((b) ≤ 1 ∧ (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((j + 3)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((j + 3)) = 1 ∧ carry (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) ((L) - ((j + 3))) = (b) ∧
  nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L) ((j + 3)) = (9 + (b)) % 10 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L)) ((j + 3)) = 0 ∧
  ((b) = 0 → carry (nextColumns (nextColumns (((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L)))) (L)) ((L) + 1)) ((j + 3)) = 1)) ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns (U) (L)) (L)) (L))) L) (L + 1)) (j + 3) = 1 - b)) ∧
        (∀ k, 39 ≤ k → k < j → ((((A)) ((k)) = 9 ∧ carry ((A)) (((k)) + 1) = 0 ∧ carry ((A)) (((V)) - ((k))) = 1) ∧ (P) (k) = 9 ∧ carry (P) ((k) + 1) = 1 ∧
  carry (P) ((W) - ((k) + 1)) = 0 ∧
  (U) (k) = 9 ∧ (nextColumns ((U)) ((L))) (k) = 9 ∧ (nextColumns (nextColumns ((U)) ((L))) ((L))) (k) = 9 ∧ (nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))) (k) = 9 ∧
  carry (U) (k) = 0 ∧ carry ((nextColumns ((U)) ((L)))) (k) = 1 ∧ carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) (k) = 1 ∧
  carry (U) ((L) - ((k) + 1)) = 1 ∧
  carry ((nextColumns ((U)) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  carry ((nextColumns (nextColumns ((U)) ((L))) ((L)))) ((L) - ((k) + 1)) = 0 ∧
  ((((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 9 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((k)) = 0 ∧ carry (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) (((L)) - ((k))) = 1 ∧ nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L)) ((k)) = 9 ∧ carry (nextColumns (((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L))))) ((L))) ((k)) = 1) ∧
  carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns ((U)) ((L))) ((L))) ((L)))) (L)) ((L) + 1)) (k) = 1)) ∧
        (((A) (40) = 9 ∧ carry (A) ((40) + 1) = 0 ∧ carry (A) ((V) - (40)) = 1) → 40 < j)) := by
  cap_projection180_mark "008_BEFORE_SOURCE_RESULT_APPLICATION"
  have checkedSourceResult :=
    P196.Research.NormalSixteenHighBoundaryComplementaryEntry.same_u26_nine_one_nine_high_two_nines_enter_complementary A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  cap_projection180_mark "009_AFTER_SOURCE_RESULT_APPLICATION"
  cap_projection180_mark "010_BEFORE_CONJUNCTION_01"
  refine ⟨?_, ?_⟩
  cap_projection180_mark "011_AFTER_CONJUNCTION_01"
  · cap_projection180_mark "012_BEFORE_CONJUNCTION_02"
    refine ⟨?_, ?_⟩
    cap_projection180_mark "013_AFTER_CONJUNCTION_02"
    · cap_projection180_mark "014_BEFORE_CONJUNCTION_03"
      refine ⟨?_, ?_⟩
      cap_projection180_mark "015_AFTER_CONJUNCTION_03"
      · cap_projection180_mark "016_BEFORE_CONJUNCTION_04"
        refine ⟨?_, ?_⟩
        cap_projection180_mark "017_AFTER_CONJUNCTION_04"
        · cap_projection180_mark "018_BEFORE_CONJUNCTION_05"
          refine ⟨?_, ?_⟩
          cap_projection180_mark "019_AFTER_CONJUNCTION_05"
          · cap_projection180_mark "020_BEFORE_CONJUNCTION_06"
            refine ⟨?_, ?_⟩
            cap_projection180_mark "021_AFTER_CONJUNCTION_06"
            · cap_projection180_mark "022_BEFORE_CONJUNCTION_07"
              refine ⟨?_, ?_⟩
              cap_projection180_mark "023_AFTER_CONJUNCTION_07"
              · cap_projection180_mark "024_BEFORE_CONJUNCTION_08"
                refine ⟨?_, ?_⟩
                cap_projection180_mark "025_AFTER_CONJUNCTION_08"
                · cap_projection180_mark "026_BEFORE_CONJUNCTION_09"
                  refine ⟨?_, ?_⟩
                  cap_projection180_mark "027_AFTER_CONJUNCTION_09"
                  · cap_projection180_mark "028_BEFORE_CONJUNCTION_10"
                    refine ⟨?_, ?_⟩
                    cap_projection180_mark "029_AFTER_CONJUNCTION_10"
                    · cap_projection180_mark "030_BEFORE_CONJUNCTION_11"
                      refine ⟨?_, ?_⟩
                      cap_projection180_mark "031_AFTER_CONJUNCTION_11"
                      · cap_projection180_mark "032_BEFORE_CONJUNCTION_12"
                        refine ⟨?_, ?_⟩
                        cap_projection180_mark "033_AFTER_CONJUNCTION_12"
                        · cap_projection180_mark "034_BEFORE_CONJUNCTION_13"
                          refine ⟨?_, ?_⟩
                          cap_projection180_mark "035_AFTER_CONJUNCTION_13"
                          · cap_projection180_mark "036_BEFORE_CONJUNCTION_14"
                            refine ⟨?_, ?_⟩
                            cap_projection180_mark "037_AFTER_CONJUNCTION_14"
                            · cap_projection180_mark "038_BEFORE_CONJUNCTION_15"
                              refine ⟨?_, ?_⟩
                              cap_projection180_mark "039_AFTER_CONJUNCTION_15"
                              · cap_projection180_mark "040_BEFORE_CONJUNCTION_16"
                                refine ⟨?_, ?_⟩
                                cap_projection180_mark "041_AFTER_CONJUNCTION_16"
                                · cap_projection180_mark "042_BEFORE_CONJUNCTION_17"
                                  refine ⟨?_, ?_⟩
                                  cap_projection180_mark "043_AFTER_CONJUNCTION_17"
                                  · cap_projection180_mark "044_BEFORE_CONJUNCTION_18"
                                    refine ⟨?_, ?_⟩
                                    cap_projection180_mark "045_AFTER_CONJUNCTION_18"
                                    · cap_projection180_mark "046_BEFORE_CONJUNCTION_19"
                                      refine ⟨?_, ?_⟩
                                      cap_projection180_mark "047_AFTER_CONJUNCTION_19"
                                      · cap_projection180_mark "048_BEFORE_CONJUNCTION_20"
                                        refine ⟨?_, ?_⟩
                                        cap_projection180_mark "049_AFTER_CONJUNCTION_20"
                                        · cap_projection180_mark "050_BEFORE_CONJUNCTION_21"
                                          refine ⟨?_, ?_⟩
                                          cap_projection180_mark "051_AFTER_CONJUNCTION_21"
                                          · cap_projection180_mark "052_BEFORE_CONJUNCTION_22"
                                            refine ⟨?_, ?_⟩
                                            cap_projection180_mark "053_AFTER_CONJUNCTION_22"
                                            · cap_projection180_mark "054_BEFORE_CONJUNCTION_23"
                                              refine ⟨?_, ?_⟩
                                              cap_projection180_mark "055_AFTER_CONJUNCTION_23"
                                              · cap_projection180_mark "056_BEFORE_CONJUNCTION_24"
                                                refine ⟨?_, ?_⟩
                                                cap_projection180_mark "057_AFTER_CONJUNCTION_24"
                                                · cap_projection180_mark "058_BEFORE_CONJUNCTION_25"
                                                  refine ⟨?_, ?_⟩
                                                  cap_projection180_mark "059_AFTER_CONJUNCTION_25"
                                                  · cap_projection180_mark "060_BEFORE_CONJUNCTION_26"
                                                    refine ⟨?_, ?_⟩
                                                    cap_projection180_mark "061_AFTER_CONJUNCTION_26"
                                                    · cap_projection180_mark "062_BEFORE_CONJUNCTION_27"
                                                      refine ⟨?_, ?_⟩
                                                      cap_projection180_mark "063_AFTER_CONJUNCTION_27"
                                                      · cap_projection180_mark "064_BEFORE_CONJUNCTION_28"
                                                        refine ⟨?_, ?_⟩
                                                        cap_projection180_mark "065_AFTER_CONJUNCTION_28"
                                                        · cap_projection180_mark "066_BEFORE_CONJUNCTION_29"
                                                          refine ⟨?_, ?_⟩
                                                          cap_projection180_mark "067_AFTER_CONJUNCTION_29"
                                                          · cap_projection180_mark "068_BEFORE_CONJUNCTION_30"
                                                            refine ⟨?_, ?_⟩
                                                            cap_projection180_mark "069_AFTER_CONJUNCTION_30"
                                                            · cap_projection180_mark "070_BEFORE_PROJECTION_01"
                                                              exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
                                                              cap_projection180_mark "071_AFTER_PROJECTION_01"
                                                            · cap_projection180_mark "072_BEFORE_PROJECTION_02"
                                                              exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                              cap_projection180_mark "073_AFTER_PROJECTION_02"
                                                          · cap_projection180_mark "074_BEFORE_PROJECTION_03"
                                                            exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                            cap_projection180_mark "075_AFTER_PROJECTION_03"
                                                        · cap_projection180_mark "076_BEFORE_PROJECTION_04"
                                                          exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                          cap_projection180_mark "077_AFTER_PROJECTION_04"
                                                      · cap_projection180_mark "078_BEFORE_PROJECTION_05"
                                                        exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                        cap_projection180_mark "079_AFTER_PROJECTION_05"
                                                    · cap_projection180_mark "080_BEFORE_PROJECTION_06"
                                                      exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                      cap_projection180_mark "081_AFTER_PROJECTION_06"
                                                  · cap_projection180_mark "082_BEFORE_PROJECTION_07"
                                                    exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                    cap_projection180_mark "083_AFTER_PROJECTION_07"
                                                · cap_projection180_mark "084_BEFORE_PROJECTION_08"
                                                  exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                  cap_projection180_mark "085_AFTER_PROJECTION_08"
                                              · cap_projection180_mark "086_BEFORE_PROJECTION_09"
                                                exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                                cap_projection180_mark "087_AFTER_PROJECTION_09"
                                            · cap_projection180_mark "088_BEFORE_PROJECTION_10"
                                              exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                              cap_projection180_mark "089_AFTER_PROJECTION_10"
                                          · cap_projection180_mark "090_BEFORE_PROJECTION_11"
                                            exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                            cap_projection180_mark "091_AFTER_PROJECTION_11"
                                        · cap_projection180_mark "092_BEFORE_PROJECTION_12"
                                          exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                          cap_projection180_mark "093_AFTER_PROJECTION_12"
                                      · cap_projection180_mark "094_BEFORE_PROJECTION_13"
                                        exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                        cap_projection180_mark "095_AFTER_PROJECTION_13"
                                    · cap_projection180_mark "096_BEFORE_PROJECTION_14"
                                      exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                      cap_projection180_mark "097_AFTER_PROJECTION_14"
                                  · cap_projection180_mark "098_BEFORE_PROJECTION_15"
                                    exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                    cap_projection180_mark "099_AFTER_PROJECTION_15"
                                · cap_projection180_mark "100_BEFORE_PROJECTION_16"
                                  exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                  cap_projection180_mark "101_AFTER_PROJECTION_16"
                              · cap_projection180_mark "102_BEFORE_PROJECTION_17"
                                exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                                cap_projection180_mark "103_AFTER_PROJECTION_17"
                            · cap_projection180_mark "104_BEFORE_PROJECTION_18"
                              exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.1.2
                              cap_projection180_mark "105_AFTER_PROJECTION_18"
                          · cap_projection180_mark "106_BEFORE_PROJECTION_19"
                            exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.1.2
                            cap_projection180_mark "107_AFTER_PROJECTION_19"
                        · cap_projection180_mark "108_BEFORE_PROJECTION_20"
                          exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.1.2
                          cap_projection180_mark "109_AFTER_PROJECTION_20"
                      · cap_projection180_mark "110_BEFORE_PROJECTION_21"
                        exact checkedSourceResult.1.1.1.1.1.1.1.1.1.1.2
                        cap_projection180_mark "111_AFTER_PROJECTION_21"
                    · cap_projection180_mark "112_BEFORE_PROJECTION_22"
                      exact checkedSourceResult.1.1.1.1.1.1.1.1.1.2
                      cap_projection180_mark "113_AFTER_PROJECTION_22"
                  · cap_projection180_mark "114_BEFORE_PROJECTION_23"
                    exact checkedSourceResult.1.1.1.1.1.1.1.1.2
                    cap_projection180_mark "115_AFTER_PROJECTION_23"
                · cap_projection180_mark "116_BEFORE_PROJECTION_24"
                  exact checkedSourceResult.1.1.1.1.1.1.1.2
                  cap_projection180_mark "117_AFTER_PROJECTION_24"
              · cap_projection180_mark "118_BEFORE_PROJECTION_25"
                exact checkedSourceResult.1.1.1.1.1.1.2
                cap_projection180_mark "119_AFTER_PROJECTION_25"
            · cap_projection180_mark "120_BEFORE_PROJECTION_26"
              exact checkedSourceResult.1.1.1.1.1.2
              cap_projection180_mark "121_AFTER_PROJECTION_26"
          · cap_projection180_mark "122_BEFORE_PROJECTION_27"
            exact checkedSourceResult.1.1.1.1.2
            cap_projection180_mark "123_AFTER_PROJECTION_27"
        · cap_projection180_mark "124_BEFORE_PROJECTION_28"
          exact checkedSourceResult.1.1.1.2
          cap_projection180_mark "125_AFTER_PROJECTION_28"
      · cap_projection180_mark "126_BEFORE_PROJECTION_29"
        exact checkedSourceResult.1.1.2
        cap_projection180_mark "127_AFTER_PROJECTION_29"
    · cap_projection180_mark "128_BEFORE_PROJECTION_30"
      exact checkedSourceResult.1.2
      cap_projection180_mark "129_AFTER_PROJECTION_30"
  · cap_projection180_mark "130_BEFORE_PROJECTION_31"
    exact checkedSourceResult.2
    cap_projection180_mark "131_AFTER_PROJECTION_31"

#eval IO.FS.writeFile "projection180_markers/132_AFTER_LITERAL_51.txt" "132_AFTER_LITERAL_51\n"
#eval IO.FS.writeFile "projection180_markers/133_BEFORE_AXIOM_QUERIES.txt" "133_BEFORE_AXIOM_QUERIES\n"
#print axioms literal_high_future_nine_keeps_lower_one
#print axioms literal_high_future_two_nines_enter_complementary
#print axioms literal_same_u26_nine_one_nine_high_two_nines_enter_complementary
#eval IO.FS.writeFile "projection180_markers/134_AFTER_AXIOM_QUERIES.txt" "134_AFTER_AXIOM_QUERIES\n"
end P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit
