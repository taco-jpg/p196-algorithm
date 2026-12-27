import P196.Foundations.LychrelDigitSums

/- Uniform symbolic centered-family transition certificate. Every interval proof is
   over arbitrary cut >= 13. The discovery and interval DATA are provenance only;
   Lean proves the actual carries and nextColumns identities independently. -/

namespace P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile
open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

private def startWord (cut a b i : Nat) : Nat :=
  if i < 1 then 18 else
  if i < 2 then 16 else
  if i < 3 then 13 else
  if i < 4 then 5 else
  if i < 5 then a else
  if i < 6 then b else
  if i < cut then 9 else
  if i < cut + 1 then 16 else
  if i < 2 * cut - 5 then 9 else
  if i < 2 * cut - 4 then b else
  if i < 2 * cut - 3 then a else
  if i < 2 * cut - 2 then 5 else
  if i < 2 * cut - 1 then 13 else
  if i < 2 * cut then 16 else
  if i < 2 * cut + 1 then 18 else
  0

private def word_F_8_6 (cut i : Nat) : Nat := startWord cut 8 6 i

private def trace_F_8_6 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 4 then 1 else
  if i < cut + 1 then 0 else
  if i < 2 * cut - 4 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut + 2 then 1 else
  0

private def word_A_6 (cut i : Nat) : Nat :=
  if i < 1 then 9 else
  if i < 2 then 16 else
  if i < 3 then 11 else
  if i < 4 then 9 else
  if i < 5 then 13 else
  if i < 6 then 14 else
  if i < 7 then 16 else
  if i < cut then 9 else
  if i < cut + 2 then 6 else
  if i < 2 * cut - 5 then 9 else
  if i < 2 * cut - 4 then 16 else
  if i < 2 * cut - 3 then 14 else
  if i < 2 * cut - 2 then 13 else
  if i < 2 * cut - 1 then 9 else
  if i < 2 * cut then 11 else
  if i < 2 * cut + 1 then 16 else
  if i < 2 * cut + 2 then 9 else
  0

private def trace_A_6 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < cut + 1 then 1 else
  if i < 2 * cut - 4 then 0 else
  if i < 2 * cut + 3 then 1 else
  0

private def word_E_6 (cut i : Nat) : Nat :=
  if i < 1 then 10 else
  if i < 2 then 6 else
  if i < 3 then 9 else
  if i < 4 then 2 else
  if i < 5 then 4 else
  if i < 6 then 9 else
  if i < 7 then 12 else
  if i < 8 then 6 else
  if i < cut then 9 else
  if i < cut + 1 then 16 else
  if i < cut + 2 then 12 else
  if i < cut + 3 then 16 else
  if i < 2 * cut - 5 then 9 else
  if i < 2 * cut - 4 then 6 else
  if i < 2 * cut - 3 then 12 else
  if i < 2 * cut - 2 then 9 else
  if i < 2 * cut - 1 then 4 else
  if i < 2 * cut then 2 else
  if i < 2 * cut + 1 then 9 else
  if i < 2 * cut + 2 then 6 else
  if i < 2 * cut + 3 then 10 else
  0

private def trace_E_6 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 2 then 1 else
  if i < 7 then 0 else
  if i < 8 then 1 else
  if i < cut + 1 then 0 else
  if i < 2 * cut - 4 then 1 else
  if i < 2 * cut - 3 then 0 else
  if i < 2 * cut - 1 then 1 else
  if i < 2 * cut + 3 then 0 else
  if i < 2 * cut + 4 then 1 else
  0

private def word_D_6 (cut i : Nat) : Nat :=
  if i < 1 then 1 else
  if i < 2 then 7 else
  if i < 3 then 15 else
  if i < 4 then 11 else
  if i < 5 then 6 else
  if i < 6 then 14 else
  if i < 7 then 2 else
  if i < 8 then 9 else
  if i < 9 then 16 else
  if i < cut then 9 else
  if i < cut + 1 then 6 else
  if i < cut + 3 then 10 else
  if i < cut + 4 then 6 else
  if i < 2 * cut - 5 then 9 else
  if i < 2 * cut - 4 then 16 else
  if i < 2 * cut - 3 then 9 else
  if i < 2 * cut - 2 then 2 else
  if i < 2 * cut - 1 then 14 else
  if i < 2 * cut then 6 else
  if i < 2 * cut + 1 then 11 else
  if i < 2 * cut + 2 then 15 else
  if i < 2 * cut + 3 then 7 else
  if i < 2 * cut + 4 then 1 else
  0

private def trace_D_6 (cut i : Nat) : Nat :=
  if i < 3 then 0 else
  if i < 5 then 1 else
  if i < 6 then 0 else
  if i < 7 then 1 else
  if i < 9 then 0 else
  if i < cut + 1 then 1 else
  if i < cut + 2 then 0 else
  if i < cut + 4 then 1 else
  if i < 2 * cut - 4 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut then 1 else
  if i < 2 * cut + 1 then 0 else
  if i < 2 * cut + 3 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_U_6 (cut i : Nat) : Nat :=
  if i < 1 then 2 else
  if i < 2 then 15 else
  if i < 3 then 11 else
  if i < 4 then 3 else
  if i < 5 then 14 else
  if i < 6 then 8 else
  if i < 7 then 6 else
  if i < 8 then 9 else
  if i < 9 then 12 else
  if i < cut then 9 else
  if i < cut + 1 then 14 else
  if i < cut + 3 then 1 else
  if i < cut + 4 then 14 else
  if i < 2 * cut - 5 then 9 else
  if i < 2 * cut - 4 then 12 else
  if i < 2 * cut - 3 then 9 else
  if i < 2 * cut - 2 then 6 else
  if i < 2 * cut - 1 then 8 else
  if i < 2 * cut then 14 else
  if i < 2 * cut + 1 then 3 else
  if i < 2 * cut + 2 then 11 else
  if i < 2 * cut + 3 then 15 else
  if i < 2 * cut + 4 then 2 else
  0

private def trace_U_6 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < 4 then 1 else
  if i < 5 then 0 else
  if i < 6 then 1 else
  if i < 9 then 0 else
  if i < cut + 2 then 1 else
  if i < cut + 4 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut then 0 else
  if i < 2 * cut + 1 then 1 else
  if i < 2 * cut + 2 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_R_6 (cut i : Nat) : Nat :=
  if i < 1 then 5 else
  if i < 2 then 11 else
  if i < 3 then 3 else
  if i < 5 then 8 else
  if i < 6 then 17 else
  if i < 7 then 13 else
  if i < 8 then 9 else
  if i < 9 then 5 else
  if i < cut then 0 else
  if i < cut + 1 then 9 else
  if i < cut + 3 then 3 else
  if i < cut + 4 then 9 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 5 else
  if i < 2 * cut - 3 then 9 else
  if i < 2 * cut - 2 then 13 else
  if i < 2 * cut - 1 then 17 else
  if i < 2 * cut + 1 then 8 else
  if i < 2 * cut + 2 then 3 else
  if i < 2 * cut + 3 then 11 else
  if i < 2 * cut + 4 then 5 else
  0

private def trace_R_6 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < 3 then 1 else
  if i < 6 then 0 else
  if i < 9 then 1 else
  if i < 2 * cut - 2 then 0 else
  if i < 2 * cut then 1 else
  if i < 2 * cut + 3 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_Q_6 (cut i : Nat) : Nat :=
  if i < 1 then 11 else
  if i < 2 then 2 else
  if i < 3 then 7 else
  if i < 4 then 16 else
  if i < 5 then 17 else
  if i < 6 then 15 else
  if i < 7 then 7 else
  if i < 8 then 9 else
  if i < 9 then 11 else
  if i < cut then 0 else
  if i < cut + 1 then 18 else
  if i < cut + 3 then 6 else
  if i < cut + 4 then 18 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 11 else
  if i < 2 * cut - 3 then 9 else
  if i < 2 * cut - 2 then 7 else
  if i < 2 * cut - 1 then 15 else
  if i < 2 * cut then 17 else
  if i < 2 * cut + 1 then 16 else
  if i < 2 * cut + 2 then 7 else
  if i < 2 * cut + 3 then 2 else
  if i < 2 * cut + 4 then 11 else
  0

private def trace_Q_6 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 2 then 1 else
  if i < 4 then 0 else
  if i < 7 then 1 else
  if i < 9 then 0 else
  if i < 10 then 1 else
  if i < cut + 1 then 0 else
  if i < cut + 2 then 1 else
  if i < cut + 4 then 0 else
  if i < cut + 5 then 1 else
  if i < 2 * cut - 4 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut + 2 then 1 else
  if i < 2 * cut + 4 then 0 else
  if i < 2 * cut + 5 then 1 else
  0

private def word_S_6 (cut i : Nat) : Nat :=
  if i < 1 then 2 else
  if i < 2 then 4 else
  if i < 3 then 9 else
  if i < 4 then 14 else
  if i < 5 then 15 else
  if i < 6 then 14 else
  if i < 7 then 13 else
  if i < 8 then 17 else
  if i < 9 then 1 else
  if i < 10 then 2 else
  if i < cut then 0 else
  if i < cut + 1 then 9 else
  if i < cut + 2 then 15 else
  if i < cut + 3 then 12 else
  if i < cut + 4 then 15 else
  if i < cut + 5 then 9 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 2 else
  if i < 2 * cut - 3 then 1 else
  if i < 2 * cut - 2 then 17 else
  if i < 2 * cut - 1 then 13 else
  if i < 2 * cut then 14 else
  if i < 2 * cut + 1 then 15 else
  if i < 2 * cut + 2 then 14 else
  if i < 2 * cut + 3 then 9 else
  if i < 2 * cut + 4 then 4 else
  if i < 2 * cut + 5 then 2 else
  0

private def trace_S_6 (cut i : Nat) : Nat :=
  if i < 4 then 0 else
  if i < 9 then 1 else
  if i < cut + 2 then 0 else
  if i < cut + 6 then 1 else
  if i < 2 * cut - 2 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 6 then 0 else
  0

private def word_F_8_15 (cut i : Nat) : Nat := startWord cut 8 15 i

private def trace_F_8_15 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 4 then 1 else
  if i < 6 then 0 else
  if i < 2 * cut - 3 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut + 2 then 1 else
  0

private def word_A_15 (cut i : Nat) : Nat :=
  if i < 1 then 9 else
  if i < 2 then 16 else
  if i < 3 then 11 else
  if i < 4 then 9 else
  if i < 5 then 13 else
  if i < 6 then 14 else
  if i < 7 then 6 else
  if i < cut then 0 else
  if i < cut + 2 then 7 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 6 else
  if i < 2 * cut - 3 then 14 else
  if i < 2 * cut - 2 then 13 else
  if i < 2 * cut - 1 then 9 else
  if i < 2 * cut then 11 else
  if i < 2 * cut + 1 then 16 else
  if i < 2 * cut + 2 then 9 else
  0

private def trace_A_15 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < 7 then 1 else
  if i < 2 * cut - 3 then 0 else
  if i < 2 * cut + 3 then 1 else
  0

private def word_E_15 (cut i : Nat) : Nat :=
  if i < 1 then 10 else
  if i < 2 then 6 else
  if i < 3 then 9 else
  if i < 4 then 2 else
  if i < 5 then 4 else
  if i < 6 then 9 else
  if i < 7 then 11 else
  if i < 8 then 6 else
  if i < cut then 0 else
  if i < cut + 1 then 7 else
  if i < cut + 2 then 14 else
  if i < cut + 3 then 7 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 6 else
  if i < 2 * cut - 3 then 11 else
  if i < 2 * cut - 2 then 9 else
  if i < 2 * cut - 1 then 4 else
  if i < 2 * cut then 2 else
  if i < 2 * cut + 1 then 9 else
  if i < 2 * cut + 2 then 6 else
  if i < 2 * cut + 3 then 10 else
  0

private def trace_E_15 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 2 then 1 else
  if i < 7 then 0 else
  if i < 8 then 1 else
  if i < cut + 2 then 0 else
  if i < cut + 3 then 1 else
  if i < 2 * cut - 3 then 0 else
  if i < 2 * cut - 1 then 1 else
  if i < 2 * cut + 3 then 0 else
  if i < 2 * cut + 4 then 1 else
  0

private def word_D_15 (cut i : Nat) : Nat :=
  if i < 1 then 1 else
  if i < 2 then 7 else
  if i < 3 then 15 else
  if i < 4 then 11 else
  if i < 5 then 6 else
  if i < 6 then 14 else
  if i < 7 then 1 else
  if i < 8 then 8 else
  if i < 9 then 6 else
  if i < cut then 0 else
  if i < cut + 1 then 7 else
  if i < cut + 3 then 12 else
  if i < cut + 4 then 7 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 6 else
  if i < 2 * cut - 3 then 8 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 14 else
  if i < 2 * cut then 6 else
  if i < 2 * cut + 1 then 11 else
  if i < 2 * cut + 2 then 15 else
  if i < 2 * cut + 3 then 7 else
  if i < 2 * cut + 4 then 1 else
  0

private def trace_D_15 (cut i : Nat) : Nat :=
  if i < 3 then 0 else
  if i < 5 then 1 else
  if i < 6 then 0 else
  if i < 7 then 1 else
  if i < cut + 2 then 0 else
  if i < cut + 4 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut then 1 else
  if i < 2 * cut + 1 then 0 else
  if i < 2 * cut + 3 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_U_15 (cut i : Nat) : Nat :=
  if i < 1 then 2 else
  if i < 2 then 15 else
  if i < 3 then 11 else
  if i < 4 then 3 else
  if i < 5 then 14 else
  if i < 6 then 8 else
  if i < 7 then 3 else
  if i < 8 then 16 else
  if i < 9 then 12 else
  if i < cut then 0 else
  if i < cut + 1 then 15 else
  if i < cut + 3 then 5 else
  if i < cut + 4 then 15 else
  if i < 2 * cut - 5 then 0 else
  if i < 2 * cut - 4 then 12 else
  if i < 2 * cut - 3 then 16 else
  if i < 2 * cut - 2 then 3 else
  if i < 2 * cut - 1 then 8 else
  if i < 2 * cut then 14 else
  if i < 2 * cut + 1 then 3 else
  if i < 2 * cut + 2 then 11 else
  if i < 2 * cut + 3 then 15 else
  if i < 2 * cut + 4 then 2 else
  0

private def trace_U_15 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < 4 then 1 else
  if i < 5 then 0 else
  if i < 6 then 1 else
  if i < 8 then 0 else
  if i < 10 then 1 else
  if i < cut + 1 then 0 else
  if i < cut + 2 then 1 else
  if i < cut + 4 then 0 else
  if i < cut + 5 then 1 else
  if i < 2 * cut - 4 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut then 0 else
  if i < 2 * cut + 1 then 1 else
  if i < 2 * cut + 2 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_R_15 (cut i : Nat) : Nat :=
  if i < 1 then 5 else
  if i < 2 then 11 else
  if i < 3 then 3 else
  if i < 5 then 8 else
  if i < 6 then 17 else
  if i < 7 then 7 else
  if i < 8 then 13 else
  if i < 9 then 5 else
  if i < 10 then 1 else
  if i < cut - 1 then 0 else
  if i < cut then 1 else
  if i < cut + 1 then 10 else
  if i < cut + 3 then 11 else
  if i < cut + 4 then 10 else
  if i < cut + 5 then 1 else
  if i < 2 * cut - 6 then 0 else
  if i < 2 * cut - 5 then 1 else
  if i < 2 * cut - 4 then 5 else
  if i < 2 * cut - 3 then 13 else
  if i < 2 * cut - 2 then 7 else
  if i < 2 * cut - 1 then 17 else
  if i < 2 * cut + 1 then 8 else
  if i < 2 * cut + 2 then 3 else
  if i < 2 * cut + 3 then 11 else
  if i < 2 * cut + 4 then 5 else
  0

private def trace_R_15 (cut i : Nat) : Nat :=
  if i < 2 then 0 else
  if i < 3 then 1 else
  if i < 6 then 0 else
  if i < 7 then 1 else
  if i < 8 then 0 else
  if i < 9 then 1 else
  if i < cut + 1 then 0 else
  if i < cut + 5 then 1 else
  if i < 2 * cut - 3 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut then 1 else
  if i < 2 * cut + 3 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 5 then 0 else
  0

private def word_Q_15 (cut i : Nat) : Nat :=
  if i < 1 then 11 else
  if i < 2 then 2 else
  if i < 3 then 7 else
  if i < 4 then 16 else
  if i < 5 then 17 else
  if i < 6 then 14 else
  if i < 7 then 16 else
  if i < 8 then 6 else
  if i < 9 then 11 else
  if i < 10 then 2 else
  if i < cut - 1 then 0 else
  if i < cut then 3 else
  if i < cut + 1 then 1 else
  if i < cut + 3 then 4 else
  if i < cut + 4 then 1 else
  if i < cut + 5 then 3 else
  if i < 2 * cut - 6 then 0 else
  if i < 2 * cut - 5 then 2 else
  if i < 2 * cut - 4 then 11 else
  if i < 2 * cut - 3 then 6 else
  if i < 2 * cut - 2 then 16 else
  if i < 2 * cut - 1 then 14 else
  if i < 2 * cut then 17 else
  if i < 2 * cut + 1 then 16 else
  if i < 2 * cut + 2 then 7 else
  if i < 2 * cut + 3 then 2 else
  if i < 2 * cut + 4 then 11 else
  0

private def trace_Q_15 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 2 then 1 else
  if i < 4 then 0 else
  if i < 8 then 1 else
  if i < 9 then 0 else
  if i < 10 then 1 else
  if i < 2 * cut - 4 then 0 else
  if i < 2 * cut - 3 then 1 else
  if i < 2 * cut - 2 then 0 else
  if i < 2 * cut + 2 then 1 else
  if i < 2 * cut + 4 then 0 else
  if i < 2 * cut + 5 then 1 else
  0

private def word_S_15 (cut i : Nat) : Nat :=
  if i < 1 then 2 else
  if i < 2 then 4 else
  if i < 3 then 9 else
  if i < 4 then 14 else
  if i < 5 then 15 else
  if i < 6 then 13 else
  if i < 7 then 12 else
  if i < 8 then 13 else
  if i < 9 then 8 else
  if i < 10 then 4 else
  if i < 11 then 2 else
  if i < cut - 1 then 0 else
  if i < cut then 3 else
  if i < cut + 1 then 4 else
  if i < cut + 2 then 5 else
  if i < cut + 3 then 8 else
  if i < cut + 4 then 5 else
  if i < cut + 5 then 4 else
  if i < cut + 6 then 3 else
  if i < 2 * cut - 6 then 0 else
  if i < 2 * cut - 5 then 2 else
  if i < 2 * cut - 4 then 4 else
  if i < 2 * cut - 3 then 8 else
  if i < 2 * cut - 2 then 13 else
  if i < 2 * cut - 1 then 12 else
  if i < 2 * cut then 13 else
  if i < 2 * cut + 1 then 15 else
  if i < 2 * cut + 2 then 14 else
  if i < 2 * cut + 3 then 9 else
  if i < 2 * cut + 4 then 4 else
  if i < 2 * cut + 5 then 2 else
  0

private def trace_S_15 (cut i : Nat) : Nat :=
  if i < 4 then 0 else
  if i < 9 then 1 else
  if i < 2 * cut - 2 then 0 else
  if i < 2 * cut + 4 then 1 else
  if i < 2 * cut + 6 then 0 else
  0

private def word_F_17_6 (cut i : Nat) : Nat := startWord cut 17 6 i

private def trace_F_17_6 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 4 then 1 else
  if i < 5 then 0 else
  if i < 6 then 1 else
  if i < cut + 1 then 0 else
  if i < 2 * cut - 4 then 1 else
  if i < 2 * cut - 3 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut + 2 then 1 else
  0

private def word_F_17_15 (cut i : Nat) : Nat := startWord cut 17 15 i

private def trace_F_17_15 (cut i : Nat) : Nat :=
  if i < 1 then 0 else
  if i < 4 then 1 else
  if i < 5 then 0 else
  if i < 2 * cut - 2 then 1 else
  if i < 2 * cut - 1 then 0 else
  if i < 2 * cut + 2 then 1 else
  0

private theorem startWord_symmetric (cut a b i : Nat)
    (hCut : 13 ≤ cut) (hi : i < 2 * cut + 1) :
    startWord cut a b (2 * cut - i) = startWord cut a b i := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < cut
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut + 1
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < 2 * cut - 5
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < 2 * cut - 4
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 3
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 2
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 1
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut
  · simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [startWord, if_pos, if_neg] <;> decide

private theorem initial_agrees (f : Nat → Nat) (cut a b : Nat)
    (hf : Admissible (2 * cut + 1) f) (hCut : 13 ≤ cut)
    (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13)
    (h3 : f 3 = 5) (h4 : f 4 = a) (h5 : f 5 = b)
    (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9)
    (hCenter : f cut = 16) :
    ∀ i, i < 2 * cut + 1 → f i = startWord cut a b i := by
  have hLow : ∀ i, i ≤ cut → f i = startWord cut a b i := by
    intro i hi
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ (6 ≤ i ∧ i < cut) ∨ i = cut := by omega
    rcases hCases with h | h | h | h | h | h | h | h
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h0
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h1
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h2
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h3
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h4
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using h5
    · simpa (disch := omega) only [startWord, if_pos, if_neg] using hNine i h.1 h.2
    · subst i
      simpa (disch := omega) only [startWord, if_pos, if_neg] using hCenter
  intro i hi
  by_cases hLowI : i ≤ cut
  · exact hLow i hLowI
  have hReflect : 2 * cut + 1 - 1 - i = 2 * cut - i := by omega
  have hSymm := hf.2.2.2.1 i hi
  rw [hReflect] at hSymm
  calc
    f i = f (2 * cut - i) := hSymm
    _ = startWord cut a b (2 * cut - i) := hLow _ (by omega)
    _ = startWord cut a b i := startWord_symmetric cut a b i hCut hi

private def Matches (s : Nat × (Nat → Nat)) (L : Nat) (q : Nat → Nat) : Prop :=
  s.1 = L ∧ ∀ i, i < L → s.2 i = q i

private theorem next_agrees (s : Nat × (Nat → Nat)) (L : Nat) (q : Nat → Nat)
    (hWidth : s.1 = L) (hWord : ∀ i, i < L → s.2 i = q i) :
    nextWidth s.2 s.1 = nextWidth q L ∧
      ∀ i, i < nextWidth q L → nextColumns s.2 s.1 i = nextColumns q L i := by
  have hLast := carry_congr_upto s.2 q L hWord L (Nat.le_refl L)
  constructor
  · simp only [hWidth, nextWidth, hLast]
  · intro i hi
    rw [hWidth]
    by_cases hGrow : carry q L = 0
    · have hiL : i < L := by simpa only [nextWidth, hGrow, if_true] using hi
      have hrL : L - 1 - i < L := by omega
      simp only [nextColumns, hLast, hGrow, if_true, columnSum, reflected]
      rw [output_congr_upto s.2 q L hWord i hiL,
        output_congr_upto s.2 q L hWord (L - 1 - i) hrL]
    · simp only [nextColumns, hLast, hGrow, if_false, columnSum, reflected]
      rw [extended_congr_upto s.2 q L hWord i,
        extended_congr_upto s.2 q L hWord (L + 1 - 1 - i)]

private theorem advance_match (f : Nat → Nat) (L0 t L L' : Nat)
    (q r : Nat → Nat)
    (hMatch : Matches (iterPairs f L0 t) L q)
    (hWidth : nextWidth q L = L')
    (hNext : ∀ i, i < L' → nextColumns q L i = r i) :
    Matches (iterPairs f L0 (t + 1)) L' r := by
  obtain ⟨hw, hq⟩ := next_agrees (iterPairs f L0 t) L q hMatch.1 hMatch.2
  change nextWidth (iterPairs f L0 t).2 (iterPairs f L0 t).1 = L' ∧
    ∀ i, i < L' → nextColumns (iterPairs f L0 t).2 (iterPairs f L0 t).1 i = r i
  refine ⟨hw.trans hWidth, ?_⟩
  intro i hi
  exact (hq i (by simpa only [hWidth] using hi)).trans (hNext i hi)

private theorem matched_clock (s : Nat × (Nat → Nat)) (L g : Nat)
    (q : Nat → Nat) (hMatch : Matches s L q) (hLast : carry q L = g) :
    carry s.2 s.1 = g := by
  rw [hMatch.1]
  exact (carry_congr_upto s.2 q L hMatch.2 L (Nat.le_refl L)).trans hLast

private theorem matched_carry (s : Nat × (Nat → Nat)) (L i : Nat)
    (q : Nat → Nat) (hMatch : Matches s L q) (hi : i ≤ L) :
    carry s.2 i = carry q i :=
  carry_congr_upto s.2 q L hMatch.2 i hi

private theorem recurrence_F_8_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 1) :
    trace_F_8_6 cut (i + 1) = (word_F_8_6 cut i + trace_F_8_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < cut
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut + 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_8_6, trace_F_8_6, startWord, if_pos, if_neg] <;> decide

private theorem carry_F_8_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 1 → carry (word_F_8_6 cut) i = trace_F_8_6 cut i := by
  have hZero : trace_F_8_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_F_8_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 1 →
      trace_F_8_6 cut (i + 1) = (word_F_8_6 cut i + trace_F_8_6 cut i) / 10 :=
    fun i hi => recurrence_F_8_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_F_8_6 cut) (trace_F_8_6 cut) (2 * cut + 1) hZero hStep i hi).symm

private theorem last_F_8_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_F_8_6 cut) (2 * cut + 1) = 1 := by
  rw [carry_F_8_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_F_8_6, if_pos, if_neg]

private theorem width_F_8_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_F_8_6 cut) (2 * cut + 1) = 2 * cut + 2 := by
  simp only [nextWidth, last_F_8_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_F_8_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    nextColumns (word_F_8_6 cut) (2 * cut + 1) i = word_A_6 cut i := by
  have hLast := last_F_8_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 1 →
      output (word_F_8_6 cut) j = (word_F_8_6 cut j + trace_F_8_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_F_8_6 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_F_8_6 cut) (2 * cut + 1) j =
      if j < 2 * cut + 1 then (word_F_8_6 cut j + trace_F_8_6 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 1
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 1) + 1 - 1 - i = 2 * cut + 1 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 1 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_8_6, trace_F_8_6, word_A_6, startWord, if_pos, if_neg] <;> decide

private theorem recurrence_A_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    trace_A_6 cut (i + 1) = (word_A_6 cut i + trace_A_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_A_6, trace_A_6, if_pos, if_neg] <;> decide

private theorem carry_A_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 2 → carry (word_A_6 cut) i = trace_A_6 cut i := by
  have hZero : trace_A_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_A_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 2 →
      trace_A_6 cut (i + 1) = (word_A_6 cut i + trace_A_6 cut i) / 10 :=
    fun i hi => recurrence_A_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_A_6 cut) (trace_A_6 cut) (2 * cut + 2) hZero hStep i hi).symm

private theorem last_A_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_A_6 cut) (2 * cut + 2) = 1 := by
  rw [carry_A_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_A_6, if_pos, if_neg]

private theorem width_A_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_A_6 cut) (2 * cut + 2) = 2 * cut + 3 := by
  simp only [nextWidth, last_A_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_A_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 3) :
    nextColumns (word_A_6 cut) (2 * cut + 2) i = word_E_6 cut i := by
  have hLast := last_A_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 2 →
      output (word_A_6 cut) j = (word_A_6 cut j + trace_A_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_A_6 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_A_6 cut) (2 * cut + 2) j =
      if j < 2 * cut + 2 then (word_A_6 cut j + trace_A_6 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 2
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 2) + 1 - 1 - i = 2 * cut + 2 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 2 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 1
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 2
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 3
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 5
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 4
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 3
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 2
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 1
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut + 1
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut + 2
  · simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_A_6, trace_A_6, word_E_6, if_pos, if_neg] <;> decide

private theorem recurrence_E_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 3) :
    trace_E_6 cut (i + 1) = (word_E_6 cut i + trace_E_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 1
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 2
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 3
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 5
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 4
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 3
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 2
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 1
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut + 1
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut + 2
  · simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_E_6, trace_E_6, if_pos, if_neg] <;> decide

private theorem carry_E_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 3 → carry (word_E_6 cut) i = trace_E_6 cut i := by
  have hZero : trace_E_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_E_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 3 →
      trace_E_6 cut (i + 1) = (word_E_6 cut i + trace_E_6 cut i) / 10 :=
    fun i hi => recurrence_E_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_E_6 cut) (trace_E_6 cut) (2 * cut + 3) hZero hStep i hi).symm

private theorem last_E_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_E_6 cut) (2 * cut + 3) = 1 := by
  rw [carry_E_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_E_6, if_pos, if_neg]

private theorem width_E_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_E_6 cut) (2 * cut + 3) = 2 * cut + 4 := by
  simp only [nextWidth, last_E_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_E_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_E_6 cut) (2 * cut + 3) i = word_D_6 cut i := by
  have hLast := last_E_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 3 →
      output (word_E_6 cut) j = (word_E_6 cut j + trace_E_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_E_6 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_E_6 cut) (2 * cut + 3) j =
      if j < 2 * cut + 3 then (word_E_6 cut j + trace_E_6 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 3
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 3) + 1 - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 3 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_E_6, trace_E_6, word_D_6, if_pos, if_neg] <;> decide

private theorem recurrence_D_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_D_6 cut (i + 1) = (word_D_6 cut i + trace_D_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_D_6, trace_D_6, if_pos, if_neg] <;> decide

private theorem carry_D_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_D_6 cut) i = trace_D_6 cut i := by
  have hZero : trace_D_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_D_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_D_6 cut (i + 1) = (word_D_6 cut i + trace_D_6 cut i) / 10 :=
    fun i hi => recurrence_D_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_D_6 cut) (trace_D_6 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_D_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_D_6 cut) (2 * cut + 4) = 0 := by
  rw [carry_D_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_D_6, if_pos, if_neg]

private theorem width_D_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_D_6 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_D_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_D_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_D_6 cut) (2 * cut + 4) i = word_U_6 cut i := by
  have hLast := last_D_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_D_6 cut) j = (word_D_6 cut j + trace_D_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_D_6 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_D_6, trace_D_6, word_U_6, if_pos, if_neg] <;> decide

private theorem recurrence_U_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_U_6 cut (i + 1) = (word_U_6 cut i + trace_U_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_U_6, trace_U_6, if_pos, if_neg] <;> decide

private theorem carry_U_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_U_6 cut) i = trace_U_6 cut i := by
  have hZero : trace_U_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_U_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_U_6 cut (i + 1) = (word_U_6 cut i + trace_U_6 cut i) / 10 :=
    fun i hi => recurrence_U_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_U_6 cut) (trace_U_6 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_U_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_U_6 cut) (2 * cut + 4) = 0 := by
  rw [carry_U_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_U_6, if_pos, if_neg]

private theorem width_U_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_U_6 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_U_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_U_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_U_6 cut) (2 * cut + 4) i = word_R_6 cut i := by
  have hLast := last_U_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_U_6 cut) j = (word_U_6 cut j + trace_U_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_U_6 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_U_6, trace_U_6, word_R_6, if_pos, if_neg] <;> decide

private theorem recurrence_R_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_R_6 cut (i + 1) = (word_R_6 cut i + trace_R_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_R_6, trace_R_6, if_pos, if_neg] <;> decide

private theorem carry_R_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_R_6 cut) i = trace_R_6 cut i := by
  have hZero : trace_R_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_R_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_R_6 cut (i + 1) = (word_R_6 cut i + trace_R_6 cut i) / 10 :=
    fun i hi => recurrence_R_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_R_6 cut) (trace_R_6 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_R_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_R_6 cut) (2 * cut + 4) = 0 := by
  rw [carry_R_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_R_6, if_pos, if_neg]

private theorem width_R_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_R_6 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_R_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_R_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_R_6 cut) (2 * cut + 4) i = word_Q_6 cut i := by
  have hLast := last_R_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_R_6 cut) j = (word_R_6 cut j + trace_R_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_R_6 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_R_6, trace_R_6, word_Q_6, if_pos, if_neg] <;> decide

private theorem recurrence_Q_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_Q_6 cut (i + 1) = (word_Q_6 cut i + trace_Q_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut + 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_Q_6, trace_Q_6, if_pos, if_neg] <;> decide

private theorem carry_Q_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_Q_6 cut) i = trace_Q_6 cut i := by
  have hZero : trace_Q_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_Q_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_Q_6 cut (i + 1) = (word_Q_6 cut i + trace_Q_6 cut i) / 10 :=
    fun i hi => recurrence_Q_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_Q_6 cut) (trace_Q_6 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_Q_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_Q_6 cut) (2 * cut + 4) = 1 := by
  rw [carry_Q_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_Q_6, if_pos, if_neg]

private theorem width_Q_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_Q_6 cut) (2 * cut + 4) = 2 * cut + 5 := by
  simp only [nextWidth, last_Q_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_Q_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 5) :
    nextColumns (word_Q_6 cut) (2 * cut + 4) i = word_S_6 cut i := by
  have hLast := last_Q_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_Q_6 cut) j = (word_Q_6 cut j + trace_Q_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_Q_6 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_Q_6 cut) (2 * cut + 4) j =
      if j < 2 * cut + 4 then (word_Q_6 cut j + trace_Q_6 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 4
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 4) + 1 - 1 - i = 2 * cut + 4 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 4 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 5
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 1
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut + 2
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 3
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 4
  · simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_Q_6, trace_Q_6, word_S_6, if_pos, if_neg] <;> decide

private theorem recurrence_S_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 5) :
    trace_S_6 cut (i + 1) = (word_S_6 cut i + trace_S_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 1
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 2
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 3
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 4
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 5
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 6
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 5
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 4
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 3
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 2
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 1
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut + 1
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 2
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 3
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 4
  · simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_S_6, trace_S_6, if_pos, if_neg] <;> decide

private theorem carry_S_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 5 → carry (word_S_6 cut) i = trace_S_6 cut i := by
  have hZero : trace_S_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_S_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 5 →
      trace_S_6 cut (i + 1) = (word_S_6 cut i + trace_S_6 cut i) / 10 :=
    fun i hi => recurrence_S_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_S_6 cut) (trace_S_6 cut) (2 * cut + 5) hZero hStep i hi).symm

private theorem last_S_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_S_6 cut) (2 * cut + 5) = 0 := by
  rw [carry_S_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_S_6, if_pos, if_neg]

private theorem width_S_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_S_6 cut) (2 * cut + 5) = 2 * cut + 5 := by
  simp only [nextWidth, last_S_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem recurrence_F_8_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 1) :
    trace_F_8_15 cut (i + 1) = (word_F_8_15 cut i + trace_F_8_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < cut
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut + 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_8_15, trace_F_8_15, startWord, if_pos, if_neg] <;> decide

private theorem carry_F_8_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 1 → carry (word_F_8_15 cut) i = trace_F_8_15 cut i := by
  have hZero : trace_F_8_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_F_8_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 1 →
      trace_F_8_15 cut (i + 1) = (word_F_8_15 cut i + trace_F_8_15 cut i) / 10 :=
    fun i hi => recurrence_F_8_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_F_8_15 cut) (trace_F_8_15 cut) (2 * cut + 1) hZero hStep i hi).symm

private theorem last_F_8_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_F_8_15 cut) (2 * cut + 1) = 1 := by
  rw [carry_F_8_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_F_8_15, if_pos, if_neg]

private theorem width_F_8_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_F_8_15 cut) (2 * cut + 1) = 2 * cut + 2 := by
  simp only [nextWidth, last_F_8_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_F_8_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    nextColumns (word_F_8_15 cut) (2 * cut + 1) i = word_A_15 cut i := by
  have hLast := last_F_8_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 1 →
      output (word_F_8_15 cut) j = (word_F_8_15 cut j + trace_F_8_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_F_8_15 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_F_8_15 cut) (2 * cut + 1) j =
      if j < 2 * cut + 1 then (word_F_8_15 cut j + trace_F_8_15 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 1
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 1) + 1 - 1 - i = 2 * cut + 1 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 1 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_8_15, trace_F_8_15, word_A_15, startWord, if_pos, if_neg] <;> decide

private theorem recurrence_A_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    trace_A_15 cut (i + 1) = (word_A_15 cut i + trace_A_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_A_15, trace_A_15, if_pos, if_neg] <;> decide

private theorem carry_A_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 2 → carry (word_A_15 cut) i = trace_A_15 cut i := by
  have hZero : trace_A_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_A_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 2 →
      trace_A_15 cut (i + 1) = (word_A_15 cut i + trace_A_15 cut i) / 10 :=
    fun i hi => recurrence_A_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_A_15 cut) (trace_A_15 cut) (2 * cut + 2) hZero hStep i hi).symm

private theorem last_A_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_A_15 cut) (2 * cut + 2) = 1 := by
  rw [carry_A_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_A_15, if_pos, if_neg]

private theorem width_A_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_A_15 cut) (2 * cut + 2) = 2 * cut + 3 := by
  simp only [nextWidth, last_A_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_A_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 3) :
    nextColumns (word_A_15 cut) (2 * cut + 2) i = word_E_15 cut i := by
  have hLast := last_A_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 2 →
      output (word_A_15 cut) j = (word_A_15 cut j + trace_A_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_A_15 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_A_15 cut) (2 * cut + 2) j =
      if j < 2 * cut + 2 then (word_A_15 cut j + trace_A_15 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 2
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 2) + 1 - 1 - i = 2 * cut + 2 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 2 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 1
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 2
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 3
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 5
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 4
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 3
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 2
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 1
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut + 1
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut + 2
  · simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_A_15, trace_A_15, word_E_15, if_pos, if_neg] <;> decide

private theorem recurrence_E_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 3) :
    trace_E_15 cut (i + 1) = (word_E_15 cut i + trace_E_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 1
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 2
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 3
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 5
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 4
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 3
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 2
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 1
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut + 1
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut + 2
  · simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_E_15, trace_E_15, if_pos, if_neg] <;> decide

private theorem carry_E_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 3 → carry (word_E_15 cut) i = trace_E_15 cut i := by
  have hZero : trace_E_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_E_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 3 →
      trace_E_15 cut (i + 1) = (word_E_15 cut i + trace_E_15 cut i) / 10 :=
    fun i hi => recurrence_E_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_E_15 cut) (trace_E_15 cut) (2 * cut + 3) hZero hStep i hi).symm

private theorem last_E_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_E_15 cut) (2 * cut + 3) = 1 := by
  rw [carry_E_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_E_15, if_pos, if_neg]

private theorem width_E_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_E_15 cut) (2 * cut + 3) = 2 * cut + 4 := by
  simp only [nextWidth, last_E_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_E_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_E_15 cut) (2 * cut + 3) i = word_D_15 cut i := by
  have hLast := last_E_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 3 →
      output (word_E_15 cut) j = (word_E_15 cut j + trace_E_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_E_15 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_E_15 cut) (2 * cut + 3) j =
      if j < 2 * cut + 3 then (word_E_15 cut j + trace_E_15 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 3
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 3) + 1 - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 3 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_E_15, trace_E_15, word_D_15, if_pos, if_neg] <;> decide

private theorem recurrence_D_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_D_15 cut (i + 1) = (word_D_15 cut i + trace_D_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_D_15, trace_D_15, if_pos, if_neg] <;> decide

private theorem carry_D_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_D_15 cut) i = trace_D_15 cut i := by
  have hZero : trace_D_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_D_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_D_15 cut (i + 1) = (word_D_15 cut i + trace_D_15 cut i) / 10 :=
    fun i hi => recurrence_D_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_D_15 cut) (trace_D_15 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_D_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_D_15 cut) (2 * cut + 4) = 0 := by
  rw [carry_D_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_D_15, if_pos, if_neg]

private theorem width_D_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_D_15 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_D_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_D_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_D_15 cut) (2 * cut + 4) i = word_U_15 cut i := by
  have hLast := last_D_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_D_15 cut) j = (word_D_15 cut j + trace_D_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_D_15 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut + 1
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 2
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 3
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 4
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 5
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut - 4
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 3
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 2
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 1
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut + 1
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut + 2
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 3
  · simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_D_15, trace_D_15, word_U_15, if_pos, if_neg] <;> decide

private theorem recurrence_U_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_U_15 cut (i + 1) = (word_U_15 cut i + trace_U_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut + 1
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 2
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 3
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 4
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 5
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut - 5
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 4
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 3
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 2
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 1
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut + 1
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut + 2
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 3
  · simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_U_15, trace_U_15, if_pos, if_neg] <;> decide

private theorem carry_U_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_U_15 cut) i = trace_U_15 cut i := by
  have hZero : trace_U_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_U_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_U_15 cut (i + 1) = (word_U_15 cut i + trace_U_15 cut i) / 10 :=
    fun i hi => recurrence_U_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_U_15 cut) (trace_U_15 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_U_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_U_15 cut) (2 * cut + 4) = 0 := by
  rw [carry_U_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_U_15, if_pos, if_neg]

private theorem width_U_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_U_15 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_U_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_U_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_U_15 cut) (2 * cut + 4) i = word_R_15 cut i := by
  have hLast := last_U_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_U_15 cut) j = (word_U_15 cut j + trace_U_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_U_15 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut - 1
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 1
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 2
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 3
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 4
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 5
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 6
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 5
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 4
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 3
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 2
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 1
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 1
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 2
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 3
  · simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_U_15, trace_U_15, word_R_15, if_pos, if_neg] <;> decide

private theorem recurrence_R_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_R_15 cut (i + 1) = (word_R_15 cut i + trace_R_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut - 1
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 1
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 2
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 3
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 4
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 5
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 6
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 5
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 4
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 3
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 2
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 1
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 1
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 2
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 3
  · simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_R_15, trace_R_15, if_pos, if_neg] <;> decide

private theorem carry_R_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_R_15 cut) i = trace_R_15 cut i := by
  have hZero : trace_R_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_R_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_R_15 cut (i + 1) = (word_R_15 cut i + trace_R_15 cut i) / 10 :=
    fun i hi => recurrence_R_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_R_15 cut) (trace_R_15 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_R_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_R_15 cut) (2 * cut + 4) = 0 := by
  rw [carry_R_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_R_15, if_pos, if_neg]

private theorem width_R_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_R_15 cut) (2 * cut + 4) = 2 * cut + 4 := by
  simp only [nextWidth, last_R_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_R_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    nextColumns (word_R_15 cut) (2 * cut + 4) i = word_Q_15 cut i := by
  have hLast := last_R_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_R_15 cut) j = (word_R_15 cut j + trace_R_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_R_15 cut hCut j (by omega)]
  have hr : 2 * cut + 3 - i < 2 * cut + 4 := by omega
  have hind : (2 * cut + 4) - 1 - i = 2 * cut + 3 - i := by omega
  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]
  rw [hOutput i (by omega), hOutput (2 * cut + 3 - i) hr]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut - 1
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 1
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 2
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 3
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 4
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 5
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 6
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 5
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 4
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 3
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 2
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 1
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 1
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 2
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 3
  · simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_R_15, trace_R_15, word_Q_15, if_pos, if_neg] <;> decide

private theorem recurrence_Q_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 4) :
    trace_Q_15 cut (i + 1) = (word_Q_15 cut i + trace_Q_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < cut - 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut + 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < 2 * cut - 6
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < 2 * cut - 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut + 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut + 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_Q_15, trace_Q_15, if_pos, if_neg] <;> decide

private theorem carry_Q_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 4 → carry (word_Q_15 cut) i = trace_Q_15 cut i := by
  have hZero : trace_Q_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_Q_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 4 →
      trace_Q_15 cut (i + 1) = (word_Q_15 cut i + trace_Q_15 cut i) / 10 :=
    fun i hi => recurrence_Q_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_Q_15 cut) (trace_Q_15 cut) (2 * cut + 4) hZero hStep i hi).symm

private theorem last_Q_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_Q_15 cut) (2 * cut + 4) = 1 := by
  rw [carry_Q_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_Q_15, if_pos, if_neg]

private theorem width_Q_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_Q_15 cut) (2 * cut + 4) = 2 * cut + 5 := by
  simp only [nextWidth, last_Q_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_Q_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 5) :
    nextColumns (word_Q_15 cut) (2 * cut + 4) i = word_S_15 cut i := by
  have hLast := last_Q_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 4 →
      output (word_Q_15 cut) j = (word_Q_15 cut j + trace_Q_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_Q_15 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_Q_15 cut) (2 * cut + 4) j =
      if j < 2 * cut + 4 then (word_Q_15 cut j + trace_Q_15 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 4
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 4) + 1 - 1 - i = 2 * cut + 4 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 4 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < 11
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut - 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < cut + 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < cut + 6
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 6
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 5
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut - 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut - 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 1
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h27 : i < 2 * cut + 2
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h28 : i < 2 * cut + 3
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  by_cases h29 : i < 2 * cut + 4
  · simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_Q_15, trace_Q_15, word_S_15, if_pos, if_neg] <;> decide

private theorem recurrence_S_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 5) :
    trace_S_15 cut (i + 1) = (word_S_15 cut i + trace_S_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h7 : i < 8
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h8 : i < 9
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h9 : i < 10
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h10 : i < 11
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h11 : i < cut - 1
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h12 : i < cut
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h13 : i < cut + 1
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h14 : i < cut + 2
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h15 : i < cut + 3
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h16 : i < cut + 4
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h17 : i < cut + 5
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h18 : i < cut + 6
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h19 : i < 2 * cut - 6
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h20 : i < 2 * cut - 5
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h21 : i < 2 * cut - 4
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h22 : i < 2 * cut - 3
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h23 : i < 2 * cut - 2
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h24 : i < 2 * cut - 1
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h25 : i < 2 * cut
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h26 : i < 2 * cut + 1
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h27 : i < 2 * cut + 2
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h28 : i < 2 * cut + 3
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  by_cases h29 : i < 2 * cut + 4
  · simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_S_15, trace_S_15, if_pos, if_neg] <;> decide

private theorem carry_S_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 5 → carry (word_S_15 cut) i = trace_S_15 cut i := by
  have hZero : trace_S_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_S_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 5 →
      trace_S_15 cut (i + 1) = (word_S_15 cut i + trace_S_15 cut i) / 10 :=
    fun i hi => recurrence_S_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_S_15 cut) (trace_S_15 cut) (2 * cut + 5) hZero hStep i hi).symm

private theorem last_S_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_S_15 cut) (2 * cut + 5) = 0 := by
  rw [carry_S_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_S_15, if_pos, if_neg]

private theorem width_S_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_S_15 cut) (2 * cut + 5) = 2 * cut + 5 := by
  simp only [nextWidth, last_S_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem recurrence_F_17_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 1) :
    trace_F_17_6 cut (i + 1) = (word_F_17_6 cut i + trace_F_17_6 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < cut
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut + 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_17_6, trace_F_17_6, startWord, if_pos, if_neg] <;> decide

private theorem carry_F_17_6 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 1 → carry (word_F_17_6 cut) i = trace_F_17_6 cut i := by
  have hZero : trace_F_17_6 cut 0 = 0 := by
    simp (disch := omega) only [trace_F_17_6, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 1 →
      trace_F_17_6 cut (i + 1) = (word_F_17_6 cut i + trace_F_17_6 cut i) / 10 :=
    fun i hi => recurrence_F_17_6 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_F_17_6 cut) (trace_F_17_6 cut) (2 * cut + 1) hZero hStep i hi).symm

private theorem last_F_17_6 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_F_17_6 cut) (2 * cut + 1) = 1 := by
  rw [carry_F_17_6 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_F_17_6, if_pos, if_neg]

private theorem width_F_17_6 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_F_17_6 cut) (2 * cut + 1) = 2 * cut + 2 := by
  simp only [nextWidth, last_F_17_6 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_F_17_6 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    nextColumns (word_F_17_6 cut) (2 * cut + 1) i = word_A_6 cut i := by
  have hLast := last_F_17_6 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 1 →
      output (word_F_17_6 cut) j = (word_F_17_6 cut j + trace_F_17_6 cut j) % 10 := by
    intro j hj
    simp only [output, carry_F_17_6 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_F_17_6 cut) (2 * cut + 1) j =
      if j < 2 * cut + 1 then (word_F_17_6 cut j + trace_F_17_6 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 1
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 1) + 1 - 1 - i = 2 * cut + 1 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 1 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_17_6, trace_F_17_6, word_A_6, startWord, if_pos, if_neg] <;> decide

private theorem recurrence_F_17_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 1) :
    trace_F_17_15 cut (i + 1) = (word_F_17_15 cut i + trace_F_17_15 cut i) / 10 := by
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < cut
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut + 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_17_15, trace_F_17_15, startWord, if_pos, if_neg] <;> decide

private theorem carry_F_17_15 (cut : Nat) (hCut : 13 ≤ cut) :
    ∀ i, i ≤ 2 * cut + 1 → carry (word_F_17_15 cut) i = trace_F_17_15 cut i := by
  have hZero : trace_F_17_15 cut 0 = 0 := by
    simp (disch := omega) only [trace_F_17_15, if_pos, if_neg]
  have hStep : ∀ i, i < 2 * cut + 1 →
      trace_F_17_15 cut (i + 1) = (word_F_17_15 cut i + trace_F_17_15 cut i) / 10 :=
    fun i hi => recurrence_F_17_15 cut i hCut hi
  intro i hi
  exact (forward_trace_unique (word_F_17_15 cut) (trace_F_17_15 cut) (2 * cut + 1) hZero hStep i hi).symm

private theorem last_F_17_15 (cut : Nat) (hCut : 13 ≤ cut) :
    carry (word_F_17_15 cut) (2 * cut + 1) = 1 := by
  rw [carry_F_17_15 cut hCut _ (Nat.le_refl _)]
  simp (disch := omega) only [trace_F_17_15, if_pos, if_neg]

private theorem width_F_17_15 (cut : Nat) (hCut : 13 ≤ cut) :
    nextWidth (word_F_17_15 cut) (2 * cut + 1) = 2 * cut + 2 := by
  simp only [nextWidth, last_F_17_15 cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega

private theorem next_F_17_15 (cut i : Nat) (hCut : 13 ≤ cut)
    (hi : i < 2 * cut + 2) :
    nextColumns (word_F_17_15 cut) (2 * cut + 1) i = word_A_15 cut i := by
  have hLast := last_F_17_15 cut hCut
  have hOutput : ∀ j, j < 2 * cut + 1 →
      output (word_F_17_15 cut) j = (word_F_17_15 cut j + trace_F_17_15 cut j) % 10 := by
    intro j hj
    simp only [output, carry_F_17_15 cut hCut j (by omega)]
  have hExtended : ∀ j, extended (word_F_17_15 cut) (2 * cut + 1) j =
      if j < 2 * cut + 1 then (word_F_17_15 cut j + trace_F_17_15 cut j) % 10 else 1 := by
    intro j
    by_cases hj : j < 2 * cut + 1
    · simp only [extended, hj, if_true, hOutput j hj]
    · simp only [extended, hj, if_false, hLast]
  have hind : (2 * cut + 1) + 1 - 1 - i = 2 * cut + 1 - i := by omega
  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]
  rw [hExtended i, hExtended (2 * cut + 1 - i)]
  by_cases h0 : i < 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h1 : i < 2
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h2 : i < 3
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h3 : i < 4
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h4 : i < 5
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h5 : i < 6
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h6 : i < 7
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h7 : i < cut
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h8 : i < cut + 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h9 : i < cut + 2
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h10 : i < 2 * cut - 5
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h11 : i < 2 * cut - 4
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h12 : i < 2 * cut - 3
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h13 : i < 2 * cut - 2
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h14 : i < 2 * cut - 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h15 : i < 2 * cut
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  by_cases h16 : i < 2 * cut + 1
  · simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide
  simp (disch := omega) only [word_F_17_15, trace_F_17_15, word_A_15, startWord, if_pos, if_neg] <;> decide

private theorem chain_8_6 (f : Nat → Nat) (cut : Nat)
    (hCut : 13 ≤ cut)
    (hInitial : ∀ i, i < 2 * cut + 1 → f i = startWord cut 8 6 i) :
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 12 ∧
    carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 1 ∧
    (iterPairs f (2 * cut + 1) 7).2 6 = 13 := by
  have hF : Matches (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) (word_F_8_6 cut) := ⟨rfl, hInitial⟩
  have hA : Matches (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) (word_A_6 cut) :=
    advance_match f (2 * cut + 1) 0 (2 * cut + 1) (2 * cut + 2)
      (word_F_8_6 cut) (word_A_6 cut) hF
      (width_F_8_6 cut hCut) (fun i hi => next_F_8_6 cut i hCut hi)
  have hE : Matches (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) (word_E_6 cut) :=
    advance_match f (2 * cut + 1) 1 (2 * cut + 2) (2 * cut + 3)
      (word_A_6 cut) (word_E_6 cut) hA
      (width_A_6 cut hCut) (fun i hi => next_A_6 cut i hCut hi)
  have hD : Matches (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) (word_D_6 cut) :=
    advance_match f (2 * cut + 1) 2 (2 * cut + 3) (2 * cut + 4)
      (word_E_6 cut) (word_D_6 cut) hE
      (width_E_6 cut hCut) (fun i hi => next_E_6 cut i hCut hi)
  have hU : Matches (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) (word_U_6 cut) :=
    advance_match f (2 * cut + 1) 3 (2 * cut + 4) (2 * cut + 4)
      (word_D_6 cut) (word_U_6 cut) hD
      (width_D_6 cut hCut) (fun i hi => next_D_6 cut i hCut hi)
  have hR : Matches (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) (word_R_6 cut) :=
    advance_match f (2 * cut + 1) 4 (2 * cut + 4) (2 * cut + 4)
      (word_U_6 cut) (word_R_6 cut) hU
      (width_U_6 cut hCut) (fun i hi => next_U_6 cut i hCut hi)
  have hQ : Matches (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) (word_Q_6 cut) :=
    advance_match f (2 * cut + 1) 5 (2 * cut + 4) (2 * cut + 4)
      (word_R_6 cut) (word_Q_6 cut) hR
      (width_R_6 cut hCut) (fun i hi => next_R_6 cut i hCut hi)
  have hS : Matches (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (word_S_6 cut) :=
    advance_match f (2 * cut + 1) 6 (2 * cut + 4) (2 * cut + 5)
      (word_Q_6 cut) (word_S_6 cut) hQ
      (width_Q_6 cut hCut) (fun i hi => next_Q_6 cut i hCut hi)
  have hClock0 : carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) 1 (word_F_8_6 cut) hF (last_F_8_6 cut hCut)
  have hClock1 : carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) 1 (word_A_6 cut) hA (last_A_6 cut hCut)
  have hClock2 : carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) 1 (word_E_6 cut) hE (last_E_6 cut hCut)
  have hClock3 : carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) 0 (word_D_6 cut) hD (last_D_6 cut hCut)
  have hClock4 : carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) 0 (word_U_6 cut) hU (last_U_6 cut hCut)
  have hClock5 : carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) 0 (word_R_6 cut) hR (last_R_6 cut hCut)
  have hClock6 : carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) 1 (word_Q_6 cut) hQ (last_Q_6 cut hCut)
  have hClock7 : carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) 0 (word_S_6 cut) hS (last_S_6 cut hCut)
  have hSCenter : word_S_6 cut (cut + 2) = 12 := by
    simp (disch := omega) only [word_S_6, if_pos, if_neg]
  have hSLocal : word_S_6 cut 6 = 13 := by
    simp (disch := omega) only [word_S_6, if_pos, if_neg]
  have hSCarry : carry (word_S_6 cut) (cut + 2) = 1 := by
    rw [carry_S_6 cut hCut (cut + 2) (by omega)]
    simp (disch := omega) only [trace_S_6, if_pos, if_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hF.1, hA.1, hE.1, hD.1, hU.1, hR.1, hQ.1, hS.1]
  · simp only [hClock0, hClock1, hClock2, hClock3, hClock4, hClock5, hClock6, hClock7]
  · exact (hS.2 (cut + 2) (by omega)).trans hSCenter
  · exact (matched_carry (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (cut + 2) (word_S_6 cut) hS (by omega)).trans hSCarry
  · exact (hS.2 6 (by omega)).trans hSLocal

private theorem chain_8_15 (f : Nat → Nat) (cut : Nat)
    (hCut : 13 ≤ cut)
    (hInitial : ∀ i, i < 2 * cut + 1 → f i = startWord cut 8 15 i) :
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 8 ∧
    carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 0 ∧
    (iterPairs f (2 * cut + 1) 7).2 8 = 8 := by
  have hF : Matches (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) (word_F_8_15 cut) := ⟨rfl, hInitial⟩
  have hA : Matches (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) (word_A_15 cut) :=
    advance_match f (2 * cut + 1) 0 (2 * cut + 1) (2 * cut + 2)
      (word_F_8_15 cut) (word_A_15 cut) hF
      (width_F_8_15 cut hCut) (fun i hi => next_F_8_15 cut i hCut hi)
  have hE : Matches (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) (word_E_15 cut) :=
    advance_match f (2 * cut + 1) 1 (2 * cut + 2) (2 * cut + 3)
      (word_A_15 cut) (word_E_15 cut) hA
      (width_A_15 cut hCut) (fun i hi => next_A_15 cut i hCut hi)
  have hD : Matches (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) (word_D_15 cut) :=
    advance_match f (2 * cut + 1) 2 (2 * cut + 3) (2 * cut + 4)
      (word_E_15 cut) (word_D_15 cut) hE
      (width_E_15 cut hCut) (fun i hi => next_E_15 cut i hCut hi)
  have hU : Matches (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) (word_U_15 cut) :=
    advance_match f (2 * cut + 1) 3 (2 * cut + 4) (2 * cut + 4)
      (word_D_15 cut) (word_U_15 cut) hD
      (width_D_15 cut hCut) (fun i hi => next_D_15 cut i hCut hi)
  have hR : Matches (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) (word_R_15 cut) :=
    advance_match f (2 * cut + 1) 4 (2 * cut + 4) (2 * cut + 4)
      (word_U_15 cut) (word_R_15 cut) hU
      (width_U_15 cut hCut) (fun i hi => next_U_15 cut i hCut hi)
  have hQ : Matches (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) (word_Q_15 cut) :=
    advance_match f (2 * cut + 1) 5 (2 * cut + 4) (2 * cut + 4)
      (word_R_15 cut) (word_Q_15 cut) hR
      (width_R_15 cut hCut) (fun i hi => next_R_15 cut i hCut hi)
  have hS : Matches (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (word_S_15 cut) :=
    advance_match f (2 * cut + 1) 6 (2 * cut + 4) (2 * cut + 5)
      (word_Q_15 cut) (word_S_15 cut) hQ
      (width_Q_15 cut hCut) (fun i hi => next_Q_15 cut i hCut hi)
  have hClock0 : carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) 1 (word_F_8_15 cut) hF (last_F_8_15 cut hCut)
  have hClock1 : carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) 1 (word_A_15 cut) hA (last_A_15 cut hCut)
  have hClock2 : carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) 1 (word_E_15 cut) hE (last_E_15 cut hCut)
  have hClock3 : carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) 0 (word_D_15 cut) hD (last_D_15 cut hCut)
  have hClock4 : carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) 0 (word_U_15 cut) hU (last_U_15 cut hCut)
  have hClock5 : carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) 0 (word_R_15 cut) hR (last_R_15 cut hCut)
  have hClock6 : carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) 1 (word_Q_15 cut) hQ (last_Q_15 cut hCut)
  have hClock7 : carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) 0 (word_S_15 cut) hS (last_S_15 cut hCut)
  have hSCenter : word_S_15 cut (cut + 2) = 8 := by
    simp (disch := omega) only [word_S_15, if_pos, if_neg]
  have hSLocal : word_S_15 cut 8 = 8 := by
    simp (disch := omega) only [word_S_15, if_pos, if_neg]
  have hSCarry : carry (word_S_15 cut) (cut + 2) = 0 := by
    rw [carry_S_15 cut hCut (cut + 2) (by omega)]
    simp (disch := omega) only [trace_S_15, if_pos, if_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hF.1, hA.1, hE.1, hD.1, hU.1, hR.1, hQ.1, hS.1]
  · simp only [hClock0, hClock1, hClock2, hClock3, hClock4, hClock5, hClock6, hClock7]
  · exact (hS.2 (cut + 2) (by omega)).trans hSCenter
  · exact (matched_carry (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (cut + 2) (word_S_15 cut) hS (by omega)).trans hSCarry
  · exact (hS.2 8 (by omega)).trans hSLocal

private theorem chain_17_6 (f : Nat → Nat) (cut : Nat)
    (hCut : 13 ≤ cut)
    (hInitial : ∀ i, i < 2 * cut + 1 → f i = startWord cut 17 6 i) :
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 12 ∧
    carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 1 ∧
    (iterPairs f (2 * cut + 1) 7).2 6 = 13 := by
  have hF : Matches (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) (word_F_17_6 cut) := ⟨rfl, hInitial⟩
  have hA : Matches (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) (word_A_6 cut) :=
    advance_match f (2 * cut + 1) 0 (2 * cut + 1) (2 * cut + 2)
      (word_F_17_6 cut) (word_A_6 cut) hF
      (width_F_17_6 cut hCut) (fun i hi => next_F_17_6 cut i hCut hi)
  have hE : Matches (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) (word_E_6 cut) :=
    advance_match f (2 * cut + 1) 1 (2 * cut + 2) (2 * cut + 3)
      (word_A_6 cut) (word_E_6 cut) hA
      (width_A_6 cut hCut) (fun i hi => next_A_6 cut i hCut hi)
  have hD : Matches (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) (word_D_6 cut) :=
    advance_match f (2 * cut + 1) 2 (2 * cut + 3) (2 * cut + 4)
      (word_E_6 cut) (word_D_6 cut) hE
      (width_E_6 cut hCut) (fun i hi => next_E_6 cut i hCut hi)
  have hU : Matches (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) (word_U_6 cut) :=
    advance_match f (2 * cut + 1) 3 (2 * cut + 4) (2 * cut + 4)
      (word_D_6 cut) (word_U_6 cut) hD
      (width_D_6 cut hCut) (fun i hi => next_D_6 cut i hCut hi)
  have hR : Matches (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) (word_R_6 cut) :=
    advance_match f (2 * cut + 1) 4 (2 * cut + 4) (2 * cut + 4)
      (word_U_6 cut) (word_R_6 cut) hU
      (width_U_6 cut hCut) (fun i hi => next_U_6 cut i hCut hi)
  have hQ : Matches (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) (word_Q_6 cut) :=
    advance_match f (2 * cut + 1) 5 (2 * cut + 4) (2 * cut + 4)
      (word_R_6 cut) (word_Q_6 cut) hR
      (width_R_6 cut hCut) (fun i hi => next_R_6 cut i hCut hi)
  have hS : Matches (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (word_S_6 cut) :=
    advance_match f (2 * cut + 1) 6 (2 * cut + 4) (2 * cut + 5)
      (word_Q_6 cut) (word_S_6 cut) hQ
      (width_Q_6 cut hCut) (fun i hi => next_Q_6 cut i hCut hi)
  have hClock0 : carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) 1 (word_F_17_6 cut) hF (last_F_17_6 cut hCut)
  have hClock1 : carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) 1 (word_A_6 cut) hA (last_A_6 cut hCut)
  have hClock2 : carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) 1 (word_E_6 cut) hE (last_E_6 cut hCut)
  have hClock3 : carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) 0 (word_D_6 cut) hD (last_D_6 cut hCut)
  have hClock4 : carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) 0 (word_U_6 cut) hU (last_U_6 cut hCut)
  have hClock5 : carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) 0 (word_R_6 cut) hR (last_R_6 cut hCut)
  have hClock6 : carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) 1 (word_Q_6 cut) hQ (last_Q_6 cut hCut)
  have hClock7 : carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) 0 (word_S_6 cut) hS (last_S_6 cut hCut)
  have hSCenter : word_S_6 cut (cut + 2) = 12 := by
    simp (disch := omega) only [word_S_6, if_pos, if_neg]
  have hSLocal : word_S_6 cut 6 = 13 := by
    simp (disch := omega) only [word_S_6, if_pos, if_neg]
  have hSCarry : carry (word_S_6 cut) (cut + 2) = 1 := by
    rw [carry_S_6 cut hCut (cut + 2) (by omega)]
    simp (disch := omega) only [trace_S_6, if_pos, if_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hF.1, hA.1, hE.1, hD.1, hU.1, hR.1, hQ.1, hS.1]
  · simp only [hClock0, hClock1, hClock2, hClock3, hClock4, hClock5, hClock6, hClock7]
  · exact (hS.2 (cut + 2) (by omega)).trans hSCenter
  · exact (matched_carry (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (cut + 2) (word_S_6 cut) hS (by omega)).trans hSCarry
  · exact (hS.2 6 (by omega)).trans hSLocal

private theorem chain_17_15 (f : Nat → Nat) (cut : Nat)
    (hCut : 13 ≤ cut)
    (hInitial : ∀ i, i < 2 * cut + 1 → f i = startWord cut 17 15 i) :
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 8 ∧
    carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 0 ∧
    (iterPairs f (2 * cut + 1) 7).2 8 = 8 := by
  have hF : Matches (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) (word_F_17_15 cut) := ⟨rfl, hInitial⟩
  have hA : Matches (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) (word_A_15 cut) :=
    advance_match f (2 * cut + 1) 0 (2 * cut + 1) (2 * cut + 2)
      (word_F_17_15 cut) (word_A_15 cut) hF
      (width_F_17_15 cut hCut) (fun i hi => next_F_17_15 cut i hCut hi)
  have hE : Matches (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) (word_E_15 cut) :=
    advance_match f (2 * cut + 1) 1 (2 * cut + 2) (2 * cut + 3)
      (word_A_15 cut) (word_E_15 cut) hA
      (width_A_15 cut hCut) (fun i hi => next_A_15 cut i hCut hi)
  have hD : Matches (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) (word_D_15 cut) :=
    advance_match f (2 * cut + 1) 2 (2 * cut + 3) (2 * cut + 4)
      (word_E_15 cut) (word_D_15 cut) hE
      (width_E_15 cut hCut) (fun i hi => next_E_15 cut i hCut hi)
  have hU : Matches (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) (word_U_15 cut) :=
    advance_match f (2 * cut + 1) 3 (2 * cut + 4) (2 * cut + 4)
      (word_D_15 cut) (word_U_15 cut) hD
      (width_D_15 cut hCut) (fun i hi => next_D_15 cut i hCut hi)
  have hR : Matches (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) (word_R_15 cut) :=
    advance_match f (2 * cut + 1) 4 (2 * cut + 4) (2 * cut + 4)
      (word_U_15 cut) (word_R_15 cut) hU
      (width_U_15 cut hCut) (fun i hi => next_U_15 cut i hCut hi)
  have hQ : Matches (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) (word_Q_15 cut) :=
    advance_match f (2 * cut + 1) 5 (2 * cut + 4) (2 * cut + 4)
      (word_R_15 cut) (word_Q_15 cut) hR
      (width_R_15 cut hCut) (fun i hi => next_R_15 cut i hCut hi)
  have hS : Matches (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (word_S_15 cut) :=
    advance_match f (2 * cut + 1) 6 (2 * cut + 4) (2 * cut + 5)
      (word_Q_15 cut) (word_S_15 cut) hQ
      (width_Q_15 cut hCut) (fun i hi => next_Q_15 cut i hCut hi)
  have hClock0 : carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 0) (2 * cut + 1) 1 (word_F_17_15 cut) hF (last_F_17_15 cut hCut)
  have hClock1 : carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 1) (2 * cut + 2) 1 (word_A_15 cut) hA (last_A_15 cut hCut)
  have hClock2 : carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 2) (2 * cut + 3) 1 (word_E_15 cut) hE (last_E_15 cut hCut)
  have hClock3 : carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 3) (2 * cut + 4) 0 (word_D_15 cut) hD (last_D_15 cut hCut)
  have hClock4 : carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 4) (2 * cut + 4) 0 (word_U_15 cut) hU (last_U_15 cut hCut)
  have hClock5 : carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 5) (2 * cut + 4) 0 (word_R_15 cut) hR (last_R_15 cut hCut)
  have hClock6 : carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1 = 1 :=
    matched_clock (iterPairs f (2 * cut + 1) 6) (2 * cut + 4) 1 (word_Q_15 cut) hQ (last_Q_15 cut hCut)
  have hClock7 : carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1 = 0 :=
    matched_clock (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) 0 (word_S_15 cut) hS (last_S_15 cut hCut)
  have hSCenter : word_S_15 cut (cut + 2) = 8 := by
    simp (disch := omega) only [word_S_15, if_pos, if_neg]
  have hSLocal : word_S_15 cut 8 = 8 := by
    simp (disch := omega) only [word_S_15, if_pos, if_neg]
  have hSCarry : carry (word_S_15 cut) (cut + 2) = 0 := by
    rw [carry_S_15 cut hCut (cut + 2) (by omega)]
    simp (disch := omega) only [trace_S_15, if_pos, if_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hF.1, hA.1, hE.1, hD.1, hU.1, hR.1, hQ.1, hS.1]
  · simp only [hClock0, hClock1, hClock2, hClock3, hClock4, hClock5, hClock6, hClock7]
  · exact (hS.2 (cut + 2) (by omega)).trans hSCenter
  · exact (matched_carry (iterPairs f (2 * cut + 1) 7) (2 * cut + 5) (cut + 2) (word_S_15 cut) hS (by omega)).trans hSCarry
  · exact (hS.2 8 (by omega)).trans hSLocal

/-- Exact arbitrary-width future of the centered F family. The two f 5
    alternatives remain correlated with both the final center and local ports. -/
theorem centered_four_family_seven_steps (f : Nat → Nat) (cut : Nat)
    (hf : Admissible (2 * cut + 1) f) (hCut : 13 ≤ cut)
    (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13)
    (h3 : f 3 = 5) (h4 : f 4 = 8 ∨ f 4 = 17)
    (h5 : f 5 = 6 ∨ f 5 = 15)
    (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9)
    (hCenter : f cut = 16) :
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    ((f 5 = 6 ∧ (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 12 ∧
      carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 1 ∧ (iterPairs f (2 * cut + 1) 7).2 6 = 13) ∨
     (f 5 = 15 ∧ (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 8 ∧
      carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 0 ∧ (iterPairs f (2 * cut + 1) 7).2 8 = 8)) := by
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
  · have hInitial := initial_agrees f cut 8 6 hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter
    obtain ⟨hWidths, hClocks, hCenterS, hCarryS, hLocalS⟩ := chain_8_6 f cut hCut hInitial
    exact ⟨hWidths, hClocks, Or.inl ⟨h5, hCenterS, hCarryS, hLocalS⟩⟩
  · have hInitial := initial_agrees f cut 8 15 hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter
    obtain ⟨hWidths, hClocks, hCenterS, hCarryS, hLocalS⟩ := chain_8_15 f cut hCut hInitial
    exact ⟨hWidths, hClocks, Or.inr ⟨h5, hCenterS, hCarryS, hLocalS⟩⟩
  · have hInitial := initial_agrees f cut 17 6 hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter
    obtain ⟨hWidths, hClocks, hCenterS, hCarryS, hLocalS⟩ := chain_17_6 f cut hCut hInitial
    exact ⟨hWidths, hClocks, Or.inl ⟨h5, hCenterS, hCarryS, hLocalS⟩⟩
  · have hInitial := initial_agrees f cut 17 15 hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter
    obtain ⟨hWidths, hClocks, hCenterS, hCarryS, hLocalS⟩ := chain_17_15 f cut hCut hInitial
    exact ⟨hWidths, hClocks, Or.inr ⟨h5, hCenterS, hCarryS, hLocalS⟩⟩

end P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile
