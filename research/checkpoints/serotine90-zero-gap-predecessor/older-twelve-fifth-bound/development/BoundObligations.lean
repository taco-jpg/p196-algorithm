import P196.Foundations.LychrelDigitSums

/-! Unproved all-width obligation. This file defines a proposition only. -/
namespace P196.Research.B14OlderPrefixObligation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

def ActualB14OlderPrefixObligation : Prop :=
  ∀ (t K epsilon : Nat) (e : Nat → Nat),
    5 ≤ K → epsilon ≤ 1 → Canonical (orbit 196 t) e K →
    columnSum e K 0 = 12 → columnSum e K 1 = 18 →
    columnSum e K 2 = 6 + 9 * epsilon →
    columnSum e K 3 = 12 → columnSum e K 4 = 9 → False

def ActualOlderTwelveFourthBoundObligation : Prop :=
  ∀ (t K epsilon : Nat) (e : Nat → Nat),
    5 ≤ K → epsilon ≤ 1 → Canonical (orbit 196 t) e K →
    columnSum e K 0 = 12 → columnSum e K 1 = 18 →
    columnSum e K 2 = 6 + 9 * epsilon →
    columnSum e K 3 = 12 →
    epsilon = 0 ∧ 10 ≤ columnSum e K 4

end P196.Research.B14OlderPrefixObligation
