import P196.Foundations.LychrelDigitSums

/-! UNPROVED_RESEARCH_OBLIGATION, not an established theorem.
Incoming_review owns the complete proof and actual-row attachment.
This file records the proposed statement without an axiom or placeholder proof. -/
namespace P196.Research.B12NinePropagationObligation
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

def NinePropagationState (e c : Nat → Nat) (K L n : Nat) : Prop :=
  e n = 9 ∧ carry e (n + 1) = 1 ∧
  carry e (K - (n + 1)) = 0 ∧ carry c (L - (n + 1)) = 0

def GrowingNinePropagationObligation : Prop :=
  ∀ (e c : Nat → Nat) (K L : Nat),
    Admissible K e → Admissible L c → 5 ≤ K → L = K + 1 →
    carry e K = 1 →
    (∀ i, i < L → nextColumns e K i = c i) →
    e 0 = 12 → NinePropagationState e c K L 4 → False

end P196.Research.B12NinePropagationObligation
