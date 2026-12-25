import P196.N228CycleLift.Assembly
import P196.NeutralNineCap.EightBulkMass

/-!
Research specification only: exact unresolved connections to the 196 orbit.

No theorem, axiom, certificate, seam witness, cap witness, or proof of any
proposition below is supplied. These definitions are outside every frozen
strict batch. They are not additional accepted mathematical endpoints.

Existing N228Construction.lychrel_from_first228 already supplies the
conditional seed theorem. Its missing actual-196 instantiation is the first
proposition below. A separate existing finite-entry theorem is
LychrelCertificates.conjecture196_of_entry in Foundations/LychrelDigitSums;
this file does not duplicate that soundness proof.

The remaining two propositions distinguish the current selected cap
exclusion goal from the missing converse/extraction needed to turn that
exclusion into a statement about 196. No evidence that the extraction
proposition is true is asserted.
-/
namespace Orbit196ConnectionGaps

/-- An actual accepted seam, safe finite prefix, and exact equality of the
entire ordinary natural number. Matching residues or an exterior prefix
does not satisfy this proposition. This is an OPEN target, not a theorem. -/
def Actual196AcceptedFirst228Entry : Prop :=
  ∃ (Q : Nat → List Nat) (t a k : Nat),
    N228Construction.First228 Q ∧
    2 ≤ a ∧ 2 ≤ k ∧
    (∀ j, j < t →
      ¬ Agent120.Neutral.IsPal 10 (Agent120.Neutral.orbit 10 196 j)) ∧
    Agent120.Neutral.orbit 10 196 t = N76CycleLift.seed Q a k

/-- The selected original eight-cell RIGHT-cap exclusion objective.
Its period remains 304*k, with every actual edge including the last
modular edge. It is not the First228 predicate. No proof is supplied. -/
def AllEightRightReturnsExcluded : Prop :=
  ∀ (k : Nat) (R : Nat → List Nat), 0 < k →
    ¬ NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R

/-- The missing direction that would let this particular cap exclusion
rule out an actual 196 palindrome. This is merely an explicit statement
of the unestablished reduction; the current cap restrictions do not prove
it, and the conditional gluing theorems have the opposite starting data. -/
def A196PalindromeProducesAnEightRightReturn : Prop :=
  ∀ t, Agent120.Neutral.IsPal 10 (Agent120.Neutral.orbit 10 196 t) →
    ∃ (k : Nat) (R : Nat → List Nat),
      0 < k ∧ NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R

end Orbit196ConnectionGaps
