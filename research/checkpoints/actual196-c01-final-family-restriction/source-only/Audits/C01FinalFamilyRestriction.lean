import P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.C01FinalRowHistory
open P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
set_option autoImplicit false
set_option Elab.async false

#check @P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.actual_final_family_restriction
example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : FinalGrowingSources (columnSum d W)) :
    RestrictedFinalGrowingSources (columnSum d W) := by
  exact P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.actual_final_family_restriction t W d room can families
#print axioms P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.actual_final_family_restriction

#check @P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.restricted_final_family_forget
example
    (q : Nat → Nat) (history : RestrictedFinalGrowingSources q) :
    FinalGrowingSources q := by
  exact P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.restricted_final_family_forget q history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.restricted_final_family_forget

example (q : Nat → Nat) : RestrictedFinalGrowingSources q ↔ (
FinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))
) := by rfl

example (q : Nat → Nat) : FinalGrowingSources q ↔ (
(∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
  (∃ a b, a<2 ∧ b<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15])
) := by rfl
