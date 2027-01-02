import P196.Direct196Nongrowth.IncomingEntryFrontier

/-!
SOURCE_ONLY_UNCOMPILED_GOAL_DECLARATIONS.
These declarations record unresolved obligations on the complete original
first-hit frontier. None of these propositions is proved or assumed as
an axiom. Existing local count-one/index-two refinements do not discharge
these obligations.
-/
namespace P196.Research.Root95OpenFirstHitCoverage

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier

set_option autoImplicit false
set_option Elab.async false

/-- Unresolved original strict NonfullB exclusion; its same predecessor
and the bound2*m+9<=L remain inside the original predicate. -/
def NonfullBExclusionGoal : Prop :=
  ∀ (t L : Nat) (d : Nat → Nat),
    110 ≤ t →
    Canonical (orbit 196 t) d L →
    (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) →
    Palindrome (orbit 196 (t+1)) →
    carry (columnSum d L) L = 1 →
    Direct196Nongrowth.EntryFrontier.NonfullB t L d →
    False

/-- Unresolved whole supplied nongrowth branch. All original selected
canonical rows, clocks, later zero carries, low terminal row and complete
IncomingEntryProfiledRun are retained. This is not a new actual witness. -/
def SuppliedRunExclusionGoal (k : Nat) : Prop :=
  ∀ (t L W : Nat) (d e g : Nat → Nat),
    110 ≤ t →
    Canonical (orbit 196 t) d L →
    (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) →
    Palindrome (orbit 196 (t+1)) →
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    1 ≤ k → k ≤ 4 →
    Canonical (orbit 196 (t-k)) g W →
    carry (columnSum g W) W = 1 →
    (∀ s, t-k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L k W d e g →
    False

def TwoRunExclusionGoal : Prop := SuppliedRunExclusionGoal 2
def FourRunExclusionGoal : Prop := SuppliedRunExclusionGoal 4

#check NonfullBExclusionGoal
#print axioms NonfullBExclusionGoal
#check SuppliedRunExclusionGoal
#print axioms SuppliedRunExclusionGoal
#check TwoRunExclusionGoal
#print axioms TwoRunExclusionGoal
#check FourRunExclusionGoal
#print axioms FourRunExclusionGoal

end P196.Research.Root95OpenFirstHitCoverage
