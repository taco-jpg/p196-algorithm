import P196.Direct196Nongrowth.StrongEntryFrontier
import P196.Actual196OneGrowthFirstHitNineZeroExclusion

/-!
An unconditional refinement of the complete actual first-hit frontier.
The SAME selected one-addition run receives the checked incoming-word
and actual predecessor restrictions. Every field of the stronger
four-addition frontier is retained.

The historical StrongEntryFrontier context and the modern one-addition
chain share only the exact Foundation and PalindromeBridge pairs.
Their other historical/current contexts must not be interchanged.
This new source has not been compiled.
-/
namespace Direct196Nongrowth.IncomingEntryFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Keep the complete stronger entry record. For the SAME k=1 witness,
also keep the checked incoming-word and actual earlier-ancestry record. -/
structure IncomingEntryProfiledRun
    (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  strong : StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g
  one : k = 1 →
    ∃ (p : Nat → Nat) (K : Nat),
      Actual196OneGrowthFirstHitNineZeroExclusion.IncomingWithoutEighteenZeroZero
        t W L K g d p

/-- The one-addition segment is built directly from the supplied actual
first-hit data; no separate entrance or reachability premise is added. -/
theorem complete_incoming_entry_profiled_run
    (t L k W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hentry : StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g)
    (hg : Canonical (orbit 196 (t - k)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hzero : carry (columnSum d L) L = 0) :
    IncomingEntryProfiledRun t L k W d e g := by
  refine ⟨hentry, ?_⟩
  intro hk
  subst k
  have hseg :
      Actual196OneGrowthFirstHitNine.FirstHitSegment t W L g d :=
    ⟨by omega, hg, hcan, hgrow, hzero, hfirst, hpal⟩
  exact
    Actual196OneGrowthFirstHitNineZeroExclusion.first_hit_k1_without_eighteen_zero_zero
      t W L g d hseg

/-- Retain the SAME latest growth witness, exact width, all subsequent
zero carries, and the complete stronger profiled run. -/
def IncomingEntryNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    IncomingEntryProfiledRun t L k W d e g

/-- All overflowing alternatives are unchanged, including the stronger
NonfullB bound 2*m+9 <= L. All k=2,3,4 fields remain present. -/
def IncomingEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  IncomingEntryNongrowthBranch t L d

/-- Refine the supplied complete disjunction without selecting a
different k, g, W, or e in its nongrowing alternative. -/
theorem complete_incoming_entry_cases
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hcases : StrongEntryFrontier.StrongEntryCases t L d) :
    IncomingEntryCases t L d := by
  rcases hcases with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry⟩ :=
      hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      complete_incoming_entry_profiled_run t L k W d e g
        ht hcan hfirst hpal hentry hg hgrow hz⟩

/-- Forget only the added k=1 information. The SAME stronger frontier
record, including every four-step field, is recovered directly. -/
theorem incoming_entry_cases_previous
    (t L : Nat) (d : Nat → Nat)
    (hcases : IncomingEntryCases t L d) :
    StrongEntryFrontier.StrongEntryCases t L d := by
  rcases hcases with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry⟩ :=
      hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry.strong⟩

/-- Every actual first hit obeys the incoming refinement. These are
exactly the original first-hit premises, with no additional hypothesis
that the orbit enters a selected prefix family. -/
theorem first_hit_incoming_entry_cases
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d := by
  exact complete_incoming_entry_cases t L d ht hcan hfirst hpal
    (StrongEntryFrontier.first_hit_strong_entry_cases t L d ht hcan hfirst hpal)

/-- The global equivalence retains the whole original disjunction.
Its k=1 arm now includes the checked actual incoming ancestry; no
claim excludes all first hits or forces a Fourteen entrance. -/
theorem not_conjecture_iff_incoming_entry_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ IncomingEntryCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ :=
      StrongEntryFrontier.not_conjecture_iff_strong_entry_frontier.mp hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      complete_incoming_entry_cases t L d ht hcan hfirst hpal hcases⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩
    exact StrongEntryFrontier.not_conjecture_iff_strong_entry_frontier.mpr
      ⟨t, L, d, ht, hcan, hfirst, hpal,
        incoming_entry_cases_previous t L d hcases⟩

#print axioms complete_incoming_entry_profiled_run
#print axioms complete_incoming_entry_cases
#print axioms incoming_entry_cases_previous
#print axioms first_hit_incoming_entry_cases
#print axioms not_conjecture_iff_incoming_entry_frontier

end Direct196Nongrowth.IncomingEntryFrontier
