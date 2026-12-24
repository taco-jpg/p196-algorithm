import P196.Direct196Nongrowth.EntryFrontier
import P196.Direct196Nongrowth.FourEntryStrong

/-!
The complete actual first-hit frontier with the stronger four-addition
entry record. Every four-addition restriction belongs to the SAME k,e,g,W
selected by the original entry frontier, including its t-5 predecessor.

This source must consume EntryFrontier plan002, SHA256
694f6f5b290ecf8ce69bc2e14895f0ee09c52c6e857306e667258732e40f75b2,
whose NonfullB bound is 2*m+9 <= L, together with FourEntryStrong, SHA256
c4da94babdca3fe488801515cfd85357961e8ac2d06a39c4f96fb50573483d4b.
It is source-only for a later gate, outside the frozen five-target plan.
Its dependency chain must be accepted before this module can be accepted.
No remaining alternative is asserted to occur or to be excluded.
-/
namespace Direct196Nongrowth.StrongEntryFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Retain every existing entry/profile field. When k=4, the additional
record derives the postgrowth second bound, pulls it through the SAME
incoming source, 和 retains the SAME earlier actual predecessor. -/
structure StrongEntryProfiledRun
    (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  entry : EntryFrontier.EntryProfiledRun t L k W d e g
  four : k = 4 → FourEntryStrong.StrongFourFirstHit t L W d e g

/-- Strengthen the supplied entry record without selecting another run
or assuming a postgrowth second-coefficient bound. -/
theorem complete_strong_entry_profiled_run
    (t L k W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hentry : EntryFrontier.EntryProfiledRun t L k W d e g)
    (hg : Canonical (orbit 196 (t - k)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongEntryProfiledRun t L k W d e g := by
  refine ⟨hentry, ?_⟩
  intro hk
  subst k
  exact FourEntryStrong.complete_four_first_hit
    t L W d e g ht hcan hfirst hpal hentry.full hg hov

/-- The same latest incoming growth source, all later actual zero carries,
和 the strengthened entry/profile record of its selected nongrowth block. -/
def StrongEntryNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    StrongEntryProfiledRun t L k W d e g

/-- The overflowing A/B alternatives are unchanged from strict plan002;
in particular NonfullB retains 2*m+9 <= L. Only the k=4 entry record gains
its derived second bound 和 original predecessor restrictions. -/
def StrongEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  StrongEntryNongrowthBranch t L d

/-- Every actual first hit satisfies this stronger frontier. The original
canonical source, all no-earlier-hit hypotheses, 和 the exact t+1 endpoint
are the only first-hit premises. -/
theorem first_hit_strong_entry_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : StrongEntryCases t L d := by
  obtain hover | hnongrowth :=
    EntryFrontier.first_hit_entry_cases t L d ht hcan hfirst hpal
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      complete_strong_entry_profiled_run t L k W d e g
        ht hcan hfirst hpal hentry hg hgrow⟩

/-- The original all-time conjecture fails exactly when a canonical actual
first hit meets the stronger entry frontier. No additional occurrence,
second-coefficient, or independent-predecessor hypothesis is assumed. -/
theorem not_conjecture_iff_strong_entry_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ StrongEntryCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_strong_entry_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

#print axioms complete_strong_entry_profiled_run
#print axioms first_hit_strong_entry_cases
#print axioms not_conjecture_iff_strong_entry_frontier

end Direct196Nongrowth.StrongEntryFrontier
