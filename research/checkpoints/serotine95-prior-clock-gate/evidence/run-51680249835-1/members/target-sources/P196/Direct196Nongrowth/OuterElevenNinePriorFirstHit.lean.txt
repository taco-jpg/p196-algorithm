import P196.Direct196Nongrowth.StrongEntryFrontier
import P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical

/-! Add the prior119 clock classification to one SAME complete selected
actual196 first-hit tuple. Every existing field and every original sibling
hypothesis is retained; this statement does not remove any global branch. -/
namespace Direct196Nongrowth.OuterElevenNinePriorFirstHit
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.StrongEntryFrontier
open P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Preserve the full original selection and first-hit premises before
adding the necessary refinement for incoming Q=(11,9) in its k=3 branch. -/
structure Complete119FirstHit
    (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  original : StrongEntryProfiledRun t L k W d e g
  late : 110 ≤ t
  canonical_final : Canonical (orbit 196 t) d L
  no_earlier_palindrome : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)
  final_palindrome : Palindrome (orbit 196 (t + 1))
  final_carry : carry (columnSum d L) L = 0
  final_low : ∀ i, i < L → columnSum d L i ≤ 9
  k_positive : 1 ≤ k
  k_bounded : k ≤ 4
  incoming : Canonical (orbit 196 (t - k)) g W
  incoming_carry : carry (columnSum g W) W = 1
  subsequent_carries : ∀ s, t - k < s → s ≤ t →
    ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0
  prior119 : k = 3 → columnSum g W 0 = 11 → columnSum g W 1 = 9 →
    Earlier119Clock t W g

/-- The same original selected tuple gains the exhaustive000/010/100
classification. Incoming Q's second coefficient is used, not S's. -/
theorem complete119_first_hit_prior_classification
    (t L k W : Nat) (d e g : Nat → Nat)
    (hold : StrongEntryProfiledRun t L k W d e g)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hz : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hg : Canonical (orbit 196 (t - k)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - k < s → s ≤ t →
      ∀ (a : Nat → Nat) (A : Nat),
        Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0) :
    Complete119FirstHit t L k W d e g := by
  refine {
    original := hold
    late := ht
    canonical_final := hcan
    no_earlier_palindrome := hfirst
    final_palindrome := hpal
    final_carry := hz
    final_low := hlow
    k_positive := hk
    k_bounded := hk4
    incoming := hg
    incoming_carry := hov
    subsequent_carries := hlater
    prior119 := ?_
  }
  intro hk3 h0 h1
  subst k
  exact actual196_three_preceding_clock_classifier t W g (by omega) hg h0 h1

#print axioms complete119_first_hit_prior_classification
end Direct196Nongrowth.OuterElevenNinePriorFirstHit
