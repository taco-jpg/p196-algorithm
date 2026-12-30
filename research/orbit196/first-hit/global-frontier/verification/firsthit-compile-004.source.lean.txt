import P196.Direct196Overflow.Finite110
import P196.Direct196Overflow.AFirstHitReducedCoverage

/-!
An exhaustive interface from the original decimal196 conjecture to a first
palindrome on the same ordinary orbit. The accepted finite boundary and
reduced overflow coverage are reused. The nongrowth branch retains every
coefficient of the actual complete canonical word.

This module supplies neither a branch exclusion nor a conjecture verdict.
Its converse merely records that an actual first hit refutes the original
all-time statement. No predecessor or finite computation is reconstructed.
-/
namespace Direct196Nongrowth.FirstHitReduction

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

/-- The accepted nonfull A alternative, including its same-clock actual
predecessor and the two retained follower-dependent width bounds. -/
def NonfullA (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
    wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
       (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
      ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
       (b = 11 ∧ 2 * m + 10 ≤ L))

/-- The accepted B alternative. Its complete even-width case remains
explicit, alongside its nonfull case and same actual predecessor. -/
def RemainingB (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
    wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L)

/-- Exhaustive final-step cases for the same canonical source. Nongrowth
has the exact all-coefficient bound; overflow retains the reduced A/B
alternatives without asserting that any alternative is realizable. -/
def FinalCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (DecimalDigits.carry (columnSum d L) L = 0 ∧
    ∀ i, i < L → columnSum d L i ≤ 9) ∨
  (DecimalDigits.carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ RemainingB t L d))

/-- Failure of the original all-time statement supplies a first actual
hit after the reused finite110 boundary. Its canonical digits and width
belong to the immediately preceding ordinary orbit value. -/
theorem exists_first_hit_canonical_of_not_conjecture
    (hnot : ¬ Decimal196Conjecture) :
    ∃ (t L : Nat) (d : Nat → Nat),
      110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
      (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
      Palindrome (orbit 196 (t + 1)) := by
  classical
  have hex : ∃ k, Palindrome (orbit 196 k) := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    change ∀ k, ¬ Palindrome (orbit 196 k)
    intro k hk
    exact hnone ⟨k, hk⟩
  have hleast : ∀ k, Palindrome (orbit 196 k) →
      ∃ j, Palindrome (orbit 196 j) ∧
        ∀ s, s < j → ¬ Palindrome (orbit 196 s) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hearlier : ∃ j, j < k ∧ Palindrome (orbit 196 j)
      · obtain ⟨j, hj, hp⟩ := hearlier
        exact ih j hj hp
      · refine ⟨k, hk, ?_⟩
        intro s hs hp
        exact hearlier ⟨s, hs, hp⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨j, hj, hbefore⟩ := hleast k hk
  have hjlate : 110 < j := by
    apply Classical.byContradiction
    intro h
    exact Finite110.no_palindrome_through_110 j (by omega) hj
  have htime : (j - 1) + 1 = j := by omega
  obtain ⟨d, L, hcan, _, _⟩ := numeric196_width_bounds (j - 1)
  refine ⟨j - 1, L, d, by omega, hcan, ?_, ?_⟩
  · intro s hs
    exact hbefore s (by omega)
  · simpa only [htime] using hj

/-- Split a first hit by its actual final carry. The carry-zero branch
uses the original exact natural-number palindrome criterion; the carry-one
branch imports the accepted exclusion of complete A without repeating it. -/
theorem first_hit_final_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    FinalCases t L d := by
  rcases actual_overflow_cases d L hcan.2.1 with hzero | hone
  · refine Or.inl ⟨hzero, ?_⟩
    apply (step_palindrome_iff_no_overflow d L hcan.1 hcan.2.1
      hcan.2.2.1 hzero).mp
    rw [hcan.2.2.2]
    exact hpal
  · refine Or.inr ⟨hone, ?_⟩
    exact AFirstHitReducedCoverage.actual_first_hit_overflow_gap_coverage
      t L d (by omega) hcan hone hfirst hpal

/-- The original conjecture fails exactly when the actual orbit supplies
one of these complete first-hit records. Every branch shares t, d and L. -/
theorem not_conjecture_iff_first_hit_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ FinalCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_final_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

/-- An all-time proof may consume the exhaustive actual first-hit record.
The required exclusion is explicit and is not supplied by this interface. -/
theorem conjecture_iff_excluded_first_hit_frontier :
    Decimal196Conjecture ↔
      ∀ (t L : Nat) (d : Nat → Nat),
        110 ≤ t → Canonical (orbit 196 t) d L →
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) →
        Palindrome (orbit 196 (t + 1)) → FinalCases t L d → False := by
  classical
  constructor
  · intro h t L d ht hcan hfirst hpal hcases
    exact h (t + 1) hpal
  · intro hexclude
    apply Classical.byContradiction
    intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ :=
      not_conjecture_iff_first_hit_frontier.mp hnot
    exact hexclude t L d ht hcan hfirst hpal hcases

#print axioms exists_first_hit_canonical_of_not_conjecture
#print axioms first_hit_final_cases
#print axioms not_conjecture_iff_first_hit_frontier
#print axioms conjecture_iff_excluded_first_hit_frontier

end Direct196Nongrowth.FirstHitReduction
