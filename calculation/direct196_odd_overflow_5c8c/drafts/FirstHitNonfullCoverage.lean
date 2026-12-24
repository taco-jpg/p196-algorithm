import P196.Direct196Overflow.AFirstHitReducedCoverage
import P196.Direct196Overflow.BFullExclusion

/-!
Remove both complete-word alternatives from the actual overflowing
first-palindrome coverage. Every nonfull branch, follower source,
canonical predecessor, original time, and the final carry-one premise
is retained. This does not address a nongrowth final palindrome step.
-/
namespace Direct196Overflow.FirstHitNonfullCoverage

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

theorem actual_first_hit_overflow_nonfull_coverage (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
         (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L) := by
  rcases AFirstHitReducedCoverage.actual_first_hit_overflow_gap_coverage
      t L d (by omega) hcan hc hfirst hpal with hA | hB
  · exact Or.inl hA
  · obtain ⟨m,hm,hfit,hprefix,e,he,hce,hsource,hwidth⟩ := hB
    rcases hwidth with ⟨hL,_⟩ | hwide
    · subst L
      exact False.elim
        (BFullExclusion.actual_full_B_impossible t m d ht hm hcan hprefix)
    · exact Or.inr ⟨m,hm,hfit,hprefix,e,he,hce,hsource,hwide⟩

#print axioms actual_first_hit_overflow_nonfull_coverage

end Direct196Overflow.FirstHitNonfullCoverage
