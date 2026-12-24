import P196.Direct196Overflow.ZeroGap196Strong
import P196.Direct196Overflow.AOddSourceExclusion

/-! Remove only the complete-A alternative from the accepted actual
overflowing first-palindrome coverage. The final carry1 remains a premise;
both nonfull A alternatives and every B alternative are retained. -/
namespace Direct196Overflow.AFirstHitReducedCoverage
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option Elab.async false

theorem actual_first_hit_overflow_gap_coverage (t L : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t)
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
        ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L)) := by
  rcases ZeroGap196Strong.actual_overflow_gap_coverage t L d hcan hc hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,he,hce,hsource,hwidth⟩ := hA
    rcases hwidth with ⟨hL,hb0⟩ | hrest
    · subst L
      subst b
      exact False.elim
        (AOddSourceExclusion.first_hit_full_A_impossible t m d ht hm hcan hprefix hfirst)
    · exact Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,he,hce,hsource,hrest⟩
  · exact Or.inr hB

#print axioms actual_first_hit_overflow_gap_coverage
end Direct196Overflow.AFirstHitReducedCoverage
