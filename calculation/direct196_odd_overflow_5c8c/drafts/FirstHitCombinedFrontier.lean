import P196.Direct196Overflow.FirstHitUniformFrontier
import P196Research13.BNonfullMinimumWidth

/-!
Combine the accepted uniform A width with the accepted strict nonfull B width.
The entire A clause is definitionally unchanged. The B clause retains its same
canonical predecessor and every existing premise, changing only 2*m+8 to 2*m+9.
This is a necessary first-hit condition, not all-time avoidance.
-/
namespace Direct196Overflow.FirstHitCombinedFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def StrictFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            ((wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 9 ≤ L)

theorem uniform_frontier_strict_B (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfront : FirstHitUniformFrontier.UniformFrontier t L d) :
    StrictFrontier t L d := by
  unfold StrictFrontier
  rcases hfront with hA | hB
  · exact Or.inl hA
  · obtain ⟨m,hm,hfit,hprefix,e,he,hce,hsource,hwide⟩ := hB
    have hstrict :=
      P196Research13.BNonfullMinimumWidth.actual_nonfull_width_strict
        t L m 11 d ht hm hcan (Or.inr rfl) hwide hprefix
    exact Or.inr ⟨m,hm,hfit,hprefix,e,he,hce,hsource,by omega⟩

theorem actual_first_hit_overflow_combined_frontier
    (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    StrictFrontier t L d := by
  exact uniform_frontier_strict_B t L d ht hcan
    (FirstHitUniformFrontier.actual_first_hit_overflow_uniform_frontier
      t L d ht hcan hc hfirst hpal)

theorem actual_first_hit_overflow_combined_frontier_all_times
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    StrictFrontier t L d := by
  exact actual_first_hit_overflow_combined_frontier t L d
    (FirstHitClock105.palindrome_successor_late t hpal) hcan hc hfirst hpal

#print axioms uniform_frontier_strict_B
#print axioms actual_first_hit_overflow_combined_frontier
#print axioms actual_first_hit_overflow_combined_frontier_all_times
end Direct196Overflow.FirstHitCombinedFrontier
