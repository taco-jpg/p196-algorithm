import P196.Direct196Overflow.FirstHitSharpFrontier
import P196.Direct196Overflow.AZeroOddBoundary
import P196.Direct196Overflow.FirstHitClock105

/-!
Uniform remaining A width, with the same current row and two predecessors.
Only three bounds change from 2*m+12 to 2*m+13. Every original physical
witness and the entire nonfull-B clause are retained.
This is a necessary first-hit condition, not all-time avoidance.
-/
namespace Direct196Overflow.FirstHitUniformFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def UniformFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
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
        2 * m + 8 ≤ L)

theorem actual_first_hit_overflow_uniform_frontier (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    UniformFrontier t L d := by
  unfold UniformFrontier
  rcases FirstHitSharpFrontier.actual_first_hit_overflow_sharp_frontier
      t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    refine Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,?_,hwidth⟩
    rcases hrows with ⟨hb0,hsource,hmem,htails⟩ | ⟨hb11,hsource,hmem,hw⟩
    · have hbase : 2 * m + 12 ≤ L := by
        rcases htails with h55 | h514 | h145 | h1414
        · exact h55.2
        · exact h514.2
        · exact h145.2
        · omega
      have htarget0 :
          wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0 := by
        simpa only [hb0] using hprefix
      have hnew := AZeroOddBoundary.actual_zero_follower_thirteen_width
        t L m d e f ht hcan he hf hce hcf htarget0 hsource hmem hbase
        hc hfirst hpal
      refine Or.inl ⟨hb0,hsource,hmem,?_⟩
      rcases htails with h55 | h514 | h145 | h1414
      · exact Or.inl ⟨h55.1,hnew⟩
      · exact Or.inr (Or.inl ⟨h514.1,hnew⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h145.1,hnew⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1414.1,hnew⟩))
    · exact Or.inr ⟨hb11,hsource,hmem,hw⟩
  · exact Or.inr hB

theorem actual_first_hit_overflow_uniform_frontier_all_times
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    UniformFrontier t L d := by
  exact actual_first_hit_overflow_uniform_frontier t L d
    (FirstHitClock105.palindrome_successor_late t hpal) hcan hc hfirst hpal

#print axioms actual_first_hit_overflow_uniform_frontier
#print axioms actual_first_hit_overflow_uniform_frontier_all_times
end Direct196Overflow.FirstHitUniformFrontier
