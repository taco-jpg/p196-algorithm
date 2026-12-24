import P196.Direct196Overflow.FirstHitFourteenFrontier
import P196.Direct196Overflow.AZeroOddNextFirstHit
import P196.Direct196Overflow.AZeroOddNextElevenFirstHit

/-!
The SAME two remaining A tails now require current width at least2m+15.
Both next-boundary arguments consume the selected original D/E/F rows.
The entire inherited B clause is retained. This is not an avoidance theorem.
-/
namespace Direct196Overflow.FirstHitFifteenFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def FifteenFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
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
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧
            2 * m + 15 ≤ L) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [5,9] ∧ 2 * m + 15 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)

theorem actual_first_hit_overflow_fifteen_frontier
    (t L : Nat) (d : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    FifteenFrontier t L d := by
  unfold FifteenFrontier
  rcases FirstHitFourteenFrontier.actual_first_hit_overflow_fourteen_frontier
      t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    refine Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,?_,hwidth⟩
    rcases hrows with ⟨hb0,hsource,hmem,htails⟩ | ⟨hb11,hsource,hmem,hw⟩
    · have hw : 2 * m + 14 ≤ L := by
        rcases htails with h55 | h514 | h145 | h1414
        · exact h55.2
        · exact h514.2
        · exact h145.2
        · exact h1414.2
      have htail := AZeroFollowerZero.actual_zero_survivor_unique
        (t - 2) (L - 1) m f (by omega) (by omega) hf hmem
      have hnew := AZeroOddNextFirstHit.actual_zero_follower_fifteen_width
        t L m d e f ht hcan he hf hce hcf hmem hw hc hfirst hpal
      exact Or.inl ⟨hb0,hsource,hmem,htail,hnew⟩
    · have htail :
          wordPrefix (columnSum f (L - 1)) (m + 5) =
            ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
        have hmem' := hmem
        rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hmem'
        simpa only [List.mem_singleton] using hmem'
      have hv := ZeroGapBWhole.prefix_value (columnSum e L) (m + 5)
        (ZeroGapA.source m 15) hsource (m + 4) (by omega)
      have hread : (ZeroGapA.source m 15).getD (m + 4) 0 = 15 := by
        change (List.replicate m 0 ++ [5,15]).getD (m + 1) 0 = 15
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
        rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
      have he15 : columnSum e L (m + 4) = 15 := hv.trans hread
      have hnew := AZeroOddNextElevenFirstHit.actual_eleven_follower_fifteen_width
        t L m d e f ht hcan he hf hce hcf hmem he15 hw hc hpal
      exact Or.inr ⟨hb11,hsource,hmem,htail,hnew⟩
  · exact Or.inr hB

theorem actual_first_hit_overflow_fifteen_frontier_all_times
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    FifteenFrontier t L d := by
  exact actual_first_hit_overflow_fifteen_frontier t L d
    (FirstHitClock105.palindrome_successor_late t hpal) hcan hc hfirst hpal

#print axioms actual_first_hit_overflow_fifteen_frontier
#print axioms actual_first_hit_overflow_fifteen_frontier_all_times
end Direct196Overflow.FirstHitFifteenFrontier
