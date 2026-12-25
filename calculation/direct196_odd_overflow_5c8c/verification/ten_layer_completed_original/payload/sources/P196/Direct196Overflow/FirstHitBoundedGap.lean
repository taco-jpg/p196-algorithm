import P196.Direct196Overflow.FirstHitTwoTailFrontier
import P196.Direct196Overflow.AZeroBoundedGap

/-!
Attach the finite gap bound and accepted unique tails to the SAME
EarlierFrontier witnesses. Every original adjacent map and the complete
eight-row EarlierAHistory remain in the statement. The B clause is unchanged.
This explicit late-clock consumer does not claim an all-times finite110 gate.
-/
namespace Direct196Overflow.FirstHitBoundedGap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def BoundedEarlierFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ m ≤ 7 ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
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
            2 * m + 13 ≤ L) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [5,9] ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L)) ∧
        (∀ a, a < L →
          nextColumns (columnSum e L) L a = columnSum d L a) ∧
        (∀ a, a < L →
          nextColumns (columnSum f (L - 1)) (L - 1) a = columnSum e L a) ∧
        FirstHitEarlierHistory.EarlierAHistory t L m f) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)

/-- Refine the existing witness, rather than selecting a second gap or
an unrelated ancestry. -/
theorem earlier_frontier_bounded (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t)
    (hfront : FirstHitEarlierHistory.EarlierFrontier t L d) :
    BoundedEarlierFrontier t L d := by
  unfold BoundedEarlierFrontier
  rcases hfront with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      hrows,hwidth,hed,hfe,hhistory⟩ := hA
    have hw : 2 * m + 13 ≤ L := by
      rcases hrows with hz | he
      · rcases hz.2.2.2 with h55 | h514 | h145 | h1414
        · exact h55.2
        · exact h514.2
        · exact h145.2
        · exact h1414.2
      · exact he.2.2.2
    have hm7 := AZeroBoundedGap.earlier_history_gap_bound t L m f ht hw hhistory
    refine Or.inl ⟨m,b,hm,hm7,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      ?_,hwidth,hed,hfe,hhistory⟩
    rcases hrows with ⟨hb0,hsource,hmem,htails⟩ | ⟨hb11,hsource,hmem,hw'⟩
    · have htail := AZeroFollowerZero.actual_zero_survivor_unique
        (t - 2) (L - 1) m f (by omega) (by omega) hf hmem
      exact Or.inl ⟨hb0,hsource,hmem,htail,hw⟩
    · have htail :
          wordPrefix (columnSum f (L - 1)) (m + 5) =
            ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
        have hmem' := hmem
        rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hmem'
        simpa only [List.mem_singleton] using hmem'
      exact Or.inr ⟨hb11,hsource,hmem,htail,hw'⟩
  · exact Or.inr hB

theorem actual_first_hit_overflow_bounded_frontier
    (t L : Nat) (d : Nat → Nat) (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    BoundedEarlierFrontier t L d := by
  exact earlier_frontier_bounded t L d ht
    (FirstHitEarlierHistory.actual_first_hit_overflow_earlier_history
      t L d ht hcan hc hfirst hpal)

#print axioms earlier_frontier_bounded
#print axioms actual_first_hit_overflow_bounded_frontier
end Direct196Overflow.FirstHitBoundedGap
