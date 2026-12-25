import P196.Direct196Overflow.AZeroTenLayerActual
import P196.Direct196Overflow.AZeroFollowerElevenExclusion

/-!
Combine the finite ten-layer restriction with the all-width follower11
obstruction on the SAME original witnesses. This source keeps the full
ancestry, all complete maps, every original width condition and the B clause.
The actual196 endpoint retains its explicit t>=110 hypothesis.
Both imported new results remain subject to their own native verification.
-/
namespace Direct196Overflow.AZeroTwoCaseFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def TwoCaseFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ m ≤ 7 ∧
      (m=5 ∨ m=6) ∧ b=0 ∧
      ((m=5 ∧ (b=0 ∨ b=11)) ∨ (m=6 ∧ b=0)) ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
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

/-- No independent existential witness is substituted: the original
three-case witness is returned with m=5 or6 and b=0. -/
theorem three_case_frontier_two_cases
    (t L : Nat) (d : Nat → Nat)
    (hfront : AZeroTenLayerActual.ThreeCaseFrontier t L d) :
    TwoCaseFrontier t L d := by
  unfold TwoCaseFrontier
  rcases hfront with hA | hB
  · obtain ⟨m,b,hm,hm7,hcases,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      hrows,hwidth,hed,hfe,hhistory⟩ := hA
    have hb0 : b = 0 := by
      rcases hb with hz | hb11
      · exact hz
      · rcases hrows with ⟨hz,_,_,_,_⟩ | ⟨_,hpe,_,hpf,hL⟩
        · omega
        · have hpd : wordPrefix (columnSum d L) (m+5) =
              ZeroGapA.target m 11 := by
            simpa only [hb11] using hprefix
          exact False.elim
            (AZeroFollowerElevenExclusion.physical_eleven_follower_impossible
              L m (columnSum f (L-1)) (columnSum e L) (columnSum d L)
              hL (NormalizationBridge.canonical_admissible _ _ _ hf)
              (NormalizationBridge.canonical_admissible _ _ _ he)
              hcf hce hpf hpe hpd hfe hed)
    have hm56 : m=5 ∨ m=6 := by
      rcases hcases with h5 | h6
      · exact Or.inl h5.1
      · exact Or.inr h6.1
    exact Or.inl
      ⟨m,b,hm,hm7,hm56,hb0,hcases,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
        hrows,hwidth,hed,hfe,hhistory⟩
  · exact Or.inr hB

/-- The late first-overflowing-hit A alternatives are restricted to
m=5,b=0 or m=6,b=0; no actual realization is claimed. B and all original witness data are retained. -/
theorem actual_first_hit_overflow_two_case_frontier
    (t L : Nat) (d : Nat → Nat) (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) :
    TwoCaseFrontier t L d := by
  exact three_case_frontier_two_cases t L d
    (AZeroTenLayerActual.actual_first_hit_overflow_three_case_frontier
      t L d ht hcan hc hfirst hpal)

#print axioms three_case_frontier_two_cases
#print axioms actual_first_hit_overflow_two_case_frontier
end Direct196Overflow.AZeroTwoCaseFrontier
