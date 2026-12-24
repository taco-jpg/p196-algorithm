import P196.Direct196Overflow.FirstHitEarlierHistory

/-!
Necessary high-column witnesses for the exact nongrowing K, I, G rows
before an actual first palindrome. Reuse the existing complete nongrowth
criterion; keep the already selected canonical functions.
This source is a research draft until its own compiler and replay succeed.
-/
namespace Direct196Overflow.AZeroFirstHitMask

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

/-- A high paired coefficient in the folded half, including a possible
physical centre. Its reflected coefficient is the same original pair. -/
def FoldedHigh (d : Nat → Nat) (L : Nat) : Prop :=
  ∃ a, a < L ∧ 2*a ≤ L-1 ∧ 10 ≤ columnSum d L a

private theorem nongrowth_high (t s L : Nat) (d : Nat → Nat)
    (hs : s+1 ≤ t)
    (hcan : Canonical (orbit 196 s) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 0)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) :
    ∃ a, a < L ∧ 10 ≤ columnSum d L a := by
  by_cases hh : ∃ a, a < L ∧ 10 ≤ columnSum d L a
  · exact hh
  · exfalso
    have hsmall : ∀ a, a < L → columnSum d L a ≤ 9 := by
      intro a ha
      have hnot : ¬ 10 ≤ columnSum d L a := by
        intro hhigh
        exact hh ⟨a,ha,hhigh⟩
      omega
    have hpal : Palindrome (step (value d L)) :=
      (DecimalDigits.step_palindrome_iff_no_overflow d L
        hcan.1 hcan.2.1 hcan.2.2.1 hc).mpr hsmall
    rw [hcan.2.2.2] at hpal
    exact hfirst (s+1) hs hpal

/-- Minimality forces a high coefficient in the SAME nongrowing source,
with an exact representative in its physical folded half. -/
theorem nongrowth_before_first_hit_folded_high
    (t s L : Nat) (d : Nat → Nat)
    (hs : s+1 ≤ t)
    (hcan : Canonical (orbit 196 s) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 0)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) :
    FoldedHigh d L := by
  obtain ⟨a,ha,hhigh⟩ := nongrowth_high t s L d hs hcan hc hfirst
  by_cases hhalf : 2*a ≤ L-1
  · exact ⟨a,ha,hhalf,hhigh⟩
  · refine ⟨L-1-a,by omega,by omega,?_⟩
    rw [← columnSum_symmetric d L a ha]
    exact hhigh

/-- Apply the criterion to the already selected K, I, G functions.
No predecessor, clock, width or existential marker is reselected.
The successors J, H, F occur strictly before the proposed first hit. -/
theorem same_selected_three_folded_high
    (t L : Nat) (k i g : Nat → Nat)
    (ht : 7 ≤ t)
    (hk : Canonical (orbit 196 (t-7)) k (L-2))
    (hi : Canonical (orbit 196 (t-5)) i (L-2))
    (hg : Canonical (orbit 196 (t-3)) g (L-1))
    (hck : DecimalDigits.carry (columnSum k (L-2)) (L-2) = 0)
    (hci : DecimalDigits.carry (columnSum i (L-2)) (L-2) = 0)
    (hcg : DecimalDigits.carry (columnSum g (L-1)) (L-1) = 0)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) :
    FoldedHigh k (L-2) ∧ FoldedHigh i (L-2) ∧ FoldedHigh g (L-1) := by
  exact ⟨nongrowth_before_first_hit_folded_high t (t-7) (L-2) k
      (by omega) hk hck hfirst,
    nongrowth_before_first_hit_folded_high t (t-5) (L-2) i
      (by omega) hi hci hfirst,
    nongrowth_before_first_hit_folded_high t (t-3) (L-1) g
      (by omega) hg hcg hfirst⟩

#print axioms nongrowth_before_first_hit_folded_high
#print axioms same_selected_three_folded_high

end Direct196Overflow.AZeroFirstHitMask
