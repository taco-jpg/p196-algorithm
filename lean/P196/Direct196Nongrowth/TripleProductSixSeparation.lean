import P196.Direct196Nongrowth.TripleProductSpacerProfiles

/-!
Source-only draft, excluded from the active source tree. The frozen spacer
exclusion forces a non-{6,9} coefficient between two distinct mirrored sixes.
Reflection places such a coefficient on the same inward half of the word.
The final actual196 adapter retains all four literal zero terminal carries.
The single-center control concerns only symmetry/spacer assumptions.
-/
namespace Direct196Nongrowth.TripleProductSixSeparation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TripleProductSpacerProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def SixNineAvoidance (q : Nat → Nat) (L : Nat) : Prop :=
  ∀ (i k : Nat), i + 1 + k < L → q i = 6 →
    (∀ j, j < k → q (i + 1 + j) = 9) →
    q (i + 1 + k) = 6 → False

/-- A shorter interior six would already close a forbidden prefix. -/
private theorem six_nine_interval_impossible
    (q : Nat → Nat) (L : Nat) (havoid : SixNineAvoidance q L)
    (i k : Nat) (hi : i + 1 + k < L) (hleft : q i = 6)
    (hmid : ∀ j, j < k → q (i + 1 + j) = 6 ∨ q (i + 1 + j) = 9)
    (hright : q (i + 1 + k) = 6) : False := by
  have all_nines : ∀ n, n ≤ k → ∀ r, r < n → q (i + 1 + r) = 9 := by
    intro n
    induction n with
    | zero =>
        intro _ r hr
        omega
    | succ n ih =>
        intro hnk r hr
        by_cases hrn : r < n
        · exact ih (by omega) r hrn
        · have hre : r = n := by omega
          subst r
          rcases hmid n (by omega) with hsix | hnine
          · exact False.elim
              (havoid i n (by omega) hleft (ih (by omega)) hsix)
          · exact hnine
  exact havoid i k hi hleft (all_nines k (Nat.le_refl k)) hright

private theorem six_pair_requires_separator
    (q : Nat → Nat) (L : Nat) (havoid : SixNineAvoidance q L)
    (i j : Nat) (hij : i < j) (hj : j < L)
    (hi6 : q i = 6) (hj6 : q j = 6) :
    ∃ r, i < r ∧ r < j ∧ q r ≠ 6 ∧ q r ≠ 9 := by
  classical
  apply Classical.byContradiction
  intro hnone
  let k := j - i - 1
  have hend : i + 1 + k = j := by
    dsimp [k]
    omega
  have hmid : ∀ r, r < k →
      q (i + 1 + r) = 6 ∨ q (i + 1 + r) = 9 := by
    intro r hr
    by_cases h6 : q (i + 1 + r) = 6
    · exact Or.inl h6
    · by_cases h9 : q (i + 1 + r) = 9
      · exact Or.inr h9
      · exact False.elim
          (hnone ⟨i + 1 + r, by omega, by omega, h6, h9⟩)
  exact six_nine_interval_impossible q L havoid i k (by omega)
    hi6 hmid (by simpa only [hend] using hj6)

/-- Every six with a DISTINCT reflected partner forces a later non-{6,9}
coefficient before or at the midpoint. The strict partner inequality is
essential: an odd midpoint is equal to its reflection. -/
theorem symmetric_six_requires_inner_separator
    (q : Nat → Nat) (L : Nat) (havoid : SixNineAvoidance q L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (i : Nat) (hi : i < L - 1 - i) (hi6 : q i = 6) :
    ∃ j, i < j ∧ 2 * j < L ∧ q j ≠ 6 ∧ q j ≠ 9 := by
  have href6 : q (L - 1 - i) = 6 :=
    (hs i (by omega)).symm.trans hi6
  obtain ⟨r, hir, hri, hr6, hr9⟩ :=
    six_pair_requires_separator q L havoid i (L - 1 - i)
      hi (by omega) hi6 href6
  by_cases hhalf : 2 * r < L
  · exact ⟨r, hir, hhalf, hr6, hr9⟩
  · let j := L - 1 - r
    have hij : i < j := by
      dsimp [j]
      omega
    have hjhalf : 2 * j < L := by
      dsimp [j]
      omega
    have heq : q r = q j := hs r (by omega)
    refine ⟨j, hij, hjhalf, ?_, ?_⟩
    · intro h6
      exact hr6 (heq.trans h6)
    · intro h9
      exact hr9 (heq.trans h9)

/-- Same canonical ordinary196 source, all four true nongrowth terminal
carries, its fourth-output palindrome, and a distinct reflected six. -/
theorem actual196_four_nongrowth_six_requires_inner_separator
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (i : Nat) (hi : i < L - 1 - i) (hi6 : columnSum d L i = 6) :
    ∃ j, i < j ∧ 2 * j < L ∧ columnSum d L j ≠ 6 ∧ columnSum d L j ≠ 9 := by
  have havoid : SixNineAvoidance (columnSum d L) L := by
    intro a k ha hl hm hr
    exact actual196_four_nongrowth_six_nine_spacers_impossible
      t L d hcan hc0 hc1 hc2 hc3 hpal a k ha hl hm hr
  exact symmetric_six_requires_inner_separator (columnSum d L) L havoid
    (columnSum_symmetric d L) i hi hi6

/-- A control for the logical scope of symmetry plus spacer avoidance.
It asserts no carry history, palindrome successor, or orbit membership. -/
def centralSix (m j : Nat) : Nat := if j = m then 6 else 1

private theorem centralSix_index (m j : Nat) (h : centralSix m j = 6) : j = m := by
  by_cases hj : j = m
  · exact hj
  · have hbad : 1 = 6 := by simpa only [centralSix, hj, if_false] using h
    omega

/-- A symmetric odd word with exactly one central six satisfies the
spacer exclusion. Hence these two assumptions alone cannot remove it. -/
theorem single_central_six_control (m : Nat) :
    (∀ j, j < 2 * m + 1 →
      centralSix m j = centralSix m (2 * m + 1 - 1 - j)) ∧
    SixNineAvoidance (centralSix m) (2 * m + 1) ∧
    centralSix m m = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases hjm : j = m
    · subst j
      have href : 2 * m + 1 - 1 - m = m := by omega
      rw [href]
    · have href : 2 * m + 1 - 1 - j ≠ m := by omega
      simp only [centralSix, hjm, href, if_false]
  · intro i k _hi hleft _hmid hright
    have hi := centralSix_index m i hleft
    have hj := centralSix_index m (i + 1 + k) hright
    omega
  · simp only [centralSix, if_pos rfl]

#print axioms symmetric_six_requires_inner_separator
#print axioms actual196_four_nongrowth_six_requires_inner_separator
#print axioms single_central_six_control

end Direct196Nongrowth.TripleProductSixSeparation
