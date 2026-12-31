import P196.Direct196History100.Scalar
import P196.Agent124ForwardInvariant.A124W3Final
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
One-step analysis of the OPEN head13 escape specification.
The accepted forward-prefix background is preserved. The additional
HeadThirteenSafe predicate is not preserved by general physical steps.

Growth always gives a successor head at most10. The only boundary for
nongrowth is source head6 with the SAME reflected inlet carry1.
The early actual1675->7436 certificate lies at times2->3, outside age108.
No theorem excluding a late actual head13 row is supplied.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenTransition

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge CarryHistory

set_option autoImplicit false
set_option Elab.async false

def HeadThirteenSafe (L : Nat) (q : Nat → Nat) : Prop :=
  q 0 ≠ 13 ∨
    ∃ i, 0 < i ∧ i < L ∧
      ¬ Direct196History100.AllowedPair (q (i - 1)) (q i)

def ForwardBackground (L : Nat) (q : Nat → Nat) : Prop :=
  Admissible L q ∧ 47 ≤ L ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)

/-- Reuse the accepted forward closure; no classifier or finite closure
is reproved here. -/
theorem background_next (L : Nat) (q : Nat → Nat)
    (hbg : ForwardBackground L q) :
    ForwardBackground (nextWidth q L) (nextColumns q L) := by
  obtain ⟨ha, h47, hm⟩ := hbg
  have hwidth := Agent124.PrefixK.width_le_nextWidth q L
  have h3 : 3 ≤ L := by omega
  refine ⟨NormalizationBridge.admissible_next q L ha, by omega, ?_⟩
  rw [← SevenColumnProjection.actual_forwardPrefix q L 3 ha h3]
  have hb : carry q (L - 3) ≤ 1 :=
    carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  exact Agent124.Forward.mem_forward (by decide) Agent124.FwdW3.closed
    (Agent124.PrefixR.wordPrefix_lt19 q L 3 ha h3)
    (SevenColumnProjection.prefix_length q 3) hm hb

theorem growth_head_le_ten (L : Nat) (q : Nat → Nat)
    (hL : 0 < L) (hg : carry q L = 1) :
    nextColumns q L 0 ≤ 10 := by
  have he := next_column_overflow_outer q L hL hg
  have hc1 : carry q 1 = q 0 / 10 := by simp [carry]
  rw [hc1] at he
  have hsplit := Nat.mod_add_div (q 0) 10
  have hmod : q 0 % 10 < 10 := Nat.mod_lt _ (by decide)
  omega

/-- Both directions use the actual terminal carry and actual reflected
inlet. Neither is selected independently. -/
theorem nongrowth_head_thirteen_iff (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hg : carry q L = 0) :
    nextColumns q L 0 = 13 ↔ q 0 = 6 ∧ carry q (L - 1) = 1 := by
  have hc0 : carry q 0 = 0 := rfl
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hg] at htop
  have hc1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.zero_add, Nat.sub_zero, hc0, hc1, hg,
    Nat.add_zero, Nat.mul_zero] at he
  have hb : carry q (L - 1) ≤ 1 :=
    carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  omega

/-- This equivalence is the exact one-step obligation. The source safe
predicate gives no information at its head6 boundary, because it is then
true by its first disjunct. -/
theorem next_safe_iff_boundary (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) :
    HeadThirteenSafe (nextWidth q L) (nextColumns q L) ↔
      ((carry q L = 0 ∧ q 0 = 6 ∧ carry q (L - 1) = 1) →
        ∃ i, 0 < i ∧ i < nextWidth q L ∧
          ¬ Direct196History100.AllowedPair
            (nextColumns q L (i - 1)) (nextColumns q L i)) := by
  constructor
  · intro hsafe hboundary
    obtain ⟨hg, h6, hb⟩ := hboundary
    have h13 := (nongrowth_head_thirteen_iff L q ha hg).mpr ⟨h6, hb⟩
    rcases hsafe with hnot | hbad
    · exact False.elim (hnot h13)
    · exact hbad
  · intro hboundary
    by_cases hg : carry q L = 0
    · by_cases h13 : nextColumns q L 0 = 13
      · have hsource := (nongrowth_head_thirteen_iff L q ha hg).mp h13
        exact Or.inr (hboundary ⟨hg, hsource.1, hsource.2⟩)
      · exact Or.inl h13
    · have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
      have hone : carry q L = 1 := by omega
      have hhead := growth_head_le_ten L q ha.1 hone
      exact Or.inl (by omega)

/-- Pull a supplied actual head13 row back once through the accepted
canonical predecessor theorem. The SAME target d,L is retained, and all
columns are linked to the SAME returned predecessor e,K. -/
theorem actual_head_thirteen_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hhead : columnSum d L 0 = 13) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      K = L ∧ carry (columnSum e K) K = 0 ∧
      columnSum e K 0 = 6 ∧ carry (columnSum e K) (K - 1) = 1 ∧
      ∀ i, i < L →
        nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨e, K, he, hW, hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hcan
  have ha := NormalizationBridge.canonical_admissible _ _ _ he
  have h13 : nextColumns (columnSum e K) K 0 = 13 :=
    (hcols 0 hcan.1).trans hhead
  have hg : carry (columnSum e K) K = 0 := by
    by_cases hz : carry (columnSum e K) K = 0
    · exact hz
    · have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
      have hone : carry (columnSum e K) K = 1 := by omega
      have hbound := growth_head_le_ten K (columnSum e K) ha.1 hone
      omega
  have hKL : K = L := by simpa [nextWidth, hg] using hW
  have hboundary := (nongrowth_head_thirteen_iff K (columnSum e K) ha hg).mp h13
  exact ⟨e, K, he, hKL, hg, hboundary.1, hboundary.2, hcols⟩

def earlyDigit (i : Nat) : Nat := ([5,7,6,1] : List Nat).getD i 0

/-- Actual times2->3 refute the unqualified transition claim.
The late condition108<=t is absent and is not contradicted here. -/
theorem early_actual_step_failure :
    Canonical 1675 earlyDigit 4 ∧
    orbit 196 2 = 1675 ∧ orbit 196 3 = 7436 ∧ step 1675 = 7436 ∧
    ¬ Palindrome 1675 ∧ ¬ Palindrome 7436 ∧
    columnSum earlyDigit 4 0 = 6 ∧
    carry (columnSum earlyDigit 4) 4 = 0 ∧
    carry (columnSum earlyDigit 4) 3 = 1 ∧
    nextWidth (columnSum earlyDigit 4) 4 = 4 ∧
    HeadThirteenSafe 4 (columnSum earlyDigit 4) ∧
    ¬ HeadThirteenSafe 4 (nextColumns (columnSum earlyDigit 4) 4) := by
  have hcan : Canonical 1675 earlyDigit 4 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  have hpairs : ∀ i, 0 < i → i < 4 →
      Direct196History100.AllowedPair
        (nextColumns (columnSum earlyDigit 4) 4 (i - 1))
        (nextColumns (columnSum earlyDigit 4) 4 i) := by
    intro i hi0 hi4
    have hc : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  have hsafe : HeadThirteenSafe 4 (columnSum earlyDigit 4) :=
    Or.inl (by decide)
  have hfail : ¬ HeadThirteenSafe 4 (nextColumns (columnSum earlyDigit 4) 4) := by
    rintro (hn | ⟨i, hi0, hi4, hbad⟩)
    · exact hn (by decide)
    · exact hbad (hpairs i hi0 hi4)
  exact ⟨hcan, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hsafe, hfail⟩

#print axioms HeadThirteenSafe
#print axioms ForwardBackground
#print axioms background_next
#print axioms growth_head_le_ten
#print axioms nongrowth_head_thirteen_iff
#print axioms next_safe_iff_boundary
#print axioms actual_head_thirteen_predecessor
#print axioms earlyDigit
#print axioms early_actual_step_failure

end Direct196Nongrowth.TwoEntryHeadThirteenTransition
