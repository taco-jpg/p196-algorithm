import P196.Direct196Nongrowth.DoubleProfiles

/-! Complete nongrowth restrictions on one ordinary 196 history.
Every intermediate word is the literal successor of the supplied canonical
digits. The final carries refer to those same words at one physical width.
These are necessary conditions, without a first-hit impossibility claim. -/
namespace Direct196Nongrowth.Actual
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem two_nongrowth_palindrome_profile (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 2))) :
    ∀ i, i < L →
      LowSource (columnSum d L i) ∧
      LowGuard (columnSum d L i)
        (carry (columnSum d L) i) (carry (columnSum d L) (L - 1 - i)) := by
  let q := columnSum d L
  have hnext : nextColumns q L = columnSum (output q) L := by
    funext i
    simp only [nextColumns, show carry q L = 0 from hc0, if_true]
  have hcan1 : Canonical (orbit 196 (t + 1)) (output q) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hc0
  have hc1' : carry (columnSum (output q) L) L = 0 := by
    rw [← hnext]
    exact hc1
  have hpal1 : Palindrome (step (value (output q) L)) := by
    rw [hcan1.2.2.2]
    exact hpal
  have hsmall : ∀ i, i < L → nextColumns q L i ≤ 9 := by
    rw [hnext]
    exact (step_palindrome_iff_no_overflow (output q) L
      hcan1.1 hcan1.2.1 hcan1.2.2.1 hc1').mp hpal1
  exact small_successor_profile q L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hsmall

private theorem three_nongrowth_palindrome_iff_low (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0) :
    Palindrome (orbit 196 (t + 3)) ↔
      ∀ i, i < L → nextColumns (nextColumns (columnSum d L) L) L i ≤ 9 := by
  let q0 := columnSum d L
  let q1 := nextColumns q0 L
  have hnext0 : q1 = columnSum (output q0) L := by
    funext i
    simp only [q1, nextColumns, show carry q0 L = 0 from hc0, if_true]
  have hnext1 : nextColumns q1 L = columnSum (output q1) L := by
    funext i
    simp only [nextColumns, show carry q1 L = 0 from hc1, if_true]
  have hcan1 : Canonical (orbit 196 (t + 1)) (output q0) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hc0
  have hc1' : carry (columnSum (output q0) L) L = 0 := by
    rw [← hnext0]
    exact hc1
  have hcan2 : Canonical (orbit 196 (t + 2)) (output q1) L := by
    have h := canonical_next_no_overflow (orbit 196 (t + 1))
      (output q0) L hcan1 hc1'
    rw [← hnext0] at h
    exact h
  have hc2' : carry (columnSum (output q1) L) L = 0 := by
    rw [← hnext1]
    exact hc2
  have hiff := step_palindrome_iff_no_overflow (output q1) L
    hcan2.1 hcan2.2.1 hcan2.2.2.1 hc2'
  rw [hcan2.2.2.2, ← hnext1] at hiff
  exact hiff

/-- An exact ordinary-196 criterion, retaining the calculated mirrored
inlet sums at both earlier times. This is an iff at the same actual source. -/
theorem three_nongrowth_palindrome_iff (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0) :
    Palindrome (orbit 196 (t + 3)) ↔
      ∀ i, i < L → DoubleLowGuard (columnSum d L i)
        (carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i))
        (carry (nextColumns (columnSum d L) L) i +
          carry (nextColumns (columnSum d L) L) (L - 1 - i)) := by
  exact (three_nongrowth_palindrome_iff_low t L d hcan hc0 hc1 hc2).trans
    (two_nongrowth_small_iff (columnSum d L) L
      (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1)

theorem three_nongrowth_palindrome_profile (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3))) :
    ∀ i, i < L →
      TwoSourceGuard (columnSum d L i)
        (carry (columnSum d L) i) (carry (columnSum d L) (L - 1 - i)) ∧
      columnSum d L i ≠ 3 ∧ columnSum d L i ≠ 8 ∧
      columnSum d L i ≠ 13 ∧ columnSum d L i ≠ 18 := by
  have hsmall := (three_nongrowth_palindrome_iff_low t L d hcan hc0 hc1 hc2).mp hpal
  exact two_nongrowth_profile (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1 hsmall

theorem three_nongrowth_forbidden_impossible (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hbad : ∃ i, i < L ∧
      (columnSum d L i = 3 ∨ columnSum d L i = 8 ∨
       columnSum d L i = 13 ∨ columnSum d L i = 18)) :
    ¬ Palindrome (orbit 196 (t + 3)) := by
  intro hpal
  obtain ⟨i, hi, hbad⟩ := hbad
  have h := (three_nongrowth_palindrome_profile t L d hcan hc0 hc1 hc2 hpal i hi).2
  rcases hbad with hbad | hbad | hbad | hbad
  · exact h.1 hbad
  · exact h.2.1 hbad
  · exact h.2.2.1 hbad
  · exact h.2.2.2 hbad

#print axioms two_nongrowth_palindrome_profile
#print axioms three_nongrowth_palindrome_iff
#print axioms three_nongrowth_palindrome_profile
#print axioms three_nongrowth_forbidden_impossible
end Direct196Nongrowth.Actual
