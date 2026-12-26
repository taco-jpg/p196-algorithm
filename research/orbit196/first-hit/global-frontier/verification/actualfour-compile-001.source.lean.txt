import P196.Direct196Nongrowth.Actual
import P196.Direct196Nongrowth.TripleProfiles

/-!
The exact four-addition nongrowth criterion on one ordinary196 history.
All intermediate profiles are literal successors at the same physical
width. Every mirrored inlet is a calculated carry of that same profile.
The weighted residue is consumed from researcher1's three-layer theorem.
-/
namespace Direct196Nongrowth.ActualFour

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem four_nongrowth_palindrome_iff_low (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0) :
    Palindrome (orbit 196 (t + 4)) ↔
      ∀ i, i < L →
        nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L i ≤ 9 := by
  let q0 := columnSum d L
  let q1 := nextColumns q0 L
  have hnext0 : q1 = columnSum (output q0) L := by
    funext i
    simp only [q1, nextColumns, show carry q0 L = 0 from hc0, if_true]
  have hcan1 : Canonical (orbit 196 (t + 1)) (output q0) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hc0
  have hc1' : carry (columnSum (output q0) L) L = 0 := by
    rw [← hnext0]
    exact hc1
  have hc2' : carry (nextColumns (columnSum (output q0) L) L) L = 0 := by
    rw [← hnext0]
    exact hc2
  have hc3' : carry
      (nextColumns (nextColumns (columnSum (output q0) L) L) L) L = 0 := by
    rw [← hnext0]
    exact hc3
  have hiff := Actual.three_nongrowth_palindrome_iff
    (t + 1) L (output q0) hcan1 hc1' hc2' hc3'
  rw [← hnext0] at hiff
  have hbound1 : ∀ i, i < L → q1 i ≤ 18 := by
    rw [hnext0]
    exact columnSum_bounded (output q0) L (fun i _ => output_bounded q0 i)
  have hsym1 : ∀ i, i < L → q1 i = q1 (L - 1 - i) := by
    rw [hnext0]
    exact columnSum_symmetric (output q0) L
  have hlow := hiff.trans
    (two_nongrowth_small_iff q1 L hbound1 hsym1 hc1 hc2).symm
  simpa only [Nat.add_assoc] using hlow

/-- An exact all-column criterion for the fourth ordinary addition to be
a palindrome, under four literal nongrowth transitions. -/
theorem four_nongrowth_palindrome_iff (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0) :
    Palindrome (orbit 196 (t + 4)) ↔
      ∀ i, i < L → TripleLowGuard (columnSum d L i)
        (carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i))
        (carry (nextColumns (columnSum d L) L) i +
          carry (nextColumns (columnSum d L) L) (L - 1 - i))
        (carry (nextColumns (nextColumns (columnSum d L) L) L) i +
          carry (nextColumns (nextColumns (columnSum d L) L) L) (L - 1 - i)) := by
  exact (four_nongrowth_palindrome_iff_low t L d hcan hc0 hc1 hc2 hc3).trans
    (three_nongrowth_small_iff (columnSum d L) L
      (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1 hc2)

/-- A failed calculated three-layer guard at any actual source position
excludes this fourth-step palindrome. This does not assert such a position
exists along every ordinary196 history. -/
theorem four_nongrowth_bad_guard_impossible (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hbad : ∃ i, i < L ∧ ¬ TripleLowGuard (columnSum d L i)
      (carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i))
      (carry (nextColumns (columnSum d L) L) i +
        carry (nextColumns (columnSum d L) L) (L - 1 - i))
      (carry (nextColumns (nextColumns (columnSum d L) L) L) i +
        carry (nextColumns (nextColumns (columnSum d L) L) L) (L - 1 - i))) :
    ¬ Palindrome (orbit 196 (t + 4)) := by
  intro hpal
  obtain ⟨i, hi, hb⟩ := hbad
  exact hb ((four_nongrowth_palindrome_iff t L d hcan hc0 hc1 hc2 hc3).mp hpal i hi)

#print axioms four_nongrowth_palindrome_iff
#print axioms four_nongrowth_bad_guard_impossible

end Direct196Nongrowth.ActualFour
