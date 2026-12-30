import P196.Direct196Nongrowth.Profiles
import P196.Direct196Nongrowth.Double

/-!
An exact criterion for two coherent actual nongrowth updates to finish
with every paired coefficient at most nine. The condition retains both
rounds of calculated mirrored carries at each original physical position.
-/
namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Both directions retain the same source, its literal first successor,
the unchanged physical width, and both pairs of actual incoming carries. -/
theorem two_nongrowth_small_iff (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0) :
    (∀ i, i < L → nextColumns (nextColumns q L) L i ≤ 9) ↔
      ∀ i, i < L →
        DoubleLowGuard (q i)
          (carry q i + carry q (L - 1 - i))
          (carry (nextColumns q L) i +
            carry (nextColumns q L) (L - 1 - i)) := by
  have hnext : nextColumns q L = columnSum (output q) L := by
    funext j
    simp only [nextColumns, hc0, if_true]
  have hnextBound : ∀ j, j < L → nextColumns q L j ≤ 18 := by
    rw [hnext]
    exact columnSum_bounded (output q) L (fun j _ => output_bounded q j)
  have hnextSym : ∀ j, j < L →
      nextColumns q L j = nextColumns q L (L - 1 - j) := by
    rw [hnext]
    exact columnSum_symmetric (output q) L
  have hpoint : ∀ i, i < L →
      (nextColumns (nextColumns q L) L i ≤ 9 ↔
        DoubleLowGuard (q i)
          (carry q i + carry q (L - 1 - i))
          (carry (nextColumns q L) i +
            carry (nextColumns q L) (L - 1 - i))) := by
    intro i hi
    rw [next_column_eq_image (nextColumns q L) L i hi hnextSym hc1,
      next_column_eq_image q L i hi hsym hc0]
    exact double_image_small_iff _ _ _ _ _ (hbound i hi)
      (carry_bounded q L hbound i (by omega))
      (carry_bounded q L hbound (L - 1 - i) (by omega))
      (carry_bounded (nextColumns q L) L hnextBound i (by omega))
      (carry_bounded (nextColumns q L) L hnextBound (L - 1 - i) (by omega))
  constructor
  · intro hall i hi
    exact (hpoint i hi).mp (hall i hi)
  · intro hall i hi
    exact (hpoint i hi).mpr (hall i hi)

#print axioms two_nongrowth_small_iff

end Direct196Nongrowth
