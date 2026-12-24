import P196.Direct196Nongrowth.Profiles
import P196.Direct196Nongrowth.Triple

/-!
An exact criterion for three coherent nongrowth updates to finish with
every paired coefficient at most nine. All three mirrored carry pairs
belong to the literal successive profiles at the same physical width.
-/
namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The three-step guard keeps the source position, its reflected position,
the fixed physical width, and every actual intermediate column profile. -/
theorem three_nongrowth_small_iff (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0) :
    (∀ i, i < L →
      nextColumns (nextColumns (nextColumns q L) L) L i ≤ 9) ↔
      ∀ i, i < L →
        TripleLowGuard (q i)
          (carry q i + carry q (L - 1 - i))
          (carry (nextColumns q L) i +
            carry (nextColumns q L) (L - 1 - i))
          (carry (nextColumns (nextColumns q L) L) i +
            carry (nextColumns (nextColumns q L) L) (L - 1 - i)) := by
  have hnext0 : nextColumns q L = columnSum (output q) L := by
    funext j
    simp only [nextColumns, hc0, if_true]
  have hbound1 : ∀ j, j < L → nextColumns q L j ≤ 18 := by
    rw [hnext0]
    exact columnSum_bounded (output q) L (fun j _ => output_bounded q j)
  have hsym1 : ∀ j, j < L →
      nextColumns q L j = nextColumns q L (L - 1 - j) := by
    rw [hnext0]
    exact columnSum_symmetric (output q) L
  have hnext1 : nextColumns (nextColumns q L) L =
      columnSum (output (nextColumns q L)) L := by
    funext j
    simp only [nextColumns, hc1, if_true]
  have hbound2 : ∀ j, j < L →
      nextColumns (nextColumns q L) L j ≤ 18 := by
    rw [hnext1]
    exact columnSum_bounded (output (nextColumns q L)) L
      (fun j _ => output_bounded (nextColumns q L) j)
  have hsym2 : ∀ j, j < L →
      nextColumns (nextColumns q L) L j =
        nextColumns (nextColumns q L) L (L - 1 - j) := by
    rw [hnext1]
    exact columnSum_symmetric (output (nextColumns q L)) L
  have hpoint : ∀ i, i < L →
      (nextColumns (nextColumns (nextColumns q L) L) L i ≤ 9 ↔
        TripleLowGuard (q i)
          (carry q i + carry q (L - 1 - i))
          (carry (nextColumns q L) i +
            carry (nextColumns q L) (L - 1 - i))
          (carry (nextColumns (nextColumns q L) L) i +
            carry (nextColumns (nextColumns q L) L) (L - 1 - i))) := by
    intro i hi
    rw [next_column_eq_image (nextColumns (nextColumns q L) L) L i hi hsym2 hc2,
      next_column_eq_image (nextColumns q L) L i hi hsym1 hc1,
      next_column_eq_image q L i hi hsym hc0]
    exact triple_image_small_iff _ _ _ _ _ _ _ (hbound i hi)
      (carry_bounded q L hbound i (by omega))
      (carry_bounded q L hbound (L - 1 - i) (by omega))
      (carry_bounded (nextColumns q L) L hbound1 i (by omega))
      (carry_bounded (nextColumns q L) L hbound1 (L - 1 - i) (by omega))
      (carry_bounded (nextColumns (nextColumns q L) L) L hbound2 i (by omega))
      (carry_bounded (nextColumns (nextColumns q L) L) L hbound2
        (L - 1 - i) (by omega))
  constructor
  · intro hall i hi
    exact (hpoint i hi).mp (hall i hi)
  · intro hall i hi
    exact (hpoint i hi).mpr (hall i hi)

#print axioms three_nongrowth_small_iff

end Direct196Nongrowth
