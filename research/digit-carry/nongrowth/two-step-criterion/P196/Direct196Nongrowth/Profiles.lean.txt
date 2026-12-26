import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Scalar

/-!
Complete-profile consequences for actual nongrowth column updates.
All carries are calculated from the same supplied symmetric source word.
The two-edge result uses its literal nextColumns successor at the unchanged
physical width; no independently chosen intermediate word is introduced.
-/
namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The scalar image uses the two actual mirrored incoming carries. -/
theorem next_column_eq_image (q : Nat → Nat) (L i : Nat)
    (hi : i < L)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      image (q i) (carry q i) (carry q (L - 1 - i)) := by
  simp only [nextColumns, hc, if_true, columnSum, reflected, output, image]
  rw [← hsym i hi]

/-- Every position of a complete nongrowth predecessor of a low profile
satisfies both the coefficient alphabet and its actual carry guard. -/
theorem small_successor_profile (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0)
    (hsmall : ∀ j, j < L → nextColumns q L j ≤ 9) :
    ∀ i, i < L →
      LowSource (q i) ∧
      LowGuard (q i) (carry q i) (carry q (L - 1 - i)) := by
  intro i hi
  have hl : carry q i ≤ 1 := carry_bounded q L hbound i (by omega)
  have hh : carry q (L - 1 - i) ≤ 1 :=
    carry_bounded q L hbound (L - 1 - i) (by omega)
  have himage : image (q i) (carry q i) (carry q (L - 1 - i)) ≤ 9 := by
    rw [← next_column_eq_image q L i hi hsym hc]
    exact hsmall i hi
  exact ⟨low_source_of_image_small _ _ _ (hbound i hi) hl hh himage,
    (image_small_iff _ _ _ (hbound i hi) hl hh).mp himage⟩

/-- Two coherent actual nongrowth edges ending in a low profile impose
the exact scalar guard and exclude 3, 8, 13, and 18 at every earliest
source position. The middle profile is the literal first successor. -/
theorem two_nongrowth_profile (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L →
      nextColumns (nextColumns q L) L j ≤ 9) :
    ∀ i, i < L →
      TwoSourceGuard (q i) (carry q i) (carry q (L - 1 - i)) ∧
      q i ≠ 3 ∧ q i ≠ 8 ∧ q i ≠ 13 ∧ q i ≠ 18 := by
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
  have hmiddle := small_successor_profile (nextColumns q L) L
    hnextBound hnextSym hc1 hsmall
  intro i hi
  have hl : carry q i ≤ 1 := carry_bounded q L hbound i (by omega)
  have hh : carry q (L - 1 - i) ≤ 1 :=
    carry_bounded q L hbound (L - 1 - i) (by omega)
  have himage : LowSource
      (image (q i) (carry q i) (carry q (L - 1 - i))) := by
    rw [← next_column_eq_image q L i hi hsym hc0]
    exact (hmiddle i hi).1
  exact ⟨(low_source_image_iff _ _ _ (hbound i hi) hl hh).mp himage,
    two_nongrowth_excluded _ _ _ (hbound i hi) hl hh himage⟩

#print axioms next_column_eq_image
#print axioms small_successor_profile
#print axioms two_nongrowth_profile

end Direct196Nongrowth
