import Std

namespace MirroredBorrowDraft

/-- Local all-width mirrored-borrow implication.
This isolated source has not been kernel checked. -/
theorem noSmallMirrorDifference
    (L : Nat) (d b : Nat → Nat)
    (hb0 : b 0 = 0)
    (hb : ∀ i, i ≤ L → b i ≤ 1)
    (hd : ∀ i, i < L → d i ≤ 3)
    (hbalance : ∀ i, i < L →
      d i + d (L - 1 - i) + b i + b (L - 1 - i) =
        10 * (b (i + 1) + b (L - i))) :
    ∀ i, i < L → d i = 0 := by
  have hout : ∀ i, i < L → b (i + 1) = 0 := by
    intro i hi
    have hj : L - 1 - i < L := by omega
    have h₁ := hd i hi
    have h₂ := hd (L - 1 - i) hj
    have h₃ := hb i (by omega)
    have h₄ := hb (L - 1 - i) (by omega)
    have he := hbalance i hi
    omega
  have hz : ∀ j, j ≤ L → b j = 0 := by
    intro j hj
    cases j with
    | zero => exact hb0
    | succ j =>
      exact hout j (by omega)
  intro i hi
  have he := hbalance i hi
  have h₁ := hz (i + 1) (by omega)
  have h₂ := hz (L - i) (by omega)
  omega

end MirroredBorrowDraft
