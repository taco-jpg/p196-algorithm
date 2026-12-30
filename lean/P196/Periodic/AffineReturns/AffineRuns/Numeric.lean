import P196.Periodic.AffineReturns.AffineRuns.Sums
import P196.Foundations.LychrelDigitSums

/-! Physical width constraints from the actual ordinary decimal operation. -/

namespace PaperAffineRuns

open DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalQuantitativeMass

theorem iter_width_bounds (q : Nat → Nat) (L t : Nat) :
    L ≤ (iterPairs q L t).1 ∧ (iterPairs q L t).1 ≤ L + t := by
  induction t with
  | zero => simp [iterPairs]
  | succ t ih =>
    change L ≤ nextWidth (iterPairs q L t).2 (iterPairs q L t).1 ∧
      nextWidth (iterPairs q L t).2 (iterPairs q L t).1 ≤ L + (t + 1)
    unfold nextWidth
    split <;> omega

/-- Each actual positive ordinary iterate adds either zero or one decimal
place, with all intervening canonical representations supplied by the
schoolbook normalization theorem. -/
theorem ordinary_width_bounds (n t : Nat) (hn : 0 < n) :
    decimalLength n ≤ decimalLength (Lychrel196.orbit n t) ∧
      decimalLength (Lychrel196.orbit n t) ≤ decimalLength n + t := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d (columnSum d L) L t hc
    (fun _ _ => rfl)
  rw [decimalLength_of_canonical n d L hc,
    decimalLength_of_canonical _ e _ he]
  exact iter_width_bounds _ L t

/-- A uniform return on a complete independent integer orthant. `seed`
is the actual positive integer represented by the canonical template;
`width` is its ordinary decimal length, not a proposed abstract budget. -/
structure UniformReturn (r m : Nat) (A : Nat → Nat → Int)
    (b w N : Nat → Int) (B : Int) (seed : (Nat → Int) → Nat) : Prop where
  threshold : Orthant r (fun _ => 0) N
  weights : ∀ i, i < r → 0 < w i
  positive : ∀ x, Orthant r (fun _ => 0) x → 0 < seed x
  width : ∀ x, Orthant r (fun _ => 0) x →
    (decimalLength (seed x) : Int) = B + dot r w x
  output : ∀ x, Orthant r N x → Orthant r (fun _ => 0) (affine r A b x)
  returns : ∀ x, Orthant r N x →
    Lychrel196.orbit (seed x) m = seed (affine r A b x)

theorem UniformReturn.input_nonneg {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int) (hx : Orthant r N x) :
    Orthant r (fun _ => 0) x := by
  intro i hi
  have hN := h.threshold i hi
  have hxi := hx i hi
  dsimp at *
  omega

/-- The bounded width difference used in REPORT_215 (32) is derived
from the actual numeric return, rather than assumed as a matrix condition. -/
theorem UniformReturn.width_difference {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int) (hx : Orthant r N x) :
    0 ≤ dot r w (affine r A b x) - dot r w x ∧
      dot r w (affine r A b x) - dot r w x ≤ (m : Int) := by
  have hp := h.input_nonneg x hx
  have hb := ordinary_width_bounds (seed x) m (h.positive x hp)
  rw [h.returns x hx] at hb
  have hs := h.width x hp
  have ht := h.width (affine r A b x) (h.output x hx)
  omega

end PaperAffineRuns
