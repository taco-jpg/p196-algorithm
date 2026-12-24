import P196.X07AdaptiveZeros.Local
import P196.PaperBandBudgets.Cores

/-! A protected zero interval driven by actual boundary carries at every
ordinary step. The invariant is valid even after the interval becomes empty.
Nonemptiness is reserved for applications. Existing overflow-count and paired
reserve theorems are imported without a new arithmetic claim. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory

def gapBounds (q : Nat → Nat) (L lo hi : Nat) : Nat → Nat×Nat
  | 0 => (lo,hi)
  | t+1 => gapStep (iterPairs q L t).2 (iterPairs q L t).1
      (gapBounds q L lo hi t)

theorem gapBounds_lower (q : Nat → Nat) (L lo hi t : Nat) :
    lo≤(gapBounds q L lo hi t).1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      exact Nat.le_trans ih
        (gapStep_lower (iterPairs q L t).2 (iterPairs q L t).1
          (gapBounds q L lo hi t))

theorem gapBounds_upper (q : Nat → Nat) (L lo hi t : Nat) :
    (gapBounds q L lo hi t).2≤hi := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      exact Nat.le_trans
        (gapStep_upper (iterPairs q L t).2 (iterPairs q L t).1
          (gapBounds q L lo hi t)) ih

theorem gapBounds_within_width (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hhi : hi≤L) :
    (gapBounds q L lo hi t).2≤(iterPairs q L t).1 := by
  have hb := gapBounds_upper q L lo hi t
  have hw := iter_width q L t ha
  omega

/-- Every temporal row uses its complete actual word and computed width.
There is no horizon reserve or independently chosen carry sequence. -/
theorem zero_gap_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hhi : hi≤L) (hr : Band q lo hi 0) :
    Band (iterPairs q L t).2 (gapBounds q L lo hi t).1
      (gapBounds q L lo hi t).2 0 := by
  induction t with
  | zero => exact hr
  | succ t ih =>
      exact zero_gap_step (iterPairs q L t).2 (iterPairs q L t).1
        (gapBounds q L lo hi t) (iterPairs_admissible q L t ha)
        (gapBounds_within_width q L lo hi t ha hhi) ih

/-- Direct canonical ordinary-orbit meaning of the adaptive interval. -/
theorem ordinary_zero_gap (n : Nat) (d q : Nat → Nat) (L lo hi t : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i<L → columnSum d L i=q i)
    (hhi : hi≤L) (hr : Band q lo hi 0) :
    ∃ e, Canonical (Lychrel196.orbit n t) e (iterPairs q L t).1 ∧
      Band (columnSum e (iterPairs q L t).1)
        (gapBounds q L lo hi t).1 (gapBounds q L lo hi t).2 0 := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e,hc,he⟩ := iterPairs_representation n d q L t hcan hrep
  have hb := gapBounds_within_width q L lo hi t ha hhi
  have hz := zero_gap_trajectory q L lo hi t ha hhi hr
  refine ⟨e,hc,?_⟩
  intro i hlo hii
  rw [he i (by omega)]
  exact hz i hlo hii

#print axioms gapBounds_lower
#print axioms gapBounds_upper
#print axioms gapBounds_within_width
#print axioms zero_gap_trajectory
#print axioms ordinary_zero_gap
end X07AdaptiveZeros

