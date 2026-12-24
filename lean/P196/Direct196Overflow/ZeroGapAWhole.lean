import P196.Direct196Overflow.ZeroGapAActual
import P196.Direct196Overflow.ZeroGapBWhole

/-!
# Whole-word width restriction for the A zero-gap family

This is a structural consequence of current admissibility and a fitting
A prefix. No binary assumption on the follower and no lower bound on the
gap are needed. The actual-image form uses existing admissibility preservation.
-/
namespace Direct196Overflow.ZeroGapAWhole

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection Agent124.PrefixK

set_option Elab.async false

private theorem block_value (a b c x m : Nat) (tail : List Nat) (i : Nat)
    (hlo : 3 ≤ i) (hhi : i < m + 3) :
    (a :: b :: c :: (List.replicate m x ++ tail)).getD i 0 = x := by
  have hi : i - 3 < m := by omega
  rw [show i = (i - 3) + 3 by omega]
  change (List.replicate m x ++ tail).getD (i - 3) 0 = x
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_replicate, hi]

private theorem target_return (m b : Nat) :
    (ZeroGapA.target m b).getD (m + 3) 0 = 11 := by
  change (List.replicate m 0 ++ [11,b]).getD m 0 = 11
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private theorem target_follower (m b : Nat) :
    (ZeroGapA.target m b).getD (m + 4) 0 = b := by
  change (List.replicate m 0 ++ [11,b]).getD (m + 1) 0 = b
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [List.length_replicate, show m + 1 - m = 1 by omega] <;> simp

/-- A fitting A prefix either has the reflected width m+6 with follower
zero, or leaves room for the complete reflected return at width 2*m+8. -/
theorem width_dichotomy (q : Nat → Nat) (L m b : Nat)
    (ha : Admissible L q) (hfit : m + 5 ≤ L)
    (hp : wordPrefix q (m + 5) = ZeroGapA.target m b) :
    (L = m + 6 ∧ b = 0) ∨ 2 * m + 8 ≤ L := by
  have hone : q 1 = 0 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapA.target m b) hp 1 (by omega)
    simpa [ZeroGapA.target] using hv
  have hreturn : q (m + 3) = 11 :=
    (ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m b)
      hp (m + 3) (by omega)).trans (target_return m b)
  by_cases hfull : L = m + 6
  · left
    have hfollow : q (m + 4) = b :=
      (ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m b)
        hp (m + 4) (by omega)).trans (target_follower m b)
    have hs := ha.2.2.2.1 (m + 4) (by omega)
    rw [hfollow, show L - 1 - (m + 4) = 1 by omega, hone] at hs
    exact ⟨hfull, hs⟩
  · right
    by_cases hwide : 2 * m + 8 ≤ L
    · exact hwide
    · exfalso
      have hj : m + 3 < L := by omega
      let r := L - 1 - (m + 3)
      have hrlo : 1 ≤ r := by dsimp [r]; omega
      have hrhi : r ≤ m + 3 := by dsimp [r]; omega
      have hrne : r ≠ 2 := by dsimp [r]; omega
      by_cases hcentre : r = m + 3
      · have hc := ha.2.2.2.2 (m + 3) hj hcentre.symm
        rw [hreturn] at hc
        omega
      · have hrlt : r < m + 3 := by omega
        have hs := ha.2.2.2.1 (m + 3) hj
        change q (m + 3) = q r at hs
        by_cases hrone : r = 1
        · rw [hrone, hone] at hs
          omega
        · have hrthree : 3 ≤ r := by omega
          have hv := ZeroGapBWhole.prefix_value q (m + 5)
            (ZeroGapA.target m b) hp r (by omega)
          have hz : (ZeroGapA.target m b).getD r 0 = 0 :=
            block_value 11 0 11 0 m [11,b] r hrthree hrlt
          have hzero : q r = 0 := hv.trans hz
          omega

/-- The same restriction for an actual nextColumns image, retaining only
fit in the actual next width and admissibility of its source. -/
theorem actual_image_dichotomy (q : Nat → Nat) (L m b : Nat)
    (ha : Admissible L q) (hfit : m + 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) (m + 5) = ZeroGapA.target m b) :
    (nextWidth q L = m + 6 ∧ b = 0) ∨
      2 * m + 8 ≤ nextWidth q L := by
  have hnext := CarryHistory.iterPairs_admissible q L 1 ha
  change Admissible (nextWidth q L) (nextColumns q L) at hnext
  exact width_dichotomy (nextColumns q L) (nextWidth q L) m b hnext hfit hp

#print axioms width_dichotomy
#print axioms actual_image_dichotomy

end Direct196Overflow.ZeroGapAWhole
