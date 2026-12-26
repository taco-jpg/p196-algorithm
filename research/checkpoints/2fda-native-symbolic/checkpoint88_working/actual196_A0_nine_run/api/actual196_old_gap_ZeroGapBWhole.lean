import P196.Direct196Overflow.ZeroGapBActual
import P196.Agent104P620Witness.Agent124PrefixK

/-!
# Whole-word width and centre restrictions for the B zero-gap family

A fitting B prefix in an admissible current word is either the whole word
or leaves room for its reflected return. Parity of the gap in the whole-word
case requires an actual previous image: the forced previous centre is nine.
The current B word alone does not supply that parity conclusion.
-/
namespace Direct196Overflow.ZeroGapBWhole

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection Agent124.PrefixK

set_option Elab.async false

theorem prefix_value (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hp : wordPrefix q k = w) (i : Nat) (hi : i < k) :
    q i = w.getD i 0 := by
  have he : (List.range k).map q = w := by
    simpa only [wordPrefix_eq_range_map] using hp
  exact (getD_range_map q k i hi).symm.trans
    (congrArg (fun a : List Nat => a.getD i 0) he)

private theorem block_value (a b x m : Nat) (tail : List Nat) (i : Nat)
    (hlo : 2 ≤ i) (hhi : i < m + 2) :
    (a :: b :: (List.replicate m x ++ tail)).getD i 0 = x := by
  have hi : i - 2 < m := by omega
  rw [show i = (i - 2) + 2 by omega]
  change (List.replicate m x ++ tail).getD (i - 2) 0 = x
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_replicate, hi]

private theorem target_return (m : Nat) :
    (ZeroGapB.target m 11).getD (m + 2) 0 = 11 := by
  change (List.replicate m 0 ++ [11,11]).getD m 0 = 11
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

/-- The first returned eleven is at j=m+2. Widths strictly between j+2
and 2*j+2 contradict either reflection into the zero gap or centre parity. -/
theorem width_dichotomy (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hfit : m + 4 ≤ L)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11) :
    L = m + 4 ∨ 2 * m + 6 ≤ L := by
  by_cases hfull : L = m + 4
  · exact Or.inl hfull
  · right
    by_cases hwide : 2 * m + 6 ≤ L
    · exact hwide
    · exfalso
      have hj : m + 2 < L := by omega
      have hreturn : q (m + 2) = 11 :=
        (prefix_value q (m + 4) (ZeroGapB.target m 11) hp
          (m + 2) (by omega)).trans (target_return m)
      let r := L - 1 - (m + 2)
      have hrlo : 2 ≤ r := by dsimp [r]; omega
      have hrhi : r ≤ m + 2 := by dsimp [r]; omega
      by_cases hcentre : r = m + 2
      · have hc := ha.2.2.2.2 (m + 2) hj hcentre.symm
        rw [hreturn] at hc
        omega
      · have hrlt : r < m + 2 := by omega
        have hv := prefix_value q (m + 4) (ZeroGapB.target m 11) hp r (by omega)
        have hz : (ZeroGapB.target m 11).getD r 0 = 0 :=
          block_value 11 11 0 m [11,11] r hrlo hrlt
        have hzero : q r = 0 := hv.trans hz
        have hs := ha.2.2.2.1 (m + 2) hj
        change q (m + 2) = q r at hs
        omega

/-- A complete actual B image has an even gap. The previous admissible word,
not merely symmetry of the current word, excludes an odd centre nine. -/
theorem full_image_even (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hwidth : nextWidth q L = m + 4)
    (hp : wordPrefix (nextColumns q L) (m + 4) = ZeroGapB.target m 11) :
    m % 2 = 0 := by
  have hprev := ZeroGapBActual.actual_pair_image q L m 11 ha (by omega)
    (Or.inr rfl) hp
  have hc := hprev.2.1
  have hs := hprev.2.2
  have hL : L = m + 4 := by
    simpa [nextWidth, hc] using hwidth
  by_cases heven : m % 2 = 0
  · exact heven
  · exfalso
    have hmod := Nat.mod_lt m (show 0 < 2 by decide)
    have hodd : m % 2 = 1 := by omega
    let i := L / 2
    have hiL : i < L := by dsimp [i]; omega
    have hi2 : 2 ≤ i := by dsimp [i]; omega
    have him : i < m + 2 := by dsimp [i]; omega
    have hcentre : i = L - 1 - i := by dsimp [i]; omega
    have hv := prefix_value q (m + 4) (ZeroGapB.source m) hs i (by omega)
    have hnine : (ZeroGapB.source m).getD i 0 = 9 :=
      block_value 5 15 9 m [15,5] i hi2 him
    have hqi : q i = 9 := hv.trans hnine
    have hpar := ha.2.2.2.2 i hiL hcentre
    rw [hqi] at hpar
    omega

/-- Source-bound form of the dichotomy, with the centre restriction retained
only in the full-word branch. There is no assumed previous-width margin. -/
theorem actual_image_dichotomy (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hfit : m + 4 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) (m + 4) = ZeroGapB.target m 11) :
    (nextWidth q L = m + 4 ∧ m % 2 = 0) ∨
      2 * m + 6 ≤ nextWidth q L := by
  have hnext := CarryHistory.iterPairs_admissible q L 1 ha
  change Admissible (nextWidth q L) (nextColumns q L) at hnext
  rcases width_dichotomy (nextColumns q L) (nextWidth q L) m hnext hfit hp with
    hfull | hwide
  · exact Or.inl ⟨hfull, full_image_even q L m ha hfull hp⟩
  · exact Or.inr hwide

#print axioms width_dichotomy
#print axioms full_image_even
#print axioms actual_image_dichotomy

end Direct196Overflow.ZeroGapBWhole
