import P196.Direct196Overflow.ZeroGap196

/-! The forced previous S prefix excludes boundary widths2*m+6 and2*m+7.
This is a separate strengthening; existing Gate7 statements are unchanged. -/
namespace Direct196Overflow.ZeroGapBImageWidth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection

set_option Elab.async false

private theorem source_markers (m : Nat) :
    (ZeroGapB.source m).getD (m + 2) 0 = 15 ∧
    (ZeroGapB.source m).getD (m + 3) 0 = 5 := by
  constructor
  · change (List.replicate m 9 ++ [15,5]).getD m 0 = 15
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp
  · change (List.replicate m 9 ++ [15,5]).getD (m + 1) 0 = 5
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show m + 1 - m = 1 by omega] <;> rfl

private theorem source_large_width (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q)
    (hp : wordPrefix q (m + 4) = ZeroGapB.source m)
    (hlarge : 2 * m + 6 ≤ L) :
    2 * m + 8 ≤ L := by
  have hreturn : q (m + 2) = 15 :=
    (ZeroGapBWhole.prefix_value q (m + 4) (ZeroGapB.source m)
      hp (m + 2) (by omega)).trans (source_markers m).1
  have hlast : q (m + 3) = 5 :=
    (ZeroGapBWhole.prefix_value q (m + 4) (ZeroGapB.source m)
      hp (m + 3) (by omega)).trans (source_markers m).2
  by_cases hwide : 2 * m + 8 ≤ L
  · exact hwide
  · exfalso
    have hcases : L = 2 * m + 6 ∨ L = 2 * m + 7 := by omega
    rcases hcases with hshort | hshort
    · have hs := ha.2.2.2.1 (m + 2) (by omega)
      have hreflect : L - 1 - (m + 2) = m + 3 := by omega
      rw [hreturn, hreflect, hlast] at hs
      omega
    · have hcentre : m + 3 = L - 1 - (m + 3) := by omega
      have heven := ha.2.2.2.2 (m + 3) (by omega) hcentre
      rw [hlast] at heven
      omega

/-- A fitting actual B image is complete with even gap, or has width at
least twice the fitting B-prefix length. -/
theorem actual_image_dichotomy (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q)
    (hfit : m + 4 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) (m + 4) = ZeroGapB.target m 11) :
    (nextWidth q L = m + 4 ∧ m % 2 = 0) ∨
      2 * m + 8 ≤ nextWidth q L := by
  have hsource := ZeroGapBActual.actual_pair_image q L m 11 ha hfit
    (Or.inr rfl) hp
  have hwidth : nextWidth q L = L := by
    simp [nextWidth, hsource.2.1]
  rcases ZeroGapBWhole.actual_image_dichotomy q L m ha hfit hp with
    hfull | hlarge
  · exact Or.inl hfull
  · right
    have hlarge' : 2 * m + 6 ≤ L := by simpa only [hwidth] using hlarge
    have hresult := source_large_width q L m ha hsource.2.2 hlarge'
    simpa only [hwidth] using hresult

/-- Retain the actual previous196 canonical word and S prefix while
strengthening the nonfull width alternative. -/
theorem previous_B_prefix (t L m b : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11)
    (hfit : m + 4 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L) := by
  obtain ⟨rfl,e,hprev,hcarry,hsource,hwidth⟩ :=
    ZeroGap196.previous_B_prefix t L m b d ht hcan hb hfit hp
  refine ⟨rfl,e,hprev,hcarry,hsource,?_⟩
  rcases hwidth with hfull | hlarge
  · exact Or.inl hfull
  · exact Or.inr (source_large_width (columnSum e L) L m
      (NormalizationBridge.canonical_admissible _ _ _ hprev) hsource hlarge)

#print axioms actual_image_dichotomy
#print axioms previous_B_prefix

end Direct196Overflow.ZeroGapBImageWidth
