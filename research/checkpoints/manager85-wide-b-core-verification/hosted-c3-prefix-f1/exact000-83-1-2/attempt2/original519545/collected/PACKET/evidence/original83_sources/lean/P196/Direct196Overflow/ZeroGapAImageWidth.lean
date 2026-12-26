import P196.Direct196Overflow.ZeroGapAWhole

/-!
# Actual-image width refinement for the A zero-gap family

The preceding admissible word has a returned five followed by ten or
fifteen. Reflection excludes width 2*m+8. At width 2*m+9 the follower
is the odd centre, so only the even follower ten can remain.
-/
namespace Direct196Overflow.ZeroGapAImageWidth

open DecimalDigits FoldedDecimal SevenColumnProjection

set_option Elab.async false

private theorem source_return (m a : Nat) :
    (ZeroGapA.source m a).getD (m + 3) 0 = 5 := by
  change (List.replicate m 0 ++ [5,a]).getD m 0 = 5
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private theorem source_follower (m a : Nat) :
    (ZeroGapA.source m a).getD (m + 4) 0 = a := by
  change (List.replicate m 0 ++ [5,a]).getD (m + 1) 0 = a
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [List.length_replicate, show m + 1 - m = 1 by omega] <;> simp

private theorem source_restrictions (q : Nat → Nat) (L m a : Nat)
    (ha : Admissible L q) (hfit : m + 5 ≤ L)
    (hp : wordPrefix q (m + 5) = ZeroGapA.source m a) :
    (L = 2 * m + 8 → a = 5) ∧
      (L = 2 * m + 9 → a % 2 = 0) := by
  have hreturn : q (m + 3) = 5 :=
    (ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.source m a)
      hp (m + 3) (by omega)).trans (source_return m a)
  have hfollow : q (m + 4) = a :=
    (ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.source m a)
      hp (m + 4) (by omega)).trans (source_follower m a)
  constructor
  · intro hwidth
    have hs := ha.2.2.2.1 (m + 3) (by omega)
    rw [hreturn, show L - 1 - (m + 3) = m + 4 by omega, hfollow] at hs
    exact hs.symm
  · intro hwidth
    have hc := ha.2.2.2.2 (m + 4) (by omega) (by omega)
    simpa only [hfollow] using hc

/-- An actual A image with binary follower is either the exceptional
reflected whole-word width, or has the follower-dependent strict width
bound. All previous-word facts come from the actual image adapter. -/
theorem actual_image_trichotomy (q : Nat → Nat) (L m b : Nat)
    (ha : Admissible L q) (hfit : m + 5 ≤ nextWidth q L)
    (hb : b = 0 ∨ b = 11)
    (hp : wordPrefix (nextColumns q L) (m + 5) = ZeroGapA.target m b) :
    (nextWidth q L = m + 6 ∧ b = 0) ∨
      (b = 0 ∧ 2 * m + 9 ≤ nextWidth q L) ∨
      (b = 11 ∧ 2 * m + 10 ≤ nextWidth q L) := by
  rcases ZeroGapAWhole.actual_image_dichotomy q L m b ha hfit hp with
    hfull | hwide
  · exact Or.inl hfull
  · obtain ⟨hcarry,hsource⟩ :=
      ZeroGapAActual.actual_pair_image q L m b ha hfit hb hp
    have hwidth : nextWidth q L = L := by simp [nextWidth,hcarry]
    have hfitOld : m + 5 ≤ L := by omega
    rcases hsource with ⟨hb0,hsource⟩ | ⟨hb11,hsource⟩
    · have hr := source_restrictions q L m 10 ha hfitOld hsource
      have hne : L ≠ 2 * m + 8 := by
        intro he
        have hh := hr.1 he
        omega
      exact Or.inr (Or.inl ⟨hb0,by omega⟩)
    · have hr := source_restrictions q L m 15 ha hfitOld hsource
      have hne8 : L ≠ 2 * m + 8 := by
        intro he
        have hh := hr.1 he
        omega
      have hne9 : L ≠ 2 * m + 9 := by
        intro he
        have hh := hr.2 he
        omega
      exact Or.inr (Or.inr ⟨hb11,by omega⟩)

#print axioms actual_image_trichotomy

end Direct196Overflow.ZeroGapAImageWidth
