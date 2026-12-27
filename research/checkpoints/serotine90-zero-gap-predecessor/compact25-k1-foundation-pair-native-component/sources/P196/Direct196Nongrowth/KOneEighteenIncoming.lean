import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Two-column incoming restriction for target head18 and second0 or9.
The four private scalar helpers are copied literally from source
f47ef8ea7a231805fe9d543fd7bb21c06b80b230. Its public entry theorem also
requires a third output9, which is not assumed here.
Every carry belongs to the supplied source. No orbit row is selected.
-/
namespace Direct196Nongrowth.KOneEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

private theorem growth_outer_eighteen_impossible (A c : Nat)
    (hA : A ≤ 18) (hc : c = A/10)
    (he : 18+10*c = A+1) : False := by omega

private theorem outer_eighteen (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 18) :
    A = 9 ∧ h = 0 := by omega

private theorem inner_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 0) :
    A = 0 ∧ h = 0 := by omega

private theorem inner_nine_from_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 9) :
    A = 4 ∧ h = 1 := by omega

theorem eighteen_head_incoming
    (u : Nat → Nat) (U : Nat) (hu : Admissible U u)
    (h0 : nextColumns u U 0 = 18) :
    carry u U = 0 ∧ nextWidth u U = U ∧
    u 0 = 9 ∧ carry u 1 = 0 ∧ carry u (U-1) = 0 ∧ 2 ≤ U := by
  have cb := carry_bounded u U hu.2.2.1
  have hcBound := cb U (Nat.le_refl U)
  have hcCases : carry u U = 0 ∨ carry u U = 1 := by omega
  have hc : carry u U = 0 := by
    rcases hcCases with hz | ho
    · exact hz
    · have he := next_column_overflow_outer u U hu.1 ho
      rw [h0] at he
      have hlo : carry u 1 = u 0/10 := by
        change (u 0+carry u 0)/10 = u 0/10
        rfl
      exact False.elim (growth_outer_eighteen_impossible
        (u 0) (carry u 1) (hu.2.2.1 0 hu.1) hlo he)
  have ix0 : U-1-0 = U-1 := by omega
  have ht0 : (u 0+carry u (U-1))/10 = 0 := by
    have h := (folded_carry_transition u U 0 hu.1 hu.2.2.2.1).2
    simpa only [Nat.sub_zero, ix0, hc] using h.symm
  have he0 : u 0%10+(u 0+carry u (U-1))%10 = 18 := by
    have h := (folded_emission_no_overflow u U 0 hu.1 hu.2.2.2.1 hc).symm.trans h0
    simpa only [ix0, show carry u 0 = 0 from rfl, Nat.add_zero] using h
  obtain ⟨hu0, hh1⟩ := outer_eighteen (u 0) (carry u (U-1))
    (hu.2.2.1 0 hu.1) (cb _ (Nat.sub_le _ _)) ht0 he0
  have hl1 : carry u 1 = 0 := by
    change (u 0+0)/10 = 0
    rw [hu0]
  have hWidth : nextWidth u U = U := by
    simp only [nextWidth, hc, if_true]
  have hU : 2 ≤ U := by
    by_contra hSmall
    have hPositive := hu.1
    have hOne : U = 1 := by omega
    have hMiddle : 0 = U-1-0 := by omega
    have hEven := hu.2.2.2.2 0 hu.1 hMiddle
    rw [hu0] at hEven
    omega
  exact ⟨hc, hWidth, hu0, hl1, hh1, hU⟩

theorem eighteen_zero_or_nine_incoming
    (u : Nat → Nat) (U : Nat) (hu : Admissible U u)
    (h0 : nextColumns u U 0 = 18)
    (h1 : nextColumns u U 1 = 0 ∨ nextColumns u U 1 = 9) :
    carry u U = 0 ∧ nextWidth u U = U ∧ 2 ≤ U ∧
    u 0 = 9 ∧ carry u 1 = 0 ∧ carry u (U-1) = 0 ∧
    carry u 2 = 0 ∧
    ((nextColumns u U 1 = 0 ∧ u 1 = 0 ∧ carry u (U-2) = 0) ∨
     (nextColumns u U 1 = 9 ∧ u 1 = 4 ∧ carry u (U-2) = 1)) := by
  obtain ⟨hc, hWidth, hu0, hl1, hh1, hU⟩ :=
    eighteen_head_incoming u U hu h0
  have cb := carry_bounded u U hu.2.2.1
  have hi1 : 1 < U := by omega
  have ix1 : U-1-1 = U-2 := by omega
  have ht1 : (u 1+carry u (U-2))/10 = 0 := by
    have h := (folded_carry_transition u U 1 hi1 hu.2.2.2.1).2
    simpa only [ix1, hh1] using h.symm
  have he1 : nextColumns u U 1 =
      u 1%10+(u 1+carry u (U-2))%10 := by
    have h := folded_emission_no_overflow u U 1 hi1 hu.2.2.2.1 hc
    simpa only [ix1, hl1, Nat.add_zero] using h
  rcases h1 with hz | hn
  · obtain ⟨hu1, hh2⟩ := inner_zero (u 1) (carry u (U-2))
      (hu.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 (he1.symm.trans hz)
    have hl2 : carry u 2 = 0 := by
      change (u 1+carry u 1)/10 = 0
      rw [hu1, hl1]
    exact ⟨hc, hWidth, hU, hu0, hl1, hh1, hl2, Or.inl ⟨hz, hu1, hh2⟩⟩
  · obtain ⟨hu1, hh2⟩ := inner_nine_from_zero (u 1) (carry u (U-2))
      (hu.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 (he1.symm.trans hn)
    have hl2 : carry u 2 = 0 := by
      change (u 1+carry u 1)/10 = 0
      rw [hu1, hl1]
    exact ⟨hc, hWidth, hU, hu0, hl1, hh1, hl2, Or.inr ⟨hn, hu1, hh2⟩⟩

theorem same_physical_eighteen_incoming
    (t W U : Nat) (g p : Nat → Nat)
    (hg : Canonical (orbit 196 (t-1)) g W)
    (hp : Canonical (orbit 196 (t-2)) p U)
    (hWidth : nextWidth (columnSum p U) U = W)
    (hColumns : ∀ i, i < W →
      nextColumns (columnSum p U) U i = columnSum g W i)
    (h0 : columnSum g W 0 = 18)
    (h1 : columnSum g W 1 = 0 ∨ columnSum g W 1 = 9) :
    Canonical (orbit 196 (t-1)) g W ∧
    Canonical (orbit 196 (t-2)) p U ∧
    nextWidth (columnSum p U) U = W ∧
    (∀ i, i < W →
      nextColumns (columnSum p U) U i = columnSum g W i) ∧
    U = W ∧ 2 ≤ U ∧ 2 ≤ W ∧
    Admissible U (columnSum p U) ∧
    carry (columnSum p U) U = 0 ∧
    nextWidth (columnSum p U) U = U ∧
    columnSum p U 0 = 9 ∧ carry (columnSum p U) 1 = 0 ∧
    carry (columnSum p U) (U-1) = 0 ∧ carry (columnSum p U) 2 = 0 ∧
    ((columnSum g W 1 = 0 ∧ columnSum p U 1 = 0 ∧
        carry (columnSum p U) (U-2) = 0) ∨
     (columnSum g W 1 = 9 ∧ columnSum p U 1 = 4 ∧
        carry (columnSum p U) (U-2) = 1)) := by
  have hu := NormalizationBridge.canonical_admissible _ _ _ hp
  have hNext0 : nextColumns (columnSum p U) U 0 = 18 :=
    (hColumns 0 hg.1).trans h0
  have hHead := eighteen_head_incoming (columnSum p U) U hu hNext0
  have hUW : U = W := hHead.2.1.symm.trans hWidth
  have hU : 2 ≤ U := hHead.2.2.2.2.2
  have hW : 2 ≤ W := by
    rw [← hUW]
    exact hU
  have hAt1 := hColumns 1 (by omega)
  have hNext1 : nextColumns (columnSum p U) U 1 = 0 ∨
      nextColumns (columnSum p U) U 1 = 9 := by
    rcases h1 with hz | hn
    · exact Or.inl (hAt1.trans hz)
    · exact Or.inr (hAt1.trans hn)
  obtain ⟨hc, hw, hUkeep, hp0, hl1, hh1, hl2, hCases⟩ :=
    eighteen_zero_or_nine_incoming (columnSum p U) U hu hNext0 hNext1
  refine ⟨hg, hp, hWidth, hColumns, hUW, hUkeep, hW,
    hu, hc, hw, hp0, hl1, hh1, hl2, ?_⟩
  rcases hCases with ⟨hz, hp1, hh2⟩ | ⟨hn, hp1, hh2⟩
  · exact Or.inl ⟨hAt1.symm.trans hz, hp1, hh2⟩
  · exact Or.inr ⟨hAt1.symm.trans hn, hp1, hh2⟩

#print axioms eighteen_head_incoming
#print axioms eighteen_zero_or_nine_incoming
#print axioms same_physical_eighteen_incoming

end Direct196Nongrowth.KOneEighteenIncoming
