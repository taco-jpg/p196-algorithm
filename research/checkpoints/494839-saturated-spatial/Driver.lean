import P196.OriginalMotifSaturatedSpatial

open P196.OriginalMotifSaturatedInverseCells P196.OriginalMotifSaturatedSpatial
set_option autoImplicit false
set_option Elab.async false

example : ∀ (N : Nat) (a b l h : Nat → Nat → Nat),
    Prop :=
  @P196.OriginalMotifSaturatedSpatial.FlatGrowthColumns

#print axioms P196.OriginalMotifSaturatedSpatial.FlatGrowthColumns

example : ∀ (k i q : Nat) (l h b : Nat → Nat → Nat),
    Prop :=
  @P196.OriginalMotifSaturatedSpatial.ShiftedFamily

#print axioms P196.OriginalMotifSaturatedSpatial.ShiftedFamily

example : ∀ (N k : Nat) (a b l h : Nat → Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ j, j < N → ∀ t, a j t ≤ 9)
    (hb : ∀ j, j < N → ∀ t, b j t ≤ 9)
    (hl : ∀ j, j ≤ N → ∀ t, l j t ≤ 1)
    (he : FlatGrowthColumns N a b l h)
    (hf : ShiftedFamily k N 0 l h b),
    ∀ q, q ≤ N → ShiftedFamily k (N-q) q l h b :=
  @P196.OriginalMotifSaturatedSpatial.inverse_family_across_columns

#print axioms P196.OriginalMotifSaturatedSpatial.inverse_family_across_columns

example : ∀ (N k : Nat) (a b l h : Nat → Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ j, j < N → ∀ t, a j t ≤ 9)
    (hb : ∀ j, j < N → ∀ t, b j t ≤ 9)
    (hl : ∀ j, j ≤ N → ∀ t, l j t ≤ 1)
    (he : FlatGrowthColumns N a b l h)
    (hf : ShiftedFamily k N 0 l h b)
    (hl0 : ∀ t, l 0 t = 0)
    (hb0 : ∀ r, b 0 (2*r+2) = 1),
    False :=
  @P196.OriginalMotifSaturatedSpatial.inverse_family_columns_impossible

#print axioms P196.OriginalMotifSaturatedSpatial.inverse_family_columns_impossible

