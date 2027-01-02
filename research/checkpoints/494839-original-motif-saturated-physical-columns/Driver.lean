import P196.OriginalMotifSaturatedPhysicalColumns

open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifSaturatedInverseCells
open P196.OriginalMotifSaturatedSpatial
open P196.OriginalMotifSaturatedPhysicalColumns
set_option autoImplicit false
set_option Elab.async false

example : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hflat : ∀ r, g (2*r) = 0)
    (hgrowth : ∀ r, g (2*r+1) = 1),
    let M := grownMiddle g 7
    let W := fun t => S + M t + S
    let E := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let Q := fun t => columnSum (E t) (W t)
    let a := fun i t => E t i
    let b := fun i t => E t (W t - 1 - i)
    let lo := fun i t => carry (Q t) i
    let hi := fun i t => carry (Q t) (W t - i)
    ∃ k : Nat, k ≤ 1 ∧
      (∀ i, i < S+1 → ∀ t, a i t ≤ 9) ∧
      (∀ i, i < S+1 → ∀ t, b i t ≤ 9) ∧
      (∀ i, i ≤ S+1 → ∀ t, lo i t ≤ 1) ∧
      (∀ i, i ≤ S+1 → ∀ t, hi i t ≤ 1) ∧
      FlatGrowthColumns (S+1) a b lo hi ∧
      ShiftedFamily k (S+1) 0 lo hi b ∧
      (∀ t, lo 0 t = 0) ∧
      (∀ r, b 0 (2*r+2) = 1) :=
  @P196.OriginalMotifSaturatedPhysicalColumns.scalar_legal_alternating_columns

#print axioms P196.OriginalMotifSaturatedPhysicalColumns.scalar_legal_alternating_columns

example : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hflat : ∀ r, g (2*r) = 0)
    (hgrowth : ∀ r, g (2*r+1) = 1),
    False :=
  @P196.OriginalMotifSaturatedPhysicalColumns.scalar_legal_alternating_impossible

#print axioms P196.OriginalMotifSaturatedPhysicalColumns.scalar_legal_alternating_impossible
