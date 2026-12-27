import P196.Direct196Nongrowth.KOneEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (U : Nat) (hu : Admissible U u)
    (h0 : nextColumns u U 0 = 18) :
    carry u U = 0 ∧ nextWidth u U = U ∧
    u 0 = 9 ∧ carry u 1 = 0 ∧ carry u (U-1) = 0 ∧ 2 ≤ U := by
  exact Direct196Nongrowth.KOneEighteenIncoming.eighteen_head_incoming
    u U hu h0

example
    (u : Nat → Nat) (U : Nat) (hu : Admissible U u)
    (h0 : nextColumns u U 0 = 18)
    (h1 : nextColumns u U 1 = 0 ∨ nextColumns u U 1 = 9) :
    carry u U = 0 ∧ nextWidth u U = U ∧ 2 ≤ U ∧
    u 0 = 9 ∧ carry u 1 = 0 ∧ carry u (U-1) = 0 ∧
    carry u 2 = 0 ∧
    ((nextColumns u U 1 = 0 ∧ u 1 = 0 ∧ carry u (U-2) = 0) ∨
     (nextColumns u U 1 = 9 ∧ u 1 = 4 ∧ carry u (U-2) = 1)) := by
  exact Direct196Nongrowth.KOneEighteenIncoming.eighteen_zero_or_nine_incoming
    u U hu h0 h1

example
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
  exact Direct196Nongrowth.KOneEighteenIncoming.same_physical_eighteen_incoming
    t W U g p hg hp hWidth hColumns h0 h1

#print axioms Direct196Nongrowth.KOneEighteenIncoming.eighteen_head_incoming
#print axioms Direct196Nongrowth.KOneEighteenIncoming.eighteen_zero_or_nine_incoming
#print axioms Direct196Nongrowth.KOneEighteenIncoming.same_physical_eighteen_incoming

/- Supplemental full-interface check; the primary axiom queries above cover this endpoint. -/
example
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
      nextColumns (columnSum p U) U i = columnSum g W i) := by
  have h := Direct196Nongrowth.KOneEighteenIncoming.same_physical_eighteen_incoming
    t W U g p hg hp hWidth hColumns h0 h1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

