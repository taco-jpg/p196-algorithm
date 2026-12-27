import P196.Direct196Nongrowth.KOneEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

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

#print axioms Direct196Nongrowth.KOneEighteenIncoming.same_physical_eighteen_incoming
