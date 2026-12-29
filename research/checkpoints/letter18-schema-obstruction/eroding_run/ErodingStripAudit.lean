import ErodingStripAccounting

open Fusion196.Loops Fusion196.Loops.ErodingAccounting
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example (a b : Strip) (r s : Nat) (v : Witness)
    (h : legal (shift a r) (shift b s) v = true) :
    boundaryWidth b + 2 * s = boundaryWidth a + 2 * r + v.flag :=
  shifted_boundary_width a b r s v h

example {a : Strip} {r s total : Nat}
    (h : ShiftedPath a r a s total) : r ≤ s :=
  no_same_boundary_macro_erosion h

example {a b : Strip} {r s total : Nat}
    (h : ShiftedPath a r b s total) (hs : s ≤ r) :
    boundaryWidth b = boundaryWidth a + 2 * (r - s) + total :=
  shrinking_path_requires_boundary_growth h hs

#print axioms word_width
#print axioms shift_width
#print axioms walk_shape
#print axioms legal_boundary_width
#print axioms legal_word_width
#print axioms shifted_boundary_width
#print axioms no_same_boundary_erosion
#print axioms path_boundary_width
#print axioms no_same_boundary_macro_erosion
#print axioms shrinking_path_requires_boundary_growth
