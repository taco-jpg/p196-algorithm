import P196.Actual196NongrowthAdjacency.OuterThreeBound

/-! SOURCE_ONLY_UNCOMPILED. Four complete intended imported types, with
all original arguments applied explicitly. -/
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterThreeBound
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hW : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 3) :
    (carry q L = 0 ∧ 3 ≤ L ∧ q 0 = 1 ∧
      (q 1 ≤ 10 → nextColumns q L 1 ≤ 9)) ∨
    (carry q L = 1 ∧ 2 ≤ L ∧ q 0 = 12 ∧ nextColumns q L 1 ≤ 12) := by
  exact outer_three_predecessor
    (q := q) (L := L) (ha := ha) (hW := hW) (h0 := h0)

#print axioms outer_three_predecessor

example
    (n : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical n d K) (he : Canonical (step n) e L)
    (hf : Canonical (step (step n)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3) :
    columnSum f W 1 ≤ 12 := by
  exact canonical_outer_three_second_le_twelve
    (n := n) (d := d) (e := e) (f := f) (K := K) (L := L) (W := W) (hd := hd) (he := he) (hf := hf) (hW := hW) (h0 := h0)

#print axioms canonical_outer_three_second_le_twelve

example
    (t : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical (orbit 196 t) d K)
    (he : Canonical (orbit 196 (t+1)) e L)
    (hf : Canonical (orbit 196 (t+2)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3) :
    columnSum f W 1 ≤ 12 := by
  exact actual196_outer_three_second_le_twelve
    (t := t) (d := d) (e := e) (f := f) (K := K) (L := L) (W := W) (hd := hd) (he := he) (hf := hf) (hW := hW) (h0 := h0)

#print axioms actual196_outer_three_second_le_twelve

example
    (n : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical n d K) (he : Canonical (step n) e L)
    (hf : Canonical (step (step n)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3)
    (h1 : columnSum f W 1 = 13) : False := by
  exact canonical_three_thirteen_excluded
    (n := n) (d := d) (e := e) (f := f) (K := K) (L := L) (W := W) (hd := hd) (he := he) (hf := hf) (hW := hW) (h0 := h0) (h1 := h1)

#print axioms canonical_three_thirteen_excluded

