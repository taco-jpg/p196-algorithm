import P196.OriginalMotifRawSplitPotential

set_option autoImplicit false
set_option Elab.async false

example : (Nat → Nat → Int) → Nat → Int :=
  @P196.OriginalMotifRawSplitPotential.rawSplitPotential

example (F : Nat → Nat → Int) (q : Nat) (hq : q ≤ 18) (L U : Int)
    (hBounds : ∀ a u : Nat, a ≤ 9 → u ≤ 9 → a + u = q →
      L ≤ F a u ∧ F a u ≤ U) :
    L ≤ P196.OriginalMotifRawSplitPotential.rawSplitPotential F q ∧
      P196.OriginalMotifRawSplitPotential.rawSplitPotential F q ≤ U :=
  P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds F q hq L U hBounds

example (F G : Nat → Nat → Int) (q q' a' u' : Nat) (w : Int)
    (hq : q ≤ 18) (ha' : a' ≤ 9) (hu' : u' ≤ 9)
    (hTarget : a' + u' = q')
    (hStep : ∀ a u : Nat, a ≤ 9 → u ≤ 9 → a + u = q →
      F a u + w ≤ G a' u') :
    P196.OriginalMotifRawSplitPotential.rawSplitPotential F q + w ≤
      P196.OriginalMotifRawSplitPotential.rawSplitPotential G q' :=
  P196.OriginalMotifRawSplitPotential.raw_split_potential_transport
    F G q q' a' u' w hq ha' hu' hTarget hStep

#print axioms P196.OriginalMotifRawSplitPotential.rawSplitPotential
#print axioms P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds
#print axioms P196.OriginalMotifRawSplitPotential.raw_split_potential_transport
