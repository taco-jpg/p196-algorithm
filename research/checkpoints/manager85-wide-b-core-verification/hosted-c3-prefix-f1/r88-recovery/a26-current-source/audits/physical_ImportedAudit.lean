import P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 12 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (hx : q 5 ≤ 8) (hx1 : q 5 = 1) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    let h := nextColumns e N
    let k := nextColumns h N
    let m := nextColumns k N
    carry e N = 0 →
    carry h N = 0 →
    carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
      e 6 = 9 ∧ (e 7 = 9 ∨ e 7 = 14 ∨ e 7 = 17) ∧
      carry e (N-6) = 1 ∧ carry h (N-6) = 1 ∧ carry k (N-6) = 1 ∧
      h 5 = 4 ∧ k 5 = 9 ∧ m 5 = 9 ∧
      h 6 = 9 ∧ k 6 = 9 ∧ m 6 = 9 ∧
      carry e (N-7) = 1 ∧ carry h (N-7) = 1 ∧ carry k (N-7) = 1 ∧
      g 6 = 7 ∧ carry g 7 = 0 ∧ carry g (W-6) = 0 ∧
      ((q 6 = 6 ∧ carry q 7 = 0 ∧ carry q (L-6) = 0) ∨
        (q 6 = 15 ∧ carry q 7 = 1 ∧ carry q (L-6) = 1)) := by
  exact physical_empty_collar_one_joint_relation q L ha hL h0 h1 h2 h3 h4 hx hx1

#check @physical_empty_collar_one_joint_relation
#print axioms physical_empty_collar_one_joint_relation
