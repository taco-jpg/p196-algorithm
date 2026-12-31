import P196.Direct196Nongrowth.TwoEntryOneNextContractionCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

set_option autoImplicit false
set_option Elab.async false

example
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 1) (q4 : q 4 = 7) :
    v 3 = 10 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 0 ∧
    v 4 = 3 ∧ u 3 = 5 ∧ carry u 4 = 0 ∧
    carry u (L - 4) = 0 ∧ u 4 = 1 :=
  Direct196Nongrowth.TwoEntryOneNextContractionCore.retained_ng_maps_force_30951_tail_seven L u v q hu hv cu cv uv vq hL ul ub vl vb q3 q4

#print axioms Direct196Nongrowth.TwoEntryOneNextContractionCore.retained_ng_maps_force_30951_tail_seven

example
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 5 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (qb1 : carry q (W - 1) = 0) (qb2 : carry q (W - 2) = 1)
    (start : CoupledNineAt P h p g 3) (q3 : q 3 = 1) :
    GrowingCoupledNineAt W P q h p g 3 ∧
    GrowingCoupledNineAt W P q h p g 4 ∧
    h 3 = 9 ∧ h 4 = 9 ∧ p 3 = 9 ∧ p 4 = 9 ∧
    g 3 = 9 ∧ g 4 = 9 ∧ carry q 4 = 0 ∧ carry q (W - 3) = 0 ∧
    ((q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0) ∨
     (q 4 = 17 ∧ carry q 5 = 1 ∧ carry q (W - 4) = 1)) :=
  Direct196Nongrowth.TwoEntryOneNextContractionCore.one_at_retained_nine W P q h p g ctx hW q0 q1 q2 qb1 qb2 start q3

#print axioms Direct196Nongrowth.TwoEntryOneNextContractionCore.one_at_retained_nine

