import P196.Direct196Nongrowth.KOneFirstPair

open DecimalDigits FoldedDecimal Direct196Nongrowth.KOneFirstPair

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (hW : 2 ≤ W) (hG : carry q W = 1)
    (hLow : ∀ i, i < W+1 → nextColumns q W i ≤ 9) :
    FirstPairCases q W :=
  @Direct196Nongrowth.KOneFirstPair.growing_all_low_first_pair q W ha hW hG hLow

#print axioms Direct196Nongrowth.KOneFirstPair.growing_all_low_first_pair

example
    (q : Nat → Nat) (W : Nat)
    (h : FirstPairCases q W) (hOuter : q 0 = 18) :
    (q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (W-1) = 0 ∧
      nextColumns q W 1 = 9) ∨
    (q 1 = 9 ∧ carry q 2 = 1 ∧
      carry q (W-1) = carry q (W-2) ∧
      nextColumns q W 1 = 8 + carry q (W-2)) :=
  @Direct196Nongrowth.KOneFirstPair.first_pair_outer_eighteen q W h hOuter

#print axioms Direct196Nongrowth.KOneFirstPair.first_pair_outer_eighteen

/- Supplemental full-interface check; the primary axiom queries above cover this endpoint. -/
example
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (hW : 2 ≤ W) (hG : carry q W = 1)
    (hLow : ∀ i, i < W+1 → nextColumns q W i ≤ 9) :
    10 ≤ q 0 ∧ q 0 ≤ 18 ∧
    carry q 1 = 1 ∧ nextColumns q W 0 + 9 = q 0 ∧
    ((q 0 + q 1 ≤ 18 ∧
        carry q 2 = 0 ∧ carry q (W-1) = 0 ∧
        nextColumns q W 1 + 9 = q 0 + q 1) ∨
     (q 1 = 9 ∧
        carry q 2 = 1 ∧
        carry q (W-1) = carry q (W-2) ∧
        nextColumns q W 1 + 10 = q 0 + carry q (W-2)) ∨
     (10 ≤ q 1 ∧ q 0 + q 1 ≤ 27 ∧
        carry q 2 = 1 ∧ carry q (W-1) = 1 ∧
        nextColumns q W 1 + 18 = q 0 + q 1)) :=
  @growing_all_low_first_pair q W ha hW hG hLow


