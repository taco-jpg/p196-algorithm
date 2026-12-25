import P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile.nongrowing_inverse :
  ∀ (q : Nat → Nat) (L a b c : Nat) (_hq : Admissible L q) (_hL : 4 ≤ L)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hg : carry q L = 0)
    (_h0 : nextColumns q L 0 = 6)
    (_h1 : nextColumns q L 1 = 12+5*a)
    (_h2 : nextColumns q L 2+10*a = 12+4*b)
    (_h3 : nextColumns q L 3 = 1+10*b+(4+a)*c),
    q 0 = 3 ∧ q 1 = 6+2*a ∧ q 2 = 6+5*a+2*b ∧ q 3 = 5*b+2*c ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = a ∧ carry q 4 = 0 ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = a ∧ carry q (L-3) = 0 ∧
      carry q (L-4)+a = 1+a*c)
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile.nongrowing_inverse

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile.growing_nongrowing_bits :
  ∀ (q : Nat → Nat) (L a b c : Nat) (_hq : Admissible L q) (_hL : 4 ≤ L)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hg : carry q L = 1),
    let W := nextWidth q L
    let r := nextColumns q L
    let s := nextColumns r W
    carry r W = 0 → s 0 = 6 → s 1 = 12+5*a →
      s 2+10*a = 12+4*b → s 3 = 1+10*b+(4+a)*c →
      1 ≤ b+c ∧ (a = 1 → b = 1 ∧ c = 1))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile.growing_nongrowing_bits

