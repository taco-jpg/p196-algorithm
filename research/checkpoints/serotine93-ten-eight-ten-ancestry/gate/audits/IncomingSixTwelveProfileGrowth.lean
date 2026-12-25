import P196.Actual196NongrowthAdjacency.IncomingSixTwelveProfileGrowth

-- Complete expanded intended type. UNCOMPILED candidate; one public endpoint.
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.IncomingSixTwelveProfileGrowth.growth_into_predecessor_profile :
  ∀ (q : Nat → Nat) (L a b c : Nat) (_hq : Admissible L q)
    (_hL : 4 ≤ L) (_hg : carry q L = 1)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : nextColumns q L 0 = 6)
    (_h1 : nextColumns q L 1 = 12 + 5 * a)
    (_h2 : nextColumns q L 2 + 10 * a = 12 + 4 * b)
    (_h3 : nextColumns q L 3 = 1 + 10 * b + (4 + a) * c),
    a = 0 ∧ b = 0 ∧ c = 1 ∧
      9 ≤ L ∧ nextWidth q L = L + 1 ∧ 10 ≤ nextWidth q L ∧
      ∃ e : Nat, e ≤ 1 ∧
        q 0 = 15 ∧ q 1 = 6 + 9 * e ∧ q 2 = 15 ∧ q 3 = 9 ∧
        carry q 1 = 1 ∧ carry q 2 = e ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
        carry q (L - 1) = e ∧ carry q (L - 2) = 1 ∧
        carry q (L - 3) = 0 ∧ carry q (L - 4) = 0)

#print axioms P196.Actual196NongrowthAdjacency.IncomingSixTwelveProfileGrowth.growth_into_predecessor_profile
