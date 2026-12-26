import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 5 ≤ nextWidth q Q)
    (h0 : nextColumns q Q 0 = 2)
    (h1 : nextColumns q Q 1 = 11)
    (h2 : nextColumns q Q 2 = 3)
    (h3 : nextColumns q Q 3 = 7)
    (h4 : nextColumns q Q 4 = 7) : False := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible.two_incoming_two_eleven_three_seven_seven_impossible v q V Q hv hq hVQ hvq hW h0 h1 h2 h3 h4

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible.two_incoming_two_eleven_three_seven_seven_impossible
