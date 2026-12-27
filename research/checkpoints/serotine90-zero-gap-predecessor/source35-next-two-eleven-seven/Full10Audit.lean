import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
set_option autoImplicit false
set_option Elab.async false

example
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 7 ≤ nextWidth q Q)
    (hHead : [nextColumns q Q 0,nextColumns q Q 1,nextColumns q Q 2,
      nextColumns q Q 3,nextColumns q Q 4,nextColumns q Q 5,nextColumns q Q 6] =
      [2,11,1,6,2,4,12]) :
    TwoElevenIncomingClockProfile v q V Q ∧ 7 ≤ Q ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [1,5,10,12,10,11,15] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,
        carry q 4,carry q 5,carry q 6,carry q 7] = [0,0,0,1,1,1,1,1] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,1,1,1,1,1,1] := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming.two_incoming_two_eleven_one_six_two_four_twelve_profile
    v q V Q hv hq hVQ hvq hW hHead

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming.two_incoming_two_eleven_one_six_two_four_twelve_profile
