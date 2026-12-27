import P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (x p q t : Nat → Nat) (X P Q T : Nat)
    (hx : Admissible X x) (hp : Admissible P p) (hq : Admissible Q q)
    (hXP : nextWidth x X = P) (hPQ : nextWidth p P = Q)
    (hQT : nextWidth q Q = T)
    (hxp : ∀ i, i < P → nextColumns x X i = p i)
    (hpq : ∀ i, i < Q → nextColumns p P i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 6) (h4 : t 4 = 13) (h5 : t 5 = 16) (h6 : t 6 = 8) :
    (carry q Q = 0 ∧ Q = T ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [5,2,3,3,6,18,3] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
        carry q 5,carry q 6,carry q 7] = [0,0,0,0,0,0,1,0] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,0,0,0,1,0,1]) ∨
    (carry q Q = 1 ∧ Q+1 = T ∧
      ∃ a b c d z r : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ z ≤ 1 ∧ r ≤ 1 ∧
        [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
          carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
          [1,1,a,b,c,d,z,r] ∧
        [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
          [9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*z] ∧
        [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
          carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,c,d,z] ∧
        z ≤ d ∧ z ≤ r ∧ c ≤ b) := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement.mask_twenty_four_incoming_profile_with_cut_restriction
    x p q t X P Q T hx hp hq hXP hPQ hQT hxp hpq hqt hT h0 h1 h2 h3 h4 h5 h6

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement.mask_twenty_four_incoming_profile_with_cut_restriction
