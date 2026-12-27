import P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (q t : Nat → Nat) (Q T e f : Nat)
    (hq : Admissible Q q) (hQT : nextWidth q Q = T)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T) (he : e ≤ 1) (hf : f ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 6) (h4 : t 4 = 13)
    (h5 : t 5 = 7+9*e) (h6 : t 6 = 8+9*f) :
    (carry q Q = 0 ∧ Q = T ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
        [5,2,3,3,6,13+5*e,13+5*f-10*e] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
        carry q 5,carry q 6,carry q 7] = [0,0,0,0,0,0,1,1-e] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,0,0,0,1,1-e,1-f]) ∨
    (carry q Q = 1 ∧ Q+1 = T ∧
      ∃ a b c d z r : Nat,
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ z ≤ 1 ∧ r ≤ 1 ∧
        [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
          carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
          [1,1,a,b,c,d,z,r] ∧
        ((e = 0 ∧ f = 1 ∧ c = 1 ∧ d = 0 ∧ z = 0 ∧ 8 ≤ Q ∧
          [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
            [9,14,1+9*a,5+9*b,17,9,7] ∧
          [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
            carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,1,1,0]) ∨
        (e = 1 ∧
          [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
            [9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*f+9*z] ∧
          [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,
            carry q 5,carry q 6,carry q 7] = [0,0,1,a,b,c,d,z] ∧
          (f = 0 → z ≤ d ∧ z ≤ r) ∧
          (f = 1 → d ≤ z ∧ r ≤ z)))) := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles.ten_four_six_six_thirteen_incoming_profiles
    q t Q T e f hq hQT hqt hT he hf h0 h1 h2 h3 h4 h5 h6

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenFourSixSixThirteenIncomingProfiles.ten_four_six_six_thirteen_incoming_profiles
