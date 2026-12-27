import P196.Actual196NongrowthAdjacency.ZeroGapGrowingOneFiveTenTwelveTenElevenFifteenIncoming

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (s : Nat → Nat) (S : Nat)
    (hs : Admissible S s) (hS : 7 ≤ S)
    (hG : carry s S = 1)
    (hHead : [nextColumns s S 0,nextColumns s S 1,nextColumns s S 2,
      nextColumns s S 3,nextColumns s S 4,nextColumns s S 5,nextColumns s S 6] =
      [1,5,10,12,10,11,15]) :
    ∃ a b c d e f g : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧
      [s 0,s 1,s 2,s 3,s 4,s 5,s 6] =
        [10,4+9*a,6+9*b,6+9*c,4+9*d,7+9*e,8+9*f] ∧
      [carry s 0,carry s 1,carry s 2,carry s 3,
        carry s 4,carry s 5,carry s 6,carry s 7] = [0,1,a,b,c,d,e,f] ∧
      [carry s S,carry s (S-1),carry s (S-2),carry s (S-3),
        carry s (S-4),carry s (S-5),carry s (S-6),carry s (S-7)] =
        [1,a,b,c,d,e,f,g] := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapGrowingOneFiveTenTwelveTenElevenFifteenIncoming.growing_one_five_ten_twelve_ten_eleven_fifteen_profile s S hs hS hG hHead

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapGrowingOneFiveTenTwelveTenElevenFifteenIncoming.growing_one_five_ten_twelve_ten_eleven_fifteen_profile
