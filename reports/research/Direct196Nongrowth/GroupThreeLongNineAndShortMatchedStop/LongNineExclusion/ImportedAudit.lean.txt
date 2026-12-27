import P196.Direct196Nongrowth.GroupThreeLongNineExclusion

set_option autoImplicit false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] =
      [18,16,13,5,17,6,9,9,9,9,9,9,9])  : let v := (iterPairs f L 7).2
    (iterPairs f L 7).1 = L + 4 ∧
    carry v (L + 4) = 0 ∧
    carry (nextColumns v (L + 4)) (L + 4) = 0 ∧
    carry (nextColumns (nextColumns v (L + 4)) (L + 4)) (L + 4) = 0 ∧
    ∃ i, i < L + 4 ∧ (v i = 3 ∨ v i = 8 ∨ v i = 13 ∨ v i = 18) := by
  exact P196.Direct196Nongrowth.GroupThreeLongNineExclusion.long_nine_prefix_seventh_forbidden f L hf hRoom hPrefix

#print axioms P196.Direct196Nongrowth.GroupThreeLongNineExclusion.long_nine_prefix_seventh_forbidden

example
    (t W : Nat) (f : Nat → Nat) (ht : 3 ≤ t)
    (hf : Canonical (orbit 196 (t - 3)) f W) (hRoom : 13 ≤ W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6,
      columnSum f W 7,columnSum f W 8,columnSum f W 9,columnSum f W 10,
      columnSum f W 11,columnSum f W 12] = [18,16,13,5,17,6,9,9,9,9,9,9,9])  : ¬ Palindrome (orbit 196 (t + 7)) := by
  exact P196.Direct196Nongrowth.GroupThreeLongNineExclusion.actual_long_nine_prefix_impossible t W f ht hf hRoom hPrefix

#print axioms P196.Direct196Nongrowth.GroupThreeLongNineExclusion.actual_long_nine_prefix_impossible

example
    (t W cut : Nat) (f : Nat → Nat)
    (ht : 3 ≤ t) (hf : Canonical (orbit 196 (t - 3)) f W)
    (hRoom : 2 * cut < W)
    (h0 : columnSum f W 0 = 18) (h1 : columnSum f W 1 = 16)
    (h2 : columnSum f W 2 = 13) (h3 : columnSum f W 3 = 5)
    (h4 : columnSum f W 4 = 17) (h5 : columnSum f W 5 = 6)
    (hNine : ∀ i, 6 ≤ i → i < cut → columnSum f W i = 9)
    (hPal : Palindrome (orbit 196 (t + 7)))  : cut < 13 := by
  exact P196.Direct196Nongrowth.GroupThreeLongNineExclusion.actual_precenter_six_palindrome_cut_lt_thirteen t W cut f ht hf hRoom h0 h1 h2 h3 h4 h5 hNine hPal

#print axioms P196.Direct196Nongrowth.GroupThreeLongNineExclusion.actual_precenter_six_palindrome_cut_lt_thirteen
