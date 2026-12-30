import P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization DecimalPrefixObstruction
open P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo

example (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ Prefix (iterPairs q N 4).2 (iterPairs q N 4).1 10 16 2 := by
  exact no_four_step_prefix_ten_sixteen_two q N ha

example (t W : Nat) (d : Nat → Nat) (ht : 4 ≤ t)
    (hd : Canonical (orbit 196 t) d W) :
    ¬ Prefix (columnSum d W) W 10 16 2 := by
  exact actual196_after_four_no_prefix_ten_sixteen_two t W d ht hd

#print axioms P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo.no_four_step_prefix_ten_sixteen_two
#print axioms P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo.actual196_after_four_no_prefix_ten_sixteen_two
