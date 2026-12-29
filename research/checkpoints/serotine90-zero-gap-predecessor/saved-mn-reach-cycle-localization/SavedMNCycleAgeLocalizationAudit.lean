import P196.Direct196Nongrowth.SavedMNCycleAgeLocalization

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open P196.Direct196Nongrowth.SavedMNCycleAgeLocalization
set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n (t - 16)) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) :
    t ≤ 19 := by
  exact saved_cycle_root_age_le_nineteen n t hn d L hd hL hPrefix

example
    (n t : Nat) (hn : 0 < n) (ht : 28 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n (t - 24)) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) : False := by
  exact numeric_no_saved_cycle_closer_at_twenty_four
    n t hn ht d L hd hL hPrefix

#print axioms P196.Direct196Nongrowth.SavedMNCycleAgeLocalization.saved_cycle_root_age_le_nineteen
#print axioms P196.Direct196Nongrowth.SavedMNCycleAgeLocalization.numeric_no_saved_cycle_closer_at_twenty_four
