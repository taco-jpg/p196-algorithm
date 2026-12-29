import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing

/-! SOURCE_ONLY_UNCOMPILED. Clock localization of the already excluded
four-column closing word in the saved seventeen-edge prefix-local cycle.
The old carry obstruction is imported, not reproved. The first result is
conditional on an actual canonical closing row at reverse distance16;
the saved prefix graph alone does not supply that witness. The second
result uses the original ancestry convention B at time t-8. No claim of
M/N finite rank, return reachability, or original196 occurrence is made. -/
namespace P196.Direct196Nongrowth.SavedMNCycleAgeLocalization
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
set_option autoImplicit false
set_option Elab.async false

private theorem closing_age (t : Nat) (ht : 20 ≤ t) : 4 ≤ t - 16 := by
  omega

private theorem small_root_age (t : Nat) (ht : ¬ 20 ≤ t) : t ≤ 19 := by
  omega

private theorem closing_clock (t : Nat) : (t - 8) - 16 = t - 24 := by
  omega

private theorem late_root_age_false (t : Nat) (ht : 28 ≤ t)
    (hAge : t - 8 ≤ 19) : False := by
  omega

theorem saved_cycle_root_age_le_nineteen
    (n t : Nat) (hn : 0 < n)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n (t - 16)) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) :
    t ≤ 19 := by
  by_cases ht : 20 ≤ t
  · exact False.elim
      (FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero
        n (t - 16) hn (closing_age t ht) d L hd hL hPrefix)
  · exact small_root_age t ht

theorem numeric_no_saved_cycle_closer_at_twenty_four
    (n t : Nat) (hn : 0 < n) (ht : 28 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n (t - 24)) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) : False := by
  have hdShift : Canonical (orbit n ((t - 8) - 16)) d L := by
    rw [closing_clock t]
    exact hd
  have hAge := saved_cycle_root_age_le_nineteen
    n (t - 8) hn d L hdShift hL hPrefix
  exact late_root_age_false t ht hAge

#print axioms saved_cycle_root_age_le_nineteen
#print axioms numeric_no_saved_cycle_closer_at_twenty_four
end P196.Direct196Nongrowth.SavedMNCycleAgeLocalization
