import P196.Direct196Nongrowth.KFourPositiveSmallExitCore

/-! The SAME growing G edge bounds the successor of a physical nine
departure from below. The retained whole final-low word bounds the
successor of emitted six from above. These bounds exclude only that
one emitted subcase. SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourExitSixCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore

set_option autoImplicit false
set_option Elab.async false

/-- A physical growing successor after a nine departure cannot lower
the emitted coefficient by more than one. All reflected carries are
the true carries of the SAME G word. -/
theorem exit_successor_lower (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hroom : i + 1 < U)
    (hcut : NineCut B G U i) (hexit : NineExit B G E U i) :
    E i ≤ E (i + 1) + 1 := by
  have h := next_column_overflow_interior G U (i + 1)
    (by omega) hroom hC.middle_admissible.2.2.2.1 hC.middle_growing
  have idx : i + 1 - 1 = i := by omega
  have backIdx : U - (i + 1) + 1 = U - i := by omega
  have hbal : E (i + 1) +
      10 * (carry G (i + 1 + 1) + backCarry G U i) =
      G (i + 1) + G i + carry G (i + 1) + backCarry G U (i + 1) := by
    simpa only [hC.middle_columns (i + 1) (by omega), idx, backCarry, backIdx] using h
  rw [hcut.middle_back, hexit.middle_next_low] at hbal
  have hq : carry G (i + 1 + 1) = (G (i + 1) + 1) / 10 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = (G (i + 1) + 1) / 10
    rw [hexit.middle_next_low]
  have hdiv := Nat.mod_add_div (G (i + 1) + 1) 10
  rw [← hq] at hdiv
  have hge := hexit.middle_balance
  omega

/-- Six is impossible at this actual physical departure: its whole-low
successor is at most four, whereas the SAME growing edge requires at
least five. No current or following coefficient bound is a premise. -/
theorem exit_ne_six (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hLow : LowWordContext E (U + 1))
    (hroom : i + 1 < U) (hcut : NineCut B G U i)
    (hexit : NineExit B G E U i) (hzero : TripleLowCut E (U + 1) i) :
    E i ≠ 6 := by
  intro h6
  have hupper := six_exit_next_le_four E (U + 1) i hLow (by omega) hzero h6
  have hlower := exit_successor_lower B G E U i hC hroom hcut hexit
  omega

#print axioms exit_successor_lower
#print axioms exit_ne_six

end Direct196Nongrowth.KFourUnitFourExitSixCore
