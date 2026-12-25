import P196.Direct196Overflow.AZeroHighGTrapEntry
import P196.Direct196Overflow.AZeroActualDualTrap

/-! Extend physical high-trap entry through the current central column.
The wide case reuses the accepted trap theorem. At the even centre the
current ports meet; at the odd centre the original coefficient is even.
No assertion beyond the current folded centre is made. -/
namespace Direct196Overflow.AZeroHighGTrapBoundary
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighGTrapEntry
set_option autoImplicit false
set_option Elab.async false

theorem physical_delay_two_binary_tail_impossible_at_centre
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 6 ≤ r → r < 11 → j < W r)
    (hwidth : W 6 ≤ W 7)
    (hremain : 2*j ≤ W 6)
    (hH : (actualState (W 6) (q 6) j).overflow = 1 ∧
      (actualState (W 6) (q 6) j).low = 0 ∧
      (actualState (W 6) (q 6) j).delay.toNat =
        2+(actualState (W 6) (q 6) j).high)
    (hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 0 ∧
      (actualState (W 7) (q 7) j).high = 1)
    (hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).delay.toNat =
        4+(actualState (W 8) (q 8) j).high)
    (hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 0 ∧
      (actualState (W 9) (q 9) j).high = 1)
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W (r+6)) (q (r+6)) j
  let t : Nat → State := fun r => actualState (W (r+6)) (q (r+6)) (j+1)
  let a : Nat → Nat := fun r => q (r+6) j
  have ht : ∀ r, r < 4 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) j (hfit (r+6) (by omega) (by omega))
  have he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) j (hfit (r+6) (by omega) (by omega))).trans
        (hcols (r+6) (by omega) j
          (hfit ((r+6)+1) (by omega) (by omega))).symm
  have htrap := delay_two_column_forces_high_trap s t a ht he hH hG hF hE hb
  by_cases hroom : 2*(j+1) ≤ W 6
  · exact Direct196Overflow.AZeroActualDualTrap.physical_successor_avoids_high_trap
      (q 6) (q 7) (W 6) (W 7) (j+1)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidth hroom
      (by intro i hi; exact (hcols 6 (by decide) i (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidth)).symm) htrap
  · have stepH := ht 0 (by decide)
    have currentGrow : (s 0).overflow = 1 := hH.1
    have currentLow : (s 0).low = 0 := hH.2.1
    have nextLow : (t 0).low = 0 := htrap.2.1
    have nextHigh : (t 0).high = 1 := htrap.2.2.1
    have nextDelay : (t 0).delay.toNat = 0 := htrap.2.2.2.1
    have qlow : a 0/10 = 0 := by
      have hx := congrArg State.low stepH.2.2.2.2
      simpa only [nextState,currentLow,Nat.add_zero,nextLow] using hx.symm
    have qmod : (a 0+1)%10 = 0 := by
      have hx := congrArg (fun v : State => v.delay.toNat) stepH.2.2.2.2
      change (t 0).delay.toNat =
        (if (s 0).overflow = 0 then (-1 : Int)
          else Int.ofNat ((a 0+(t 0).high)%10)).toNat at hx
      rw [currentGrow] at hx
      change (t 0).delay.toNat = (a 0+(t 0).high)%10 at hx
      simpa only [nextHigh,nextDelay] using hx.symm
    have inputNine : a 0 = 9 := by omega
    have currentHigh : (s 0).high = 1 := by
      have hx := stepH.2.2.2.1
      simpa only [inputNine,nextHigh,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
    have widths : W 6 = 2*j ∨ W 6 = 2*j+1 := by omega
    rcases widths with heven | hodd
    · have hmeet : (s 0).low = (s 0).high := by
        change DecimalDigits.carry (q 6) j =
          DecimalDigits.carry (q 6) (W 6-j)
        have hindex : W 6-j = j := by omega
        rw [hindex]
      omega
    · have hparity := (ha 6 (by decide)).2.2.2.2 j
        (hfit 6 (by decide) (by decide)) (by omega)
      have hq9 : q 6 j = 9 := inputNine
      omega

#print axioms physical_delay_two_binary_tail_impossible_at_centre
end Direct196Overflow.AZeroHighGTrapBoundary
