import P196.Direct196Overflow.AZeroBalanceFiveExit

/-!
At an even H centre, balance4 makes the actual next row's central
coefficient8. The same physical G10/F110/E00 binary tail permits only
G coefficients4,6,9. This excludes that centre without a new row query.
-/
namespace Direct196Overflow.AZeroBalanceFourEvenCenter
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroBalanceFiveExit
set_option autoImplicit false
set_option Elab.async false

theorem physical_even_H_balance_four_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (k : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hW6 : W 6 = 2*k) (hW7 : W 7 = 2*k+1)
    (hfit : ∀ r, 7 ≤ r → r < 11 → k < W r)
    (hH : (actualState (W 6) (q 6) k).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) k).delay.toNat+
      (actualState (W 6) (q 6) k).low =
        4+(actualState (W 6) (q 6) k).high)
    (hG : (actualState (W 7) (q 7) k).overflow = 0 ∧
      (actualState (W 7) (q 7) k).low = 1 ∧
      (actualState (W 7) (q 7) k).high = 0)
    (hF : (actualState (W 8) (q 8) k).overflow = 1 ∧
      (actualState (W 8) (q 8) k).low = 1 ∧
      (actualState (W 8) (q 8) k).high = 1 ∧
      (actualState (W 8) (q 8) k).delay.toNat = 0)
    (hE : (actualState (W 9) (q 9) k).overflow = 0 ∧
      (actualState (W 9) (q 9) k).low = 0 ∧
      (actualState (W 9) (q 9) k).high = 0)
    (hbinary : q 10 k = 0 ∨ q 10 k = 11) : False := by
  have hmeet : (actualState (W 6) (q 6) k).low =
      (actualState (W 6) (q 6) k).high := by
    change DecimalDigits.carry (q 6) k = DecimalDigits.carry (q 6) (W 6-k)
    have hm : W 6-k = k := by omega
    rw [hm]
  have hdelay : (actualState (W 6) (q 6) k).delay.toNat = 4 := by omega
  have hcarry : DecimalDigits.carry (q 6) (2*k) = 1 := by
    simpa only [actualState,hW6] using hH
  have hmap : ∀ i, i < 2*k+1 →
      q 7 i = nextColumns (q 6) (2*k) i := by
    intro i hi
    have hx := hcols 6 (by decide) i (by simpa only [Nat.reduceAdd,hW7] using hi)
    simpa only [Nat.reduceAdd,hW6] using hx
  have hw := (actual_output_even_overflow k (q 6) hcarry).trans
    (foldPrefix_congr (2*k+1) (nextColumns (q 6) (2*k)) (q 7)
      (by intro i hi; exact (hmap i hi).symm))
  have hc := congrArg (fun w : Word => w.center) hw
  change terminalCenter (actualState (2*k) (q 6) (2*k/2))
      (inputCenter (2*k) (q 6)) = inputCenter (2*k+1) (q 7) at hc
  have hd0 : 2*k/2 = k := by omega
  have hd1 : (2*k+1)/2 = k := by omega
  have hm0 : (2*k)%2 = 0 := by omega
  have hm1 : (2*k+1)%2 = 1 := by omega
  have hcenter : terminalCenter (actualState (2*k) (q 6) k) none =
      some (q 7 k) := by
    simpa only [inputCenter,hd0,hd1,hm0,hm1,if_true,
      Nat.one_ne_zero,if_false] using hc
  have hg' : (actualState (2*k) (q 6) k).overflow = 1 := hcarry
  have hd' : (actualState (2*k) (q 6) k).delay.toNat = 4 := by
    simpa only [hW6] using hdelay
  have he8 : some (8 : Nat) = some (q 7 k) := by
    simpa [terminalCenter,hg',hd'] using hcenter
  have hg8 : q 7 k = 8 := Option.some.inj he8.symm
  have ht : ∀ r, r < 3 →
      Transition (actualState (W (r+7)) (q (r+7)) k)
        (q (r+7) k) (actualState (W (r+7)) (q (r+7)) (k+1)) := by
    intro r hr
    exact actual_transition_full (W (r+7)) (q (r+7))
      (ha (r+7) (by omega)) k (hfit (r+7) (by omega) (by omega))
  have he : ∀ r, r < 3 →
      emit (actualState (W (r+7)) (q (r+7)) k)
        (q (r+7) k) (actualState (W (r+7)) (q (r+7)) (k+1)).high =
          q ((r+1)+7) k := by
    intro r hr
    have hx := (actual_emit_full (W (r+7)) (q (r+7))
      (ha (r+7) (by omega)) k (hfit (r+7) (by omega) (by omega))).trans
        (hcols (r+7) (by omega) k
          (hfit ((r+7)+1) (by omega) (by omega))).symm
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx
  have hcases := tail_cases
    (fun r => actualState (W (r+7)) (q (r+7)) k)
    (fun r => actualState (W (r+7)) (q (r+7)) (k+1))
    (fun r => q (r+7) k) ht he hG hF hE hbinary
  rcases hcases with h4 | h6 | h9
  · have hx := h4.1
    change q 7 k = 4 at hx
    omega
  · have hx := h6.1
    change q 7 k = 6 at hx
    omega
  · have hx := h9.1
    change q 7 k = 9 at hx
    omega

#print axioms physical_even_H_balance_four_impossible
end Direct196Overflow.AZeroBalanceFourEvenCenter
