import P196.Direct196Overflow.AZeroNineRunSuffix
import P196.Direct196Overflow.AZeroBalanceFourExit

/-!
The same finite physical nine-run has a first G coefficient4.
Its actual next H/G/F/E state is the explicit balance-zero reset.
No claim puts that successor strictly before H's folded centre.
-/
namespace Direct196Overflow.AZeroNineRunFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineRunSuffix
open Direct196Overflow.AZeroBalanceFourExit
open Direct196Overflow.AZeroBalanceFourEvenCenter
set_option autoImplicit false
set_option Elab.async false

def ExitReset (W : Nat → Nat) (q : Nat → Nat → Nat) (k : Nat) : Prop :=
  ((q 6 k = 0 ∧ (actualState (W 6) (q 6) k).high = 0) ∨
      (q 6 k = 9 ∧ (actualState (W 6) (q 6) k).low = 1 ∧ (actualState (W 6) (q 6) k).high = 1)) ∧
      ((actualState (W 6) (q 6) (k+1)).overflow = 1 ∧ (actualState (W 6) (q 6) (k+1)).low ≤ 1 ∧ (actualState (W 6) (q 6) (k+1)).high ≤ 1 ∧
        (actualState (W 6) (q 6) (k+1)).delay.toNat+(actualState (W 6) (q 6) (k+1)).low = (actualState (W 6) (q 6) (k+1)).high) ∧
      ((actualState (W 7) (q 7) (k+1)).overflow = 0 ∧ (actualState (W 7) (q 7) (k+1)).low = 0 ∧ (actualState (W 7) (q 7) (k+1)).high = 0) ∧
      ((actualState (W 8) (q 8) (k+1)).overflow = 1 ∧ (actualState (W 8) (q 8) (k+1)).low = 1 ∧
        (actualState (W 8) (q 8) (k+1)).high = 1 ∧ (actualState (W 8) (q 8) (k+1)).delay.toNat = 0) ∧
      ((actualState (W 9) (q 9) (k+1)).overflow = 0 ∧ (actualState (W 9) (q 9) (k+1)).low = 0 ∧ (actualState (W 9) (q 9) (k+1)).high = 0) ∧
      q 8 k = 9 ∧ q 9 k = 0 ∧ q 10 k = 0

theorem actual_first_non_nine_is_four_with_reset :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hsize : 3 ≤ W 6)
    (_hroom : 2*j ≤ W 6)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11),
    ∃ k, j ≤ k ∧ 2*k < W 6 ∧ q 7 k = 4 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high
      ∧ ExitReset W q k := by
  intro W q j ha hcols hwidth hmin hsize hroom hg hbalance htail hbinary
  obtain ⟨k,hjk,hkr,hneq,hprefix,htk,hbal⟩ :=
    actual_first_non_nine_exit_balance_four W q j ha hcols
      hwidth hmin hsize hroom hg hbalance htail hbinary
  have hfit : ∀ r, 6 ≤ r → r < 11 → k+1 < W r := by
    intro r hr hrl
    have hm := hmin r hr hrl
    omega
  have hgk : (actualState (W 6) (q 6) k).overflow = 1 := hg
  have hbn : ∀ c, c < 2 → q 10 (k+c) = 0 ∨ q 10 (k+c) = 11 := by
    intro c hc
    exact hbinary (k+c) (by
      have hx := hfit 10 (by decide) (by decide)
      omega)
  have hfour := physical_balance_four_non_nine_is_four W q k ha hcols
    hwidth hfit hkr hgk hbal htk.1 htk.2.1 htk.2.2 hbn hneq
  have hstrict : 2*k < W 6 := by
    by_cases heq : W 6 = 2*k
    · have heq7 : W 7 = 2*k+1 := by omega
      have hfit' : ∀ r, 7 ≤ r → r < 11 → k < W r := by
        intro r hr hrl
        have hx := hfit r (by omega) hrl
        omega
      exact False.elim (physical_even_H_balance_four_impossible W q k
        ha hcols heq heq7 hfit' hgk hbal htk.1 htk.2.1 htk.2.2
        (hbn 0 (by decide)))
    · omega
  have ht : ∀ r, r < 4 →
      Transition (actualState (W (r+6)) (q (r+6)) k)
        (q (r+6) k) (actualState (W (r+6)) (q (r+6)) (k+1)) := by
    intro r hr
    have hx := hfit (r+6) (by omega) (by omega)
    exact actual_transition_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) k (by omega)
  have he : ∀ r, r < 4 →
      emit (actualState (W (r+6)) (q (r+6)) k)
        (q (r+6) k) (actualState (W (r+6)) (q (r+6)) (k+1)).high =
          q ((r+1)+6) k := by
    intro r hr
    have hx := hfit (r+6) (by omega) (by omega)
    have hy := hfit ((r+6)+1) (by omega) (by omega)
    have hz := (actual_emit_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) k (by omega)).trans
        (hcols (r+6) (by omega) k (by omega)).symm
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
  have hlo : (actualState (W 6) (q 6) k).low ≤ 1 := by
    simpa only [actualState] using
      carry_bounded (q 6) (W 6) (ha 6 (by decide)).2.2.1 k (by omega)
  have hreset : ExitReset W q k :=
    balance_four_four_resets_suffix
      (fun r => actualState (W (r+6)) (q (r+6)) k)
      (fun r => actualState (W (r+6)) (q (r+6)) (k+1))
      (fun r => q (r+6) k) ht he hgk hlo hbal
      htk.1 htk.2.1 htk.2.2 (hbn 0 (by decide)) hfour
  exact ⟨k,hjk,hstrict,hfour,hprefix,htk,hbal,hreset⟩

#print axioms actual_first_non_nine_is_four_with_reset
end Direct196Overflow.AZeroNineRunFour
