import P196.Direct196Overflow.AZeroZeroOneNineRun

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineRun
open Direct196Overflow.AZeroZeroOneNineTail (ZeroOneTail)
open Direct196Overflow.AZeroAbsorbingHigh (HighTrapped)
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : State) (x : Nat)
    (_ht : Transition s x t) (_he : emit s x t.high = 14)
    (_hg : s.overflow = 1) (_hl : s.low ≤ 1)
    (_hbal : s.delay.toNat+s.low = 5+s.high), x = 9+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low = 9+t.high :=
  @Direct196Overflow.AZeroZeroOneNineRun.growing_fourteen_balance_five

#print axioms Direct196Overflow.AZeroZeroOneNineRun.growing_fourteen_balance_five

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hsize : 3 ≤ W 6) (_hroom : 2*j ≤ W 6)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        5+(actualState (W 6) (q 6) j).high)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11), ∃ k, j ≤ k ∧ 2*k ≤ W 6 ∧ q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) :=
  @Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_fourteen_even_reset

#print axioms Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_fourteen_even_reset


example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j k : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11)
    (_hjk : j ≤ k) (_hk : k < W 6) (_hneq : q 7 k ≠ 9)
    (_prefix : ∀ i, j ≤ i → i < k → q 7 i = 9)
    (_balances :
      (((k-j)%2 = 0 ∧ (actualState (W 6) (q 6) k).delay.toNat+
          (actualState (W 6) (q 6) k).low =
            5+(actualState (W 6) (q 6) k).high) ∨
       ((k-j)%2 = 1 ∧ (actualState (W 6) (q 6) k).delay.toNat+
          (actualState (W 6) (q 6) k).low =
            4+(actualState (W 6) (q 6) k).high))), q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) :=
  @Direct196Overflow.AZeroZeroOneNineRun.selected_zero_one_exit_fourteen_even_reset

#print axioms Direct196Overflow.AZeroZeroOneNineRun.selected_zero_one_exit_fourteen_even_reset

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        5+(actualState (W 6) (q 6) j).high)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11), ∃ k, j ≤ k ∧ k < W 6 ∧ q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) :=
  @Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_full_fourteen_even_reset

#print axioms Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_full_fourteen_even_reset

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hg : (s 0).overflow = 1)
    (_hl : (s 0).low ≤ 1)
    (_hbal : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (_hp : ZeroOneTail (fun r => s (r+1)))
    (_hb : a 4 = 0 ∨ a 4 = 11),
    HighTrapped (t 0) (t 1) ∨ a 1 = 9 :=
  @Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine

#print axioms Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine
