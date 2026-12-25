import P196.Direct196Overflow.AZeroNineRunFour

/-!
Exact parity of the SAME physical nine-prefix. Each emitted nine
complements the predecessor balance4/5. A first G4 exit of balance4
therefore occurs after an even number of original G9 coefficients.
-/
namespace Direct196Overflow.AZeroNineRunParity
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroNineRunSuffix
open Direct196Overflow.AZeroNineRunFour
set_option autoImplicit false
set_option Elab.async false

theorem actual_balance_four_prefix_parity :
    ∀ (q : Nat → Nat) (L j : Nat)
    (_ha : Admissible L q)
    (_hg : DecimalDigits.carry q L = 1)
    (_hbalance : (actualState L q j).delay.toNat+
      (actualState L q j).low = 4+(actualState L q j).high),
    ∀ n, j+n ≤ L →
      (∀ i, j ≤ i → i < j+n → nextColumns q L i = 9) →
      (n%2 = 0 ∧ (actualState L q (j+n)).delay.toNat+
        (actualState L q (j+n)).low =
          4+(actualState L q (j+n)).high) ∨
      (n%2 = 1 ∧ (actualState L q (j+n)).delay.toNat+
        (actualState L q (j+n)).low =
          5+(actualState L q (j+n)).high) := by
  intro q L j ha hg hbalance n
  induction n with
  | zero =>
    intro _ _
    exact Or.inl ⟨by decide,by simpa only [Nat.add_zero] using hbalance⟩
  | succ n ih =>
    intro hfit hp
    have hprev := ih (by omega) (by
      intro i hji hi
      exact hp i hji (by omega))
    have hg' : (actualState L q (j+n)).overflow = 1 := hg
    have hnine : nextColumns q L (j+n) = 9 :=
      hp (j+n) (by omega) (by omega)
    rcases hprev with ⟨hm,hbal⟩ | ⟨hm,hbal⟩
    · have hs := actual_growth_nine_complements_balance
        q L (j+n) 4 ha (by omega) hg' (by decide) (by decide) hbal hnine
      have hb :
          (actualState L q ((j+n)+1)).delay.toNat+
            (actualState L q ((j+n)+1)).low =
              5+(actualState L q ((j+n)+1)).high := by
        have hx := hs.2.2
        omega
      exact Or.inr ⟨by omega,by
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hb⟩
    · have hs := actual_growth_nine_complements_balance
        q L (j+n) 5 ha (by omega) hg' (by decide) (by decide) hbal hnine
      have hb :
          (actualState L q ((j+n)+1)).delay.toNat+
            (actualState L q ((j+n)+1)).low =
              4+(actualState L q ((j+n)+1)).high := by
        have hx := hs.2.2
        omega
      exact Or.inl ⟨by omega,by
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hb⟩

theorem actual_first_non_nine_four_even_reset :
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
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high
      ∧ ExitReset W q k := by
  intro W q j ha hcols hwidth hmin hsize hroom hg hbalance htail hbinary
  obtain ⟨k,hjk,hkr,hfour,hprefix,htk,hbal,hreset⟩ :=
    actual_first_non_nine_is_four_with_reset W q j ha hcols
      hwidth hmin hsize hroom hg hbalance htail hbinary
  have heq : j+(k-j) = k := by omega
  have hp : ∀ i, j ≤ i → i < j+(k-j) →
      nextColumns (q 6) (W 6) i = 9 := by
    intro i hji hik
    have him : i < W 7 := by omega
    exact (hcols 6 (by decide) i him).symm.trans
      (hprefix i hji (by omega))
  have hpar := actual_balance_four_prefix_parity
    (q 6) (W 6) j (ha 6 (by decide)) hg hbalance (k-j) (by omega) hp
  rw [heq] at hpar
  have heven : (k-j)%2 = 0 := by
    rcases hpar with h | h
    · exact h.1
    · have hbad := h.2
      omega
  exact ⟨k,hjk,hkr,hfour,hprefix,heven,htk,hbal,hreset⟩

#print axioms actual_balance_four_prefix_parity
#print axioms actual_first_non_nine_four_even_reset
end Direct196Overflow.AZeroNineRunParity
