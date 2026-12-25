import P196.Direct196Overflow.AZeroFullColumns

/-!
Delay-sum bounds for two consecutive growing original rows R -> P -> L.
The abstract statements use the same transitions and literal emissions.
The physical statements use the same complete rows, actualState, and
explicit existing-column bounds. No enumeration or orbit claim is used.
-/
namespace Direct196Overflow.AZeroTwoGrowthDelay
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem high_delay_sum_lower
    (r p l r' p' l' : State) (a b c : Nat)
    (_hr : Transition r a r')
    (hp : Transition p b p') (hl : Transition l c l')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 1) (hphi : p.high = 1)
    (hlhi : l.high = 1) :
    9 ≤ r.delay.toNat + p.delay.toNat := by
  have hb := hp.1
  have hpb := hp.2.2.1
  have hlb := hl.2.2.1
  have hpq : (b + p'.high) / 10 = 1 := hp.2.2.2.1.trans hphi
  have hlq : (c + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlhi
  have hb9 : 9 ≤ b := by omega
  have hc9 : 9 ≤ c := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  have heP : c = (b + 1) % 10 + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow] using hpl.symm
  have hrem := Nat.mod_lt (a + r.low) (by decide : 0 < 10)
  have hquot : (b + 1) / 10 = 1 := by omega
  have hsum := Nat.mod_add_div (b + 1) 10
  rw [hquot] at hsum
  omega

theorem low_delay_sum_upper
    (r p l r' p' l' : State) (a b c : Nat)
    (_hr : Transition r a r')
    (hp : Transition p b p') (hl : Transition l c l')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 0) (hphi : p.high = 0)
    (hlhi : l.high = 0) :
    r.delay.toNat + p.delay.toNat ≤ 9 := by
  have hpq : (b + p'.high) / 10 = 0 := hp.2.2.2.1.trans hphi
  have hlq : (c + l'.high) / 10 = 0 := hl.2.2.2.1.trans hlhi
  have hblt : b < 10 := by omega
  have hc9 : c ≤ 9 := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  have heP : c = b + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,Nat.add_zero,
      Nat.mod_eq_of_lt hblt] using hpl.symm
  omega

theorem physical_high_delay_sum_lower
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ n, n < 3 → Admissible (W n) (q n))
    (hfit : ∀ n, n < 3 → j < W n)
    (hmap : ∀ n, n < 2 → nextColumns (q n) (W n) j = q (n+1) j)
    (hrg : carry (q 0) (W 0) = 1)
    (hpg : carry (q 1) (W 1) = 1)
    (hplow : carry (q 1) j = 1)
    (hphi : carry (q 1) (W 1-j) = 1)
    (hlhi : carry (q 2) (W 2-j) = 1) :
    9 ≤ (actualState (W 0) (q 0) j).delay.toNat +
      (actualState (W 1) (q 1) j).delay.toNat := by
  exact high_delay_sum_lower
    (actualState (W 0) (q 0) j)
    (actualState (W 1) (q 1) j)
    (actualState (W 2) (q 2) j)
    (actualState (W 0) (q 0) (j+1))
    (actualState (W 1) (q 1) (j+1))
    (actualState (W 2) (q 2) (j+1))
    (q 0 j) (q 1 j) (q 2 j)
    (AZeroFullColumns.actual_transition_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 2) (q 2)
      (ha 2 (by decide)) j (hfit 2 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 0 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 1 (by decide)))
    hrg hpg hplow hphi hlhi

theorem physical_low_delay_sum_upper
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ n, n < 3 → Admissible (W n) (q n))
    (hfit : ∀ n, n < 3 → j < W n)
    (hmap : ∀ n, n < 2 → nextColumns (q n) (W n) j = q (n+1) j)
    (hrg : carry (q 0) (W 0) = 1)
    (hpg : carry (q 1) (W 1) = 1)
    (hplow : carry (q 1) j = 0)
    (hphi : carry (q 1) (W 1-j) = 0)
    (hlhi : carry (q 2) (W 2-j) = 0) :
    (actualState (W 0) (q 0) j).delay.toNat +
      (actualState (W 1) (q 1) j).delay.toNat ≤ 9 := by
  exact low_delay_sum_upper
    (actualState (W 0) (q 0) j)
    (actualState (W 1) (q 1) j)
    (actualState (W 2) (q 2) j)
    (actualState (W 0) (q 0) (j+1))
    (actualState (W 1) (q 1) (j+1))
    (actualState (W 2) (q 2) (j+1))
    (q 0 j) (q 1 j) (q 2 j)
    (AZeroFullColumns.actual_transition_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 2) (q 2)
      (ha 2 (by decide)) j (hfit 2 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 0 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 1 (by decide)))
    hrg hpg hplow hphi hlhi

#print axioms high_delay_sum_lower
#print axioms low_delay_sum_upper
#print axioms physical_high_delay_sum_lower
#print axioms physical_low_delay_sum_upper
end Direct196Overflow.AZeroTwoGrowthDelay
