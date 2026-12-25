import P196.Direct196Overflow.AZeroFullColumns

/-!
A necessary delay bound for one original P -> L -> K -> J column.
L has low/high ports 1/0; K has ports 0/0; J has high port0.
The input9 wrap at L is retained and excluded by the same K/J equations.
No binary output, centre, fixed profile, or orbit premise is used.
-/
namespace Direct196Overflow.AZeroLowMiddleDelay
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem growing_delay_at_most_one
    (p l k j p' l' k' j' : State) (a b c d : Nat)
    (_hp : Transition p a p') (hl : Transition l b l')
    (hk : Transition k c k') (hj : Transition j d j')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d)
    (hpg : p.overflow = 1)
    (hlg : l.overflow = 0) (hll : l.low = 1) (hlh : l.high = 0)
    (hkg : k.overflow = 0) (hkl : k.low = 0) (hkh : k.high = 0)
    (hjh : j.high = 0) : p.delay.toNat ≤ 1 := by
  have ql : (b+l'.high)/10 = 0 := hl.2.2.2.1.trans hlh
  have qk : (c+k'.high)/10 = 0 := hk.2.2.2.1.trans hkh
  have qj : (d+j'.high)/10 = 0 := hj.2.2.2.1.trans hjh
  have blt : b < 10 := by omega
  have bsum : b+l'.high < 10 := by omega
  have clt : c < 10 := by omega
  have csum : c+k'.high < 10 := by omega
  have dlt : d < 10 := by omega
  have ek : c+(c+k'.high) = d := by
    simpa only [emit,hkg,if_true,hkl,Nat.add_zero,
      Nat.mod_eq_of_lt clt,Nat.mod_eq_of_lt csum] using hkj
  have c4 : c ≤ 4 := by omega
  have el : (b+1)%10+(b+l'.high) = c := by
    simpa only [emit,hlg,if_true,hll,Nat.mod_eq_of_lt bsum] using hlk
  have bnine : b ≠ 9 := by
    intro hb
    simp only [hb,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at el
    omega
  have bnext : b+1 < 10 := by omega
  rw [Nat.mod_eq_of_lt bnext] at el
  have b1 : b ≤ 1 := by omega
  have ep : (a+p.low)%10+p.delay.toNat = b := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false] using hpl
  omega

theorem physical_growing_delay_at_most_one
    (q : Nat → Nat → Nat) (W : Nat → Nat) (i : Nat)
    (ha : ∀ r, r < 4 → Admissible (W r) (q r))
    (hi : ∀ r, r < 4 → i < W r)
    (hm : ∀ r, r < 3 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hpg : (actualState (W 0) (q 0) i).overflow = 1)
    (hlg : (actualState (W 1) (q 1) i).overflow = 0)
    (hll : (actualState (W 1) (q 1) i).low = 1)
    (hlh : (actualState (W 1) (q 1) i).high = 0)
    (hkg : (actualState (W 2) (q 2) i).overflow = 0)
    (hkl : (actualState (W 2) (q 2) i).low = 0)
    (hkh : (actualState (W 2) (q 2) i).high = 0)
    (hjh : (actualState (W 3) (q 3) i).high = 0) :
    (actualState (W 0) (q 0) i).delay.toNat ≤ 1 := by
  let s : Nat → State := fun r => actualState (W r) (q r) i
  let t : Nat → State := fun r => actualState (W r) (q r) (i+1)
  have ht : ∀ r, r < 4 → Transition (s r) (q r i) (t r) := by
    intro r hr
    exact AZeroFullColumns.actual_transition_full (W r) (q r)
      (ha r hr) i (hi r hr)
  have he : ∀ r, r < 3 → emit (s r) (q r i) (t r).high = q (r+1) i := by
    intro r hr
    exact (AZeroFullColumns.actual_emit_full (W r) (q r)
      (ha r (by omega)) i (hi r (by omega))).trans
        (hm r hr i (hi r (by omega)))
  exact growing_delay_at_most_one
    (s 0) (s 1) (s 2) (s 3) (t 0) (t 1) (t 2) (t 3)
    (q 0 i) (q 1 i) (q 2 i) (q 3 i)
    (ht 0 (by decide)) (ht 1 (by decide))
    (ht 2 (by decide)) (ht 3 (by decide))
    (he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide))
    hpg hlg hll hlh hkg hkl hkh hjh

#print axioms growing_delay_at_most_one
#print axioms physical_growing_delay_at_most_one
end Direct196Overflow.AZeroLowMiddleDelay
