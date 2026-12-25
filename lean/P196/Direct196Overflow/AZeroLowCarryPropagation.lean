import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A local strengthening for the remaining follower-zero column patterns.
A nongrowing middle row with low0/high1, followed by a high1 row,
has input9 or input at least14. A preceding growing row with delay
at most4 therefore forces the exact middle and successor inputs9.
All states and emissions are the literal original column witnesses.
No new outgoing-state enumeration, physical-centre, or orbit claim.
-/
namespace Direct196Overflow.AZeroLowCarryPropagation
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem middle_input_gap
    (l k l' k' : State) (b c : Nat)
    (hl : Transition l b l') (hk : Transition k c k')
    (hlk : emit l b l'.high = c)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkh : k.high = 1) :
    b = 9 ∨ 14 ≤ b := by
  have hb := hl.1
  have hlb := hl.2.2.1
  have hkb := hk.2.2.1
  have hlq : (b + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlh
  have hkq : (c + k'.high) / 10 = 1 := hk.2.2.2.1.trans hkh
  have he : c = b % 10 + (b + l'.high) % 10 := by
    simpa only [emit,hlg,if_true,hll,Nat.add_zero] using hlk.symm
  have hb9 : 9 ≤ b := by omega
  by_cases h9 : b = 9
  · exact Or.inl h9
  · have hb10 : 10 ≤ b := by omega
    have hlow : b / 10 = 1 := by omega
    have hr1 := Nat.mod_add_div b 10
    have hr2 := Nat.mod_add_div (b + l'.high) 10
    rw [hlow] at hr1
    rw [hlq] at hr2
    exact Or.inr (by omega)

theorem small_delay_forces_nines
    (p l k p' l' k' : State) (a b c : Nat)
    (_hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hpg : p.overflow = 1) (hpd : p.delay.toNat ≤ 4)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkh : k.high = 1) :
    b = 9 ∧ c = 9 ∧ l'.high = 1 := by
  have hpemit : b = (a + p.low) % 10 + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false] using hpl.symm
  have hr := Nat.mod_lt (a + p.low) (by decide : 0 < 10)
  have hgap := middle_input_gap l k l' k' b c hl hk hlk hlg hll hlh hkh
  have hb9 : b = 9 := by omega
  have hlb := hl.2.2.1
  have hlq : (b + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlh
  have hlhigh : l'.high = 1 := by omega
  have hc9 : c = 9 := by
    simpa only [emit,hlg,if_true,hll,hb9,hlhigh,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hlk.symm
  exact ⟨hb9,hc9,hlhigh⟩

#print axioms middle_input_gap
#print axioms small_delay_forces_nines
end Direct196Overflow.AZeroLowCarryPropagation
