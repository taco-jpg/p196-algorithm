import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A local necessary delay bound in the original P -> L -> K column chain.
The middle nongrowing row has low1/high1 and the last row has high1.
Its input is at least14, while the first growing emission is at most
9 plus its original delay. No enumeration or actual-orbit claim is used.
-/
namespace Direct196Overflow.AZeroThreeRowDelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem source_delay_lower
    (p l k p' l' k' : State) (a b c : Nat)
    (_hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hpg : p.overflow = 1)
    (hlg : l.overflow = 0) (hll : l.low = 1)
    (hlh : l.high = 1) (hkh : k.high = 1) :
    5 ≤ p.delay.toNat := by
  have hb := hl.1
  have hlb := hl.2.2.1
  have hkb := hk.2.2.1
  have hlq : (b + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlh
  have hkq : (c + k'.high) / 10 = 1 := hk.2.2.2.1.trans hkh
  have he : c = (b+1)%10 + (b+l'.high)%10 := by
    simpa only [emit,hlg,if_true,hll] using hlk.symm
  have hb9 : 9 ≤ b := by omega
  have hb14 : 14 ≤ b := by
    by_cases h9 : b=9
    · have hh : l'.high = 1 := by omega
      rw [h9,hh] at he
      omega
    · have h10 : 10 ≤ b := by omega
      have hlow : (b+1)/10 = 1 := by omega
      have hr1 := Nat.mod_add_div (b+1) 10
      have hr2 := Nat.mod_add_div (b+l'.high) 10
      rw [hlow] at hr1
      rw [hlq] at hr2
      omega
  have hpemit : b = (a+p.low)%10 + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false] using hpl.symm
  have hr := Nat.mod_lt (a+p.low) (by decide : 0<10)
  omega

theorem no_small_delay_column
    (p l k p' l' k' : State) (a b c : Nat)
    (hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hpg : p.overflow = 1)
    (hlg : l.overflow = 0) (hll : l.low = 1)
    (hlh : l.high = 1) (hkh : k.high = 1)
    (hd : p.delay.toNat ≤ 4) : False := by
  have h := source_delay_lower p l k p' l' k' a b c
    hp hl hk hpl hlk hpg hlg hll hlh hkh
  omega

#print axioms source_delay_lower
#print axioms no_small_delay_column
end Direct196Overflow.AZeroThreeRowDelay
