import P196.Direct196Overflow.AZeroLowCarryPropagation

/-!
A same-column obstruction for a growing P row followed by the
nongrowing L ports 0/1 and K ports 1/1, with J high carry 1.
The accepted L-input gap retains input9 explicitly; the next
K-to-J emission excludes that branch and forces L input at least17.
Consequently the original P delay is at least8.
Every transition and inter-row emission is the original witness.
-/
namespace Direct196Overflow.AZeroUpperChainDelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem high_chain_input_lower
    (l k j l' k' j' : State) (b c d : Nat)
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j')
    (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkg : k.overflow = 0)
    (hkl : k.low = 1) (hkh : k.high = 1)
    (hjh : j.high = 1) :
    17 ≤ b := by
  have hb := hl.1
  have hc := hk.1
  have hlb := hl.2.2.1
  have hkb := hk.2.2.1
  have hjb := hj.2.2.1
  have hlq : (b + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlh
  have hkq : (c + k'.high) / 10 = 1 := hk.2.2.2.1.trans hkh
  have hjq : (d + j'.high) / 10 = 1 := hj.2.2.2.1.trans hjh
  have hd9 : 9 ≤ d := by omega
  have hc9 : 9 ≤ c := by omega
  have hc14 : 14 ≤ c := by
    by_cases h9 : c = 9
    · have hkhigh : k'.high = 1 := by omega
      have hd0 : d = 0 := by
        simpa only [emit,hkg,if_true,hkl,h9,hkhigh,
          Nat.reduceAdd,Nat.reduceMod] using hkj.symm
      omega
    · have hc10 : 10 ≤ c := by omega
      have hlow : (c + 1) / 10 = 1 := by omega
      have hr1 := Nat.mod_add_div (c + 1) 10
      have hr2 := Nat.mod_add_div (c + k'.high) 10
      rw [hlow] at hr1
      rw [hkq] at hr2
      have he : d = (c + 1) % 10 + (c + k'.high) % 10 := by
        simpa only [emit,hkg,if_true,hkl] using hkj.symm
      omega
  have hgap :=
    Direct196Overflow.AZeroLowCarryPropagation.middle_input_gap
      l k l' k' b c hl hk hlk hlg hll hlh hkh
  rcases hgap with hb9 | hb14
  · have hlhigh : l'.high = 1 := by omega
    have hc_eq9 : c = 9 := by
      simpa only [emit,hlg,if_true,hll,hb9,hlhigh,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hlk.symm
    omega
  · have hlow : b / 10 = 1 := by omega
    have hr1 := Nat.mod_add_div b 10
    have hr2 := Nat.mod_add_div (b + l'.high) 10
    rw [hlow] at hr1
    rw [hlq] at hr2
    have he : c = b % 10 + (b + l'.high) % 10 := by
      simpa only [emit,hlg,if_true,hll,Nat.add_zero] using hlk.symm
    omega

theorem upper_chain_delay_lower
    (p l k j p' l' k' j' : State) (a b c d : Nat)
    (_hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d)
    (hpg : p.overflow = 1)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkg : k.overflow = 0)
    (hkl : k.low = 1) (hkh : k.high = 1)
    (hjh : j.high = 1) :
    8 ≤ p.delay.toNat := by
  have hb := high_chain_input_lower l k j l' k' j' b c d
    hl hk hj hlk hkj hlg hll hlh hkg hkl hkh hjh
  have he : b = (a + p.low) % 10 + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false] using hpl.symm
  have hr := Nat.mod_lt (a + p.low) (by decide : 0 < 10)
  omega

theorem delay_seven_upper_chain_impossible
    (p l k j p' l' k' j' : State) (a b c d : Nat)
    (hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d)
    (hpg : p.overflow = 1) (hpd : p.delay.toNat ≤ 7)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkg : k.overflow = 0)
    (hkl : k.low = 1) (hkh : k.high = 1)
    (hjh : j.high = 1) :
    False := by
  have hd := upper_chain_delay_lower p l k j p' l' k' j' a b c d
    hp hl hk hj hpl hlk hkj hpg hlg hll hlh hkg hkl hkh hjh
  omega

#print axioms upper_chain_delay_lower
#print axioms delay_seven_upper_chain_impossible
end Direct196Overflow.AZeroUpperChainDelay
