import P196.Direct196Overflow.AZeroThreeRowDelay

/-! SAME L11/K01/J11/I.high1 force L input18 or above.
The growing P delay is at least9; all original input9 wraps are retained. -/
namespace Direct196Overflow.AZeroHighZeroUpperChain
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem high_zero_chain_delay_lower
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (_hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j') (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1)
    (lg : l.overflow = 0) (ll : l.low = 1) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 0) (kh : k.high = 1)
    (jg : j.overflow = 0) (jl : j.low = 1) (jh : j.high = 1)
    (ih : i.high = 1) : 9 ≤ p.delay.toNat := by
  have lb := hl.2.2.1
  have kb := hk.2.2.1
  have jb := hj.2.2.1
  have ib := hi.2.2.1
  have lcap := hl.1
  have kcap := hk.1
  have jcap := hj.1
  have lq := hl.2.2.2.1.trans lh
  have kq := hk.2.2.2.1.trans kh
  have jq := hj.2.2.2.1.trans jh
  have iq := hi.2.2.2.1.trans ih
  have e9 : 9 ≤ e := by omega
  have je : e = (d+1)%10+(d+j'.high)%10 := by
    simpa only [emit,jg,if_true,jl] using hji.symm
  have d14 : 14 ≤ d := by
    by_cases d9 : d = 9
    · have j1 : j'.high = 1 := by omega
      rw [d9,j1] at je
      omega
    · have q : (d+1)/10 = 1 := by omega
      have m := Nat.mod_add_div (d+1) 10
      have n := Nat.mod_add_div (d+j'.high) 10
      rw [q] at m
      rw [jq] at n
      omega
  have ke : d = c%10+(c+k'.high)%10 := by
    simpa only [emit,kg,if_true,kl,Nat.add_zero] using hkj.symm
  have c17 : 17 ≤ c := by
    by_cases c9 : c = 9
    · have k1 : k'.high = 1 := by omega
      rw [c9,k1] at ke
      omega
    · have q : c/10 = 1 := by omega
      have m := Nat.mod_add_div c 10
      have n := Nat.mod_add_div (c+k'.high) 10
      rw [q] at m
      rw [kq] at n
      omega
  have le : c = (b+1)%10+(b+l'.high)%10 := by
    simpa only [emit,lg,if_true,ll] using hlk.symm
  have b18 : 18 ≤ b := by
    by_cases b9 : b = 9
    · have l1 : l'.high = 1 := by omega
      rw [b9,l1] at le
      omega
    · have q : (b+1)/10 = 1 := by omega
      have m := Nat.mod_add_div (b+1) 10
      have n := Nat.mod_add_div (b+l'.high) 10
      rw [q] at m
      rw [lq] at n
      omega
  have pe : b = (a+p.low)%10+p.delay.toNat := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using hpl.symm
  have pm := Nat.mod_lt (a+p.low) (by decide : 0 < 10)
  omega

theorem delay_eight_high_zero_chain_impossible
    (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hj : Transition j d j') (hi : Transition i e i')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hkj : emit k c k'.high = d) (hji : emit j d j'.high = e)
    (pg : p.overflow = 1)
    (lg : l.overflow = 0) (ll : l.low = 1) (lh : l.high = 1)
    (kg : k.overflow = 0) (kl : k.low = 0) (kh : k.high = 1)
    (jg : j.overflow = 0) (jl : j.low = 1) (jh : j.high = 1)
    (ih : i.high = 1) (pd : p.delay.toNat ≤ 8) : False := by
  have h := high_zero_chain_delay_lower p l k j i p' l' k' j' i' a b c d e
    hp hl hk hj hi hpl hlk hkj hji pg lg ll lh kg kl kh jg jl jh ih
  omega

#print axioms Direct196Overflow.AZeroHighZeroUpperChain.high_zero_chain_delay_lower
#print axioms Direct196Overflow.AZeroHighZeroUpperChain.delay_eight_high_zero_chain_impossible
end Direct196Overflow.AZeroHighZeroUpperChain
