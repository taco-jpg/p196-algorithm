import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Four-row delay intervals for the same original R -> P -> L -> K column.
All public statements retain the four original transitions and three
literal emissions. These are local necessary conditions, with no graph
closure, physical centre, or ordinary-orbit conclusion.
-/
namespace Direct196Overflow.AZeroFourRowIntervals
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem growing_high_comparison
    (r p r' p' : State) (a b c : Nat)
    (hp : Transition p b p')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 1) (hphigh : p.high = 1) :
    c ≤ r.delay.toNat + p.delay.toNat := by
  have hpq : (b + p'.high) / 10 = 1 := hp.2.2.2.1.trans hphigh
  have hpbit : p'.high ≤ 1 := hp.2.2.1
  have hb18 : b ≤ 18 := hp.1
  have hb9 : 9 ≤ b := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  have hrmod : (a + r.low) % 10 < 10 := Nat.mod_lt _ (by decide)
  have heP : c = (b + 1) % 10 + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow] using hpl.symm
  have hpdiv : (b + 1) / 10 = 1 := by omega
  have hpsum := Nat.mod_add_div (b + 1) 10
  omega

private theorem growing_low_comparison
    (r p r' p' : State) (a b c : Nat)
    (hp : Transition p b p')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 0) (hphigh : p.high = 0) :
    r.delay.toNat + p.delay.toNat ≤ c := by
  have hpq : (b + p'.high) / 10 = 0 := hp.2.2.2.1.trans hphigh
  have hb : b < 10 := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  have heP : c = b + p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,Nat.add_zero,
      Nat.mod_eq_of_lt hb] using hpl.symm
  omega

private theorem low_middle_high_input
    (l k l' k' : State) (c d : Nat)
    (hl : Transition l c l') (hk : Transition k d k')
    (hlk : emit l c l'.high = d)
    (hlg : l.overflow = 0) (hllow : l.low ≤ 1)
    (hlhigh : l.high = 0) (hkhigh : k.high = 1) :
    4 ≤ c ∧ c ≤ 9 := by
  have hlq : (c + l'.high) / 10 = 0 := hl.2.2.2.1.trans hlhigh
  have hkq : (d + k'.high) / 10 = 1 := hk.2.2.2.1.trans hkhigh
  have hlbit : l'.high ≤ 1 := hl.2.2.1
  have hkbit : k'.high ≤ 1 := hk.2.2.1
  have hc9 : c ≤ 9 := by omega
  have hd9 : 9 ≤ d := by omega
  have he : d = (c + l.low) % 10 + (c + l'.high) % 10 := by
    simpa only [emit,hlg,if_true] using hlk.symm
  have hm0 : (c + l.low) % 10 ≤ c + l.low := Nat.mod_le _ _
  have hm1 : (c + l'.high) % 10 ≤ c + l'.high := Nat.mod_le _ _
  exact ⟨by omega,hc9⟩

private theorem low_middle_low_input
    (l k l' k' : State) (c d : Nat)
    (hl : Transition l c l') (hk : Transition k d k')
    (hlk : emit l c l'.high = d)
    (hlg : l.overflow = 0) (hllow : l.low = 0)
    (hlhigh : l.high = 0) (hkhigh : k.high = 0) :
    c ≤ 4 := by
  have hlq : (c + l'.high) / 10 = 0 := hl.2.2.2.1.trans hlhigh
  have hkq : (d + k'.high) / 10 = 0 := hk.2.2.2.1.trans hkhigh
  have hc : c < 10 := by omega
  have hcs : c + l'.high < 10 := by omega
  have he : d = c + (c + l'.high) := by
    simpa only [emit,hlg,if_true,hllow,Nat.add_zero,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hcs] using hlk.symm
  omega

private theorem high_middle_low_input
    (l k l' k' : State) (c d : Nat)
    (hl : Transition l c l') (hk : Transition k d k')
    (hlk : emit l c l'.high = d)
    (hlg : l.overflow = 0) (hllow : l.low ≤ 1)
    (hlhigh : l.high = 1) (hkhigh : k.high = 0) :
    c ≤ 14 := by
  have hlq : (c + l'.high) / 10 = 1 := hl.2.2.2.1.trans hlhigh
  have hkq : (d + k'.high) / 10 = 0 := hk.2.2.2.1.trans hkhigh
  have hc18 : c ≤ 18 := hl.1
  by_cases hc : c ≤ 14
  · exact hc
  · have hc15 : 15 ≤ c := by omega
    have hdiv : (c + l.low) / 10 = 1 := by omega
    have he : d = (c + l.low) % 10 + (c + l'.high) % 10 := by
      simpa only [emit,hlg,if_true] using hlk.symm
    have hm0 := Nat.mod_add_div (c + l.low) 10
    have hm1 := Nat.mod_add_div (c + l'.high) 10
    omega

/-- High/high P followed by low-high L,K requires total growing delay at least four. -/
theorem high_ports_low_middle_delay_lower
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (hp : Transition p b p')
    (hl : Transition l c l') (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 1) (hphigh : p.high = 1)
    (hlg : l.overflow = 0) (hllow : l.low ≤ 1)
    (hlhigh : l.high = 0) (hkhigh : k.high = 1) :
    4 ≤ r.delay.toNat + p.delay.toNat := by
  have hc := low_middle_high_input l k l' k' c d hl hk hlk hlg hllow hlhigh hkhigh
  exact Nat.le_trans hc.1 (growing_high_comparison r p r' p' a b c hp hrp hpl hrg hpg hplow hphigh)

/-- Low/low P,L,K, with low L input carry, requires total growing delay at most four. -/
theorem low_ports_low_middle_delay_upper
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (hp : Transition p b p')
    (hl : Transition l c l') (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 0) (hphigh : p.high = 0)
    (hlg : l.overflow = 0) (hllow : l.low = 0)
    (hlhigh : l.high = 0) (hkhigh : k.high = 0) :
    r.delay.toNat + p.delay.toNat ≤ 4 := by
  exact Nat.le_trans
    (growing_low_comparison r p r' p' a b c hp hrp hpl hrg hpg hplow hphigh)
    (low_middle_low_input l k l' k' c d hl hk hlk hlg hllow hlhigh hkhigh)

/-- Low/low P followed by high-low L,K requires total growing delay at most fourteen. -/
theorem low_ports_high_middle_delay_upper
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (hp : Transition p b p')
    (hl : Transition l c l') (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 0) (hphigh : p.high = 0)
    (hlg : l.overflow = 0) (hllow : l.low ≤ 1)
    (hlhigh : l.high = 1) (hkhigh : k.high = 0) :
    r.delay.toNat + p.delay.toNat ≤ 14 := by
  exact Nat.le_trans
    (growing_low_comparison r p r' p' a b c hp hrp hpl hrg hpg hplow hphigh)
    (high_middle_low_input l k l' k' c d hl hk hlk hlg hllow hlhigh hkhigh)

/-- Small P delay, low-high L,K and P low1/high0 force total growing delay at most eight. -/
theorem small_delay_sum_upper
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (hp : Transition p b p')
    (hl : Transition l c l') (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hpg : p.overflow = 1)
    (hplow : p.low = 1) (hphigh : p.high = 0)
    (hlg : l.overflow = 0) (hllow : l.low ≤ 1)
    (hlhigh : l.high = 0) (hkhigh : k.high = 1)
    (hsmall : p.delay.toNat ≤ 3) :
    r.delay.toNat + p.delay.toNat ≤ 8 := by
  obtain ⟨hc4,hc9⟩ := low_middle_high_input l k l' k' c d hl hk hlk
    hlg hllow hlhigh hkhigh
  have hpq : (b + p'.high) / 10 = 0 := hp.2.2.2.1.trans hphigh
  have hb9 : b ≤ 9 := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  by_cases hb : b = 9
  · have heP : c = p.delay.toNat := by
      simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,hb,
        Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hpl.symm
    omega
  · have hblt : b + 1 < 10 := by omega
    have heP : c = b + 1 + p.delay.toNat := by
      simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,
        Nat.mod_eq_of_lt hblt] using hpl.symm
    omega

#print axioms high_ports_low_middle_delay_lower
#print axioms low_ports_low_middle_delay_upper
#print axioms low_ports_high_middle_delay_upper
#print axioms small_delay_sum_upper
end Direct196Overflow.AZeroFourRowIntervals
