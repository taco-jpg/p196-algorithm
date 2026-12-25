import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A four-row necessary delay gap for one original coupled column.
Rows R,P,L,K and all three literal emissions are shared.
This only forbids a next column; it does not reject a physical centre.
No outgoing-state query, finite enumeration, or orbit assertion is used.
-/
namespace Direct196Overflow.AZeroFourRowDelayGap
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem low_one_input_range
    (l k l' k' : State) (c d : Nat)
    (hl : Transition l c l') (hk : Transition k d k')
    (hlk : emit l c l'.high = d)
    (hlg : l.overflow = 0) (hllow : l.low = 1) (hlhigh : l.high = 0)
    (hkhigh : k.high = 1) :
    4 ≤ c ∧ c ≤ 9 := by
  have hlq : (c + l'.high) / 10 = 0 := hl.2.2.2.1.trans hlhigh
  have hkq : (d + k'.high) / 10 = 1 := hk.2.2.2.1.trans hkhigh
  have hlb : l'.high ≤ 1 := hl.2.2.1
  have hkb : k'.high ≤ 1 := hk.2.2.1
  have hc9 : c ≤ 9 := by omega
  have hd9 : 9 ≤ d := by omega
  have he : d = (c + 1) % 10 + (c + l'.high) % 10 := by
    simpa only [emit,hlg,if_true,hllow] using hlk.symm
  have hm0 : (c + 1) % 10 ≤ c + 1 := Nat.mod_le _ _
  have hm1 : (c + l'.high) % 10 ≤ c + l'.high := Nat.mod_le _ _
  exact ⟨by omega,hc9⟩

/-- A high R delay cannot feed a P delay between one and three under
the exact same low/high carry configuration in P,L,K. -/
theorem source_delay_gap (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r')
    (hp : Transition p b p') (hl : Transition l c l')
    (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hrd : 8 ≤ r.delay.toNat)
    (hpg : p.overflow = 1) (hplow : p.low = 1) (hphigh : p.high = 0)
    (hlg : l.overflow = 0) (hllow : l.low = 1) (hlhigh : l.high = 0)
    (hkhigh : k.high = 1) :
    p.delay.toNat = 0 ∨ 4 ≤ p.delay.toNat := by
  obtain ⟨hc4,hc9⟩ := low_one_input_range l k l' k' c d hl hk hlk
    hlg hllow hlhigh hkhigh
  have hpq : (b + p'.high) / 10 = 0 := hp.2.2.2.1.trans hphigh
  have hb9 : b ≤ 9 := by omega
  have heR : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hrg,Nat.one_ne_zero,if_false] using hrp.symm
  have hb8 : 8 ≤ b := by omega
  by_cases hb : b = 8
  · have heP : c = 9 + p.delay.toNat := by
      simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,hb,
        Nat.reduceAdd,Nat.reduceMod] using hpl.symm
    exact Or.inl (by omega)
  · have hb' : b = 9 := by omega
    have heP : c = p.delay.toNat := by
      simpa only [emit,hpg,Nat.one_ne_zero,if_false,hplow,hb',
        Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hpl.symm
    exact Or.inr (by omega)

/-- The gap excludes a further original column, with no centre conclusion. -/
theorem no_small_positive_delay_column (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r')
    (hp : Transition p b p') (hl : Transition l c l')
    (hk : Transition k d k')
    (hrp : emit r a r'.high = b)
    (hpl : emit p b p'.high = c)
    (hlk : emit l c l'.high = d)
    (hrg : r.overflow = 1) (hrd : 8 ≤ r.delay.toNat)
    (hpg : p.overflow = 1) (hplow : p.low = 1) (hphigh : p.high = 0)
    (hlg : l.overflow = 0) (hllow : l.low = 1) (hlhigh : l.high = 0)
    (hkhigh : k.high = 1)
    (hpositive : 0 < p.delay.toNat) (hsmall : p.delay.toNat ≤ 3) : False := by
  have h := source_delay_gap r p l k r' p' l' k' a b c d
    _hr hp hl hk hrp hpl hlk hrg hrd hpg hplow hphigh hlg hllow hlhigh hkhigh
  omega

#print axioms source_delay_gap
#print axioms no_small_positive_delay_column
end Direct196Overflow.AZeroFourRowDelayGap
