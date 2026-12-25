import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
The same G10/F-growing-low0/E10 suffix cannot emit a binary D.
The E quotient forces input5 and output11; F then has input0.
The G10 quotient/emission cannot produce0, including at input9.
No H or earlier-row port is needed.
-/
namespace Direct196Overflow.AZeroLowFBinaryTail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem one_zero_binary_input
    (q c b : Nat)
    (hb : b ≤ 1) (hdiv : (q+b)/10 = 0)
    (hem : (q+1)%10+(q+b)%10 = c)
    (hc : c = 0 ∨ c = 11) :
    q = 5 ∧ b = 0 ∧ c = 11 := by
  have hq9 : q ≤ 9 := by omega
  by_cases h9 : q = 9
  · have hb0 : b = 0 := by omega
    have hc9 : c = 9 := by
      simpa only [h9,hb0,Nat.reduceAdd,Nat.reduceMod] using hem.symm
    rcases hc with hc | hc <;> omega
  · have hqa : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hqa,Nat.mod_eq_of_lt hqb] at hem
    rcases hc with hc | hc
    · omega
    · exact ⟨by omega,by omega,hc⟩

/-- Three same original rows G,F,E and their binary D output.
F's current high port is unrestricted in the premises; its required
delay relation and the E input force that high port to be0. -/
theorem low_F_binary_tail_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).delay.toNat = 5+(s 1).high)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hbinary : a 3 = 0 ∨ a 3 = 11) : False := by
  have eqE : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide)).2.2.2.1.trans hE.2.2
  have hemE : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hE.1,if_true,hE.2.1] using he 2 (by decide)
  obtain ⟨hE5,_hEhigh,_hD11⟩ := one_zero_binary_input
    (a 2) (a 3) (t 2).high (ht 2 (by decide)).2.2.1 eqE hemE hbinary
  have hemF : a 1%10+(5+(s 1).high) = a 2 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,
      Nat.add_zero,hF.2.2] using he 1 (by decide)
  have hFhigh : (s 1).high = 0 := by omega
  have eqF : (a 1+(t 1).high)/10 = 0 :=
    (ht 1 (by decide)).2.2.2.1.trans hFhigh
  have hFlt : a 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hFlt] at hemF
  have hFzero : a 1 = 0 := by omega
  have eqG : (a 0+(t 0).high)/10 = 0 :=
    (ht 0 (by decide)).2.2.2.1.trans hG.2.2
  have hemG : (a 0+1)%10+(a 0+(t 0).high)%10 = a 1 := by
    simpa only [emit,hG.1,if_true,hG.2.1] using he 0 (by decide)
  obtain ⟨_hG5,_hGhigh,hG11⟩ := one_zero_binary_input
    (a 0) (a 1) (t 0).high (ht 0 (by decide)).2.2.1 eqG hemG
      (Or.inl hFzero)
  omega

#print axioms low_F_binary_tail_impossible
end Direct196Overflow.AZeroLowFBinaryTail
