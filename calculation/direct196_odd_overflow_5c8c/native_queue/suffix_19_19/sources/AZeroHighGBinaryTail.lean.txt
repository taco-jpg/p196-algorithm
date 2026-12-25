import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A binary final coefficient for the exact G01/F-growing/E01 tail
requires G input12 or17. A preceding growing H with delay at most2
cannot emit either input. The original quotient branches at input9
are retained explicitly. No centre or graph reachability is assumed.
-/
namespace Direct196Overflow.AZeroHighGBinaryTail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem binary_high_zero
    (q c b : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hdiv : (q+b)/10 = 1)
    (hem : q%10+(q+b)%10 = c)
    (hc : c = 0 ∨ c = 11) :
    (q = 10 ∧ c = 0) ∨ (q = 15 ∧ c = 11) := by
  have hq9 : 9 ≤ q := by omega
  by_cases h9 : q = 9
  · have hb1 : b = 1 := by omega
    have hc9 : c = 9 := by
      simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using hem.symm
    rcases hc with hc | hc <;> omega
  · have hq10 : 10 ≤ q := by omega
    have hqd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hqd] at hm0
    rw [hdiv] at hm1
    rcases hc with hc | hc
    · exact Or.inl ⟨by omega,hc⟩
    · exact Or.inr ⟨by omega,hc⟩

private theorem middle_five_fourteen
    (q b h : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hdiv : (q+b)/10 = h)
    (hem : (q+1)%10+(4+h) = 10) :
    q = 5 ∨ q = 14 := by
  have hh : h = 0 ∨ h = 1 := by omega
  rcases hh with h0 | h1
  · rw [h0] at hdiv hem
    exact Or.inl (by omega)
  · rw [h1] at hdiv hem
    exact Or.inr (by omega)

private theorem high_zero_five_fourteen
    (q c b : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hdiv : (q+b)/10 = 1)
    (hem : q%10+(q+b)%10 = c)
    (hc : c = 5 ∨ c = 14) :
    q = 12 ∨ q = 17 := by
  have hq9 : 9 ≤ q := by omega
  by_cases h9 : q = 9
  · have hb1 : b = 1 := by omega
    have hc9 : c = 9 := by
      simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using hem.symm
    rcases hc with hc | hc <;> omega
  · have hq10 : 10 ≤ q := by omega
    have hqd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hqd] at hm0
    rw [hdiv] at hm1
    rcases hc with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Four same original rows H,G,F,E and their binary D output.
The H low/high ports are unrestricted. The F high bit bound follows
from its original bounded transition rather than an extra premise. -/
theorem small_delay_binary_tail_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hH : (s 0).overflow = 1)
    (hdelay : (s 0).delay.toNat ≤ 2)
    (hG : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hbinary : a 4 = 0 ∨ a 4 = 11) : False := by
  have hemH : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hH,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hmH : (a 0+(s 0).low)%10 < 10 := Nat.mod_lt _ (by decide)
  have hGupper : a 1 ≤ 11 := by omega
  have eqE : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide)).2.2.2.1.trans hE.2.2
  have hemE : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero]
      using he 3 (by decide)
  have hEcases := binary_high_zero (a 3) (a 4) (t 3).high
    (ht 3 (by decide)).1 (ht 3 (by decide)).2.2.1 eqE hemE hbinary
  have hFbound : a 2 ≤ 18 := (ht 2 (by decide)).1
  have hFnext : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have eqF : (a 2+(t 2).high)/10 = (s 2).high :=
    (ht 2 (by decide)).2.2.2.1
  have hFbit : (s 2).high ≤ 1 := by omega
  have hemF : (a 2+1)%10+(4+(s 2).high) = a 3 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,hF.2.2]
      using he 2 (by decide)
  have hmF : (a 2+1)%10 < 10 := Nat.mod_lt _ (by decide)
  have hEupper : a 3 ≤ 14 := by omega
  have hEten : a 3 = 10 := by
    rcases hEcases with h10 | h15
    · exact h10.1
    · omega
  have hFcases := middle_five_fourteen (a 2) (t 2).high (s 2).high
    hFbound hFnext eqF (hemF.trans hEten)
  have eqG : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide)).2.2.2.1.trans hG.2.2
  have hemG : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,hG.1,if_true,hG.2.1,Nat.add_zero]
      using he 1 (by decide)
  have hGcases := high_zero_five_fourteen (a 1) (a 2) (t 1).high
    (ht 1 (by decide)).1 (ht 1 (by decide)).2.2.1 eqG hemG hFcases
  rcases hGcases with h12 | h17 <;> omega

#print axioms small_delay_binary_tail_impossible
end Direct196Overflow.AZeroHighGBinaryTail
