import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
The L11/K10/J01/I11 family forces L input13 and P input4.
The accepted G/F/E tail theorem supplies G input14 or16.
A preceding growing R with delay at least5 cannot emit that P input.
All ten original transitions and adjacent emissions remain explicit.
-/
namespace Direct196Overflow.AZeroBinaryThirteen
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

private theorem H_inputs
    (q b h c : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hdiv : (q+b)/10 = h)
    (hem : (q+1)%10+(8+h) = c)
    (hc : c = 14 ∨ c = 16) :
    q = 5 ∨ q = 7 ∨ q = 14 ∨ q = 16 := by
  have hh : h = 0 ∨ h = 1 := by omega
  rcases hh with h0 | h1
  · rw [h0] at hdiv hem
    rcases hc with h14 | h16
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · rw [h1] at hdiv hem
    rcases hc with h14 | h16
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem I_inputs
    (q b c : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hdiv : (q+b)/10 = 1)
    (_hem : (q+1)%10+(q+b)%10 = c)
    (hc : c = 5 ∨ c = 7 ∨ c = 14 ∨ c = 16) :
    q = 12 ∨ q = 13 ∨ q = 16 ∨ q = 17 := by
  rcases hc with h5 | h7 | h14 | h16
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem J_inputs
    (q b c : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hdiv : (q+b)/10 = 1)
    (_hem : q%10+(q+b)%10 = c)
    (hc : c = 12 ∨ c = 13 ∨ c = 16 ∨ c = 17) :
    q = 16 ∨ q = 18 := by
  rcases hc with h12 | h13 | h16 | h17
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private theorem K_inputs
    (q b c : Nat)
    (_hb : b ≤ 1) (_hdiv : (q+b)/10 = 0)
    (_hem : (q+1)%10+(q+b)%10 = c)
    (hc : c = 16 ∨ c = 18) :
    q = 7 ∨ q = 8 := by
  rcases hc with h16 | h18
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem L_input
    (q b c : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_hdiv : (q+b)/10 = 1)
    (_hem : (q+1)%10+(q+b)%10 = c)
    (hc : c = 7 ∨ c = 8) :
    q = 13 := by
  rcases hc with h7 | h8 <;> omega

private theorem P_input
    (q b c : Nat)
    (hdiv : (q+b)/10 = 0)
    (hem : q%10+9 = c) (hc : c = 13) :
    q = 4 := by
  have hlt : q < 10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hem
  omega

/-- Same original rows R,P,L,K,J,I,H,G,F,E with binary D.
Only R growth and its delay lower bound are required; R low/high are
unrestricted. H's high bit bound follows from its original transition. -/
theorem root_delay_binary_thirteen_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1) (hdelay : 5 ≤ (s 0).delay.toNat)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).high = 0 ∧ (s 1).delay.toNat = 9)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1)
    (hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).delay.toNat = 8+(s 6).high)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) : False := by
  have hemR : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hR,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hRlower : 5 ≤ a 1 := by omega
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have he8 : emit (s 8) (a 8) (t 8).high = a 9 := by
    simpa only [Nat.reduceAdd] using he 8 (by decide)
  have he9 : emit (s 9) (a 9) (t 9).high = a 10 := by
    simpa only [Nat.reduceAdd] using he 9 (by decide)
  have hGc := terminal_three_inputs_public
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide)) (ht 8 (by decide)) (ht 9 (by decide))
    he7 he8 he9 hG hF hE hbinary
  have hemH : (a 6+1)%10+(8+(s 6).high) = a 7 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,hH.2.2]
      using he 6 (by decide)
  have hHc := H_inputs (a 6) (t 6).high (s 6).high (a 7)
    (ht 6 (by decide)).1 (ht 6 (by decide)).2.2.1
    (ht 6 (by decide)).2.2.2.1 hemH hGc
  have eqI : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide)).2.2.2.1.trans hI.2.2
  have hemI : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,hI.1,if_true,hI.2.1] using he 5 (by decide)
  have hIc := I_inputs (a 5) (t 5).high (a 6)
    (ht 5 (by decide)).1 (ht 5 (by decide)).2.2.1 eqI hemI hHc
  have eqJ : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide)).2.2.2.1.trans hJ.2.2
  have hemJ : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,Nat.add_zero] using he 4 (by decide)
  have hJc := J_inputs (a 4) (t 4).high (a 5)
    (ht 4 (by decide)).1 (ht 4 (by decide)).2.2.1 eqJ hemJ hIc
  have eqK : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide)).2.2.2.1.trans hK.2.2
  have hemK : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,hK.1,if_true,hK.2.1] using he 3 (by decide)
  have hKc := K_inputs (a 3) (t 3).high (a 4)
    (ht 3 (by decide)).2.2.1 eqK hemK hJc
  have eqL : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide)).2.2.2.1.trans hL.2.2
  have hemL : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hL.1,if_true,hL.2.1] using he 2 (by decide)
  have hL13 := L_input (a 2) (t 2).high (a 3)
    (ht 2 (by decide)).1 (ht 2 (by decide)).2.2.1 eqL hemL hKc
  have eqP : (a 1+(t 1).high)/10 = 0 :=
    (ht 1 (by decide)).2.2.2.1.trans hP.2.2.1
  have hemP : a 1%10+9 = a 2 := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,hP.2.1,Nat.add_zero,
      hP.2.2.2] using he 1 (by decide)
  have hP4 := P_input (a 1) (t 1).high (a 2) eqP hemP hL13
  exact (by decide : ¬ (5 ≤ 4)) (hP4 ▸ hRlower)

#print axioms root_delay_binary_thirteen_impossible
end Direct196Overflow.AZeroBinaryThirteen
