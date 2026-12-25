import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
The complementary eta1 suffix forces next P delay at least6,
next L low0/high0, and next K high0. The SAME next P/L/K column
requires delay at most4. The second column needs only three
transitions and two emissions; no second binary-D condition is used.
-/
namespace Direct196Overflow.AZeroComplementaryTwoColumn
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem growing_low_middle_delay_upper
    (p l k p' l' k' : State) (a b c : Nat)
    (_hp : Transition p a p') (hl : Transition l b l')
    (hk : Transition k c k')
    (hpl : emit p a p'.high = b) (hlk : emit l b l'.high = c)
    (hpg : p.overflow = 1)
    (hlg : l.overflow = 0) (hll : l.low = 0) (hlh : l.high = 0)
    (hkh : k.high = 0) :
    p.delay.toNat ≤ 4 := by
  have hlq : (b+l'.high)/10 = 0 := hl.2.2.2.1.trans hlh
  have hkq : (c+k'.high)/10 = 0 := hk.2.2.2.1.trans hkh
  have hlt0 : b < 10 := by omega
  have hlt1 : b+l'.high < 10 := by omega
  have hem : c = b+(b+l'.high) := by
    simpa only [emit,hlg,if_true,hll,Nat.add_zero,
      Nat.mod_eq_of_lt hlt0,Nat.mod_eq_of_lt hlt1] using hlk.symm
  have hb : b ≤ 4 := by omega
  have hpe : b = (a+p.low)%10+p.delay.toNat := by
    simpa only [emit,hpg,Nat.one_ne_zero,if_false] using hpl.symm
  omega

theorem complementary_eta_one_next_ports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).low = 1 ∧
      (s 0).high = 1 ∧ (s 0).delay.toNat = 0)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 1 ∧ (s 5).delay.toNat = 9)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11) :
    (t 0).overflow = 1 ∧ 6 ≤ (t 0).delay.toNat ∧
      (t 1).overflow = 0 ∧ (t 1).low = 0 ∧
      (t 1).high = 0 ∧ (t 2).high = 0 := by
  have htail := AZeroBinaryTailForcing.binary_tail_complementary_ports_force_six_add_eta
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    1 (by decide)
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hL hK (Or.inr ⟨hJ,hI⟩) hH hG hF hE hbinary
  have ha1 : a 1 = 7 := htail
  have ha6 := AZeroBinaryTailForcing.terminal_three_inputs_public
    (s 6) (s 7) (s 8) (t 6) (t 7) (t 8) (a 6) (a 7) (a 8) (a 9)
    (ht 6 (by decide)) (ht 7 (by decide)) (ht 8 (by decide))
    (he 6 (by decide)) (he 7 (by decide)) (he 8 (by decide))
    hG hF hE hbinary
  have hb5 : (t 5).high ≤ 1 := (ht 5 (by decide)).2.2.1
  have hbound5 : a 5 ≤ 18 := (ht 5 (by decide)).1
  have hq5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide)).2.2.2.1.trans hH.2.2.1
  have hdiv5 : (a 5+1)/10 = 1 := by omega
  have hem5 : a 6 = (a 5+1)%10+9 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      hH.2.2.2,Nat.reduceAdd] using (he 5 (by decide)).symm
  have hm5 := Nat.mod_add_div (a 5+1) 10
  rw [hdiv5] at hm5
  have ha5 : a 5 = 14 ∨ a 5 = 16 := by omega
  have hb4 : (t 4).high ≤ 1 := (ht 4 (by decide)).2.2.1
  have hbound4 : a 4 ≤ 18 := (ht 4 (by decide)).1
  have hq4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide)).2.2.2.1.trans hI.2.2
  have hem4 : a 5 = a 4%10+(a 4+(t 4).high)%10 := by
    simpa only [emit,hI.1,if_true,hI.2.1,Nat.add_zero,Nat.reduceAdd]
      using (he 4 (by decide)).symm
  have hne4 : a 4 ≠ 9 := by
    intro h9
    have hh : (t 4).high = 1 := by omega
    rw [h9,hh] at hem4
    omega
  have hdiv4 : a 4/10 = 1 := by omega
  have hm40 := Nat.mod_add_div (a 4) 10
  have hm41 := Nat.mod_add_div (a 4+(t 4).high) 10
  rw [hdiv4] at hm40
  rw [hq4] at hm41
  have ha4 : a 4 = 17 ∨ a 4 = 18 := by omega
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have hq3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide)).2.2.2.1.trans hJ.2.2
  have hem3 : a 4 = (a 3+1)%10+(a 3+(t 3).high)%10 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,Nat.reduceAdd]
      using (he 3 (by decide)).symm
  have hne3 : a 3 ≠ 9 := by
    intro h9
    have hh : (t 3).high = 0 := by omega
    rw [h9,hh] at hem3
    omega
  have hlt30 : a 3+1 < 10 := by omega
  have hlt31 : a 3+(t 3).high < 10 := by omega
  rw [Nat.mod_eq_of_lt hlt30,Nat.mod_eq_of_lt hlt31] at hem3
  have ha3 : a 3 = 8 := by omega
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have hem1 : a 2 = a 1%10+(a 1+(t 1).high)%10 := by
    simpa only [emit,hL.1,if_true,hL.2.1,Nat.add_zero,Nat.reduceAdd]
      using (he 1 (by decide)).symm
  rw [ha1] at hem1
  have ha2 : a 2 = 14+(t 1).high := by omega
  have hq2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide)).2.2.2.1.trans hK.2.2
  have hdiv2 : a 2/10 = 1 := by omega
  have hem2 : a 3 = a 2%10+(a 2+(t 2).high)%10 := by
    simpa only [emit,hK.1,if_true,hK.2.1,Nat.add_zero,Nat.reduceAdd]
      using (he 2 (by decide)).symm
  have hm20 := Nat.mod_add_div (a 2) 10
  have hm21 := Nat.mod_add_div (a 2+(t 2).high) 10
  rw [hdiv2] at hm20
  rw [hq2] at hm21
  have hLhigh : (t 1).high = 0 := by omega
  have hKhigh : (t 2).high = 0 := by omega
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  have hbound0 : a 0 ≤ 18 := (ht 0 (by decide)).1
  have hq0 : (a 0+(t 0).high)/10 = 1 :=
    (ht 0 (by decide)).2.2.2.1.trans hP.2.2.1
  have hdiv0 : (a 0+1)/10 = 1 := by omega
  have hem0 : a 1 = (a 0+1)%10 := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,hP.2.1,
      hP.2.2.2,Nat.add_zero,Nat.reduceAdd] using (he 0 (by decide)).symm
  have hm0 := Nat.mod_add_div (a 0+1) 10
  rw [hdiv0] at hm0
  have ha0 : a 0 = 16 := by omega
  have hd : (t 0).delay.toNat = (a 0+(t 0).high)%10 := by
    have hh := congrArg (fun q : State => q.delay.toNat)
      (ht 0 (by decide)).2.2.2.2
    simpa [nextState,hP.1] using hh
  have hdelay : 6 ≤ (t 0).delay.toNat := by omega
  have hPg : (t 0).overflow = 1 := by
    have hh := congrArg State.overflow (ht 0 (by decide)).2.2.2.2
    simpa only [nextState,hP.1] using hh
  have hLg : (t 1).overflow = 0 := by
    have hh := congrArg State.overflow (ht 1 (by decide)).2.2.2.2
    simpa only [nextState,hL.1] using hh
  have hLlow : (t 1).low = 0 := by
    have hh := congrArg State.low (ht 1 (by decide)).2.2.2.2
    simpa [nextState,hL.2.1,ha1] using hh
  exact ⟨hPg,hdelay,hLg,hLlow,hLhigh,hKhigh⟩

theorem complementary_eta_one_two_columns_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).low = 1 ∧
      (s 0).high = 1 ∧ (s 0).delay.toNat = 0)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 1 ∧ (s 5).delay.toNat = 9)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11)
    (htnext : ∀ r, r < 3 → Transition (t r) (b r) (u r))
    (henext : ∀ r, r < 2 → emit (t r) (b r) (u r).high = b (r+1)) : False := by
  obtain ⟨hPg,hPd,hLg,hLl,hLh,hKh⟩ :=
    complementary_eta_one_next_ports s t a ht he hP hL hK hJ hI hH hG hF hE hbinary
  have hupper := growing_low_middle_delay_upper
    (t 0) (t 1) (t 2) (u 0) (u 1) (u 2) (b 0) (b 1) (b 2)
    (htnext 0 (by decide)) (htnext 1 (by decide)) (htnext 2 (by decide))
    (henext 0 (by decide)) (henext 1 (by decide))
    hPg hLg hLl hLh hKh
  omega

#print axioms growing_low_middle_delay_upper
#print axioms complementary_eta_one_next_ports
#print axioms complementary_eta_one_two_columns_impossible
end Direct196Overflow.AZeroComplementaryTwoColumn
