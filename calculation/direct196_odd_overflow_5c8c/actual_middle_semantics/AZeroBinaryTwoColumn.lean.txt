import P196.Direct196Overflow.AZeroBinaryOuterDelay
import P196.Direct196Overflow.AZeroThreeRowDelay

/-!
Two-column obstruction for the original P/L/K/J/I/H/G/F/E chain.
The first column has H low1/high0/delay8 and the specified outer11 ports.
It forces the NEXT P delay at most3, NEXT L low1/high1, and NEXT K high1.
The same next states therefore contradict the existing three-row delay
bound at the second column. A second binary-D premise is unnecessary.

This is a conditional local theorem. An actual-orbit application must
supply both columns on the SAME physical rows and digit maps.
-/
namespace Direct196Overflow.AZeroBinaryTwoColumn
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem outer_one_one_zero_eta_next_ports
    (s t : Nat → State) (a : Nat → Nat) (beta : Nat) (hbeta : beta ≤ 1)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 8)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11) :
    (t 0).overflow = 1 ∧ (t 0).delay.toNat ≤ 3 ∧
      (t 1).overflow = 0 ∧ (t 1).low = 1 ∧
      (t 1).high = 1 ∧ (t 2).high = 1 := by
  have hpin := AZeroBinaryOuterDelay.outer_one_one_forced_P_input
    s t a 0 beta (by decide) hbeta ht he hP hL hK hJ hI hH hG hF hE hbinary
  have ha0 : a 0 = 2+9*beta := by
    simpa only [Nat.add_zero] using hpin
  have htail := AZeroBinaryTailForcing.binary_tail_outer_one_one_forces_ten_add_eta
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    0 (by decide)
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha1 : a 1 = 10 := by simpa only [Nat.add_zero] using htail
  have ha6 := AZeroBinaryTailForcing.terminal_three_inputs_public
    (s 6) (s 7) (s 8) (t 6) (t 7) (t 8) (a 6) (a 7) (a 8) (a 9)
    (ht 6 (by decide)) (ht 7 (by decide)) (ht 8 (by decide))
    (he 6 (by decide)) (he 7 (by decide)) (he 8 (by decide))
    hG hF hE hbinary
  have hq5 : (a 5 + (t 5).high) / 10 = 0 :=
    (ht 5 (by decide)).2.2.2.1.trans hH.2.2.1
  have hem5 : a 6 = (a 5+1)%10+8 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      hH.2.2.2,Nat.reduceAdd] using (he 5 (by decide)).symm
  have ha5 : a 5 = 5 ∨ a 5 = 7 := by omega
  have hb4 : (t 4).high ≤ 1 := (ht 4 (by decide)).2.2.1
  have hbound4 : a 4 ≤ 18 := (ht 4 (by decide)).1
  have hq4 : (a 4 + (t 4).high) / 10 = 1 :=
    (ht 4 (by decide)).2.2.2.1.trans hI.2.2
  have hf4 : (a 4+1)/10 = 1 := by omega
  have hem4 : a 5 = (a 4+1)%10+(a 4+(t 4).high)%10 := by
    simpa only [emit,hI.1,if_true,hI.2.1,Nat.reduceAdd]
      using (he 4 (by decide)).symm
  have hm40 := Nat.mod_add_div (a 4+1) 10
  have hm41 := Nat.mod_add_div (a 4+(t 4).high) 10
  rw [hf4] at hm40
  rw [hq4] at hm41
  have ha4 : a 4 = 12 ∨ a 4 = 13 := by omega
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have hq3 : (a 3 + (t 3).high) / 10 = 0 :=
    (ht 3 (by decide)).2.2.2.1.trans hJ.2.2
  have hlt30 : a 3 < 10 := by omega
  have hlt31 : a 3+(t 3).high < 10 := by omega
  have hem3 : a 4 = a 3 % 10+(a 3+(t 3).high)%10 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,Nat.add_zero,Nat.reduceAdd]
      using (he 3 (by decide)).symm
  rw [Nat.mod_eq_of_lt hlt30,Nat.mod_eq_of_lt hlt31] at hem3
  have ha3 : a 3 = 6 := by omega
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have hem1 : a 2 = (a 1+1)%10+(a 1+(t 1).high)%10 := by
    simpa only [emit,hL.1,if_true,hL.2.1,Nat.reduceAdd]
      using (he 1 (by decide)).symm
  rw [ha1] at hem1
  have ha2 : a 2 = 1+(t 1).high := by omega
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have hlt20 : a 2+1 < 10 := by omega
  have hlt21 : a 2+(t 2).high < 10 := by omega
  have hem2 : a 3 = (a 2+1)%10+(a 2+(t 2).high)%10 := by
    simpa only [emit,hK.1,if_true,hK.2.1,Nat.reduceAdd]
      using (he 2 (by decide)).symm
  rw [Nat.mod_eq_of_lt hlt20,Nat.mod_eq_of_lt hlt21] at hem2
  have hLhigh : (t 1).high = 1 := by omega
  have hKhigh : (t 2).high = 1 := by omega
  have hLlow : (t 1).low = 1 := by
    have hh := congrArg State.low (ht 1 (by decide)).2.2.2.2
    simpa [nextState,hL.2.1,ha1] using hh
  have hLg : (t 1).overflow = 0 := by
    have hh := congrArg State.overflow (ht 1 (by decide)).2.2.2.2
    simpa only [nextState,hL.1] using hh
  have hPg : (t 0).overflow = 1 := by
    have hh := congrArg State.overflow (ht 0 (by decide)).2.2.2.2
    simpa only [nextState,hP.1] using hh
  have hd : (t 0).delay.toNat = (a 0+(t 0).high)%10 := by
    have hh := congrArg (fun q : State => q.delay.toNat)
      (ht 0 (by decide)).2.2.2.2
    simpa [nextState,hP.1] using hh
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  have hdelay : (t 0).delay.toNat ≤ 3 := by
    have hb : beta=0 ∨ beta=1 := by omega
    rcases hb with hb | hb
    · rw [hb] at ha0
      omega
    · rw [hb] at ha0
      omega
  exact ⟨hPg,hdelay,hLg,hLlow,hLhigh,hKhigh⟩

theorem outer_one_one_zero_eta_two_columns_impossible
    (s t u : Nat → State) (a b : Nat → Nat) (beta : Nat) (hbeta : beta ≤ 1)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 8)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11)
    (htnext : ∀ r, r < 9 → Transition (t r) (b r) (u r))
    (henext : ∀ r, r < 9 → emit (t r) (b r) (u r).high = b (r+1)) : False := by
  obtain ⟨hPg,hPd,hLg,hLl,hLh,hKh⟩ :=
    outer_one_one_zero_eta_next_ports s t a beta hbeta
      ht he hP hL hK hJ hI hH hG hF hE hbinary
  exact AZeroThreeRowDelay.no_small_delay_column
    (t 0) (t 1) (t 2) (u 0) (u 1) (u 2) (b 0) (b 1) (b 2)
    (htnext 0 (by decide)) (htnext 1 (by decide)) (htnext 2 (by decide))
    (henext 0 (by decide)) (henext 1 (by decide))
    hPg hLg hLl hLh hKh (by omega)

#print axioms outer_one_one_zero_eta_next_ports
#print axioms outer_one_one_zero_eta_two_columns_impossible
end Direct196Overflow.AZeroBinaryTwoColumn
