import P196.Direct196Overflow.AZeroBinaryTailForcing

/-! Symbolic preceding-row constraints for the same retained binary tail.
No outgoing graph query or centre completion is used. -/
namespace Direct196Overflow.AZeroBinaryOuterDelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem outer_one_one_forced_P_input
    (s t : Nat → State) (a : Nat → Nat) (eta beta : Nat) (heta : eta ≤ 1) (hbeta : beta ≤ 1)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = eta ∧ (s 5).delay.toNat = 8+eta)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11) :
    a 0 = 2+eta+9*beta := by
  have htail := AZeroBinaryTailForcing.binary_tail_outer_one_one_forces_ten_add_eta
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    eta heta
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha1 : a 1 = 10+eta := htail
  have he0 : a 1 = a 0 % 10 + (8+beta) := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,hP.2.1,
      Nat.add_zero,hP.2.2.2,Nat.reduceAdd] using (he 0 (by decide)).symm
  have ht0 := ht 0 (by decide)
  have hb0 : (t 0).high ≤ 1 := ht0.2.2.1
  have hbound0 : a 0 ≤ 18 := ht0.1
  have hq0 : (a 0 + (t 0).high) / 10 = beta :=
    ht0.2.2.2.1.trans hP.2.2.1
  have hcases : beta = 0 ∨ beta = 1 := by omega
  rcases hcases with h0 | h1
  · have hlt : a 0 < 10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at he0
    omega
  · have hge : 9 ≤ a 0 := by omega
    have hne : a 0 ≠ 9 := by
      intro h9
      simp only [h9,Nat.reduceMod] at he0
      omega
    have hfloor : a 0 / 10 = 1 := by omega
    have hm := Nat.mod_add_div (a 0) 10
    rw [hfloor] at hm
    omega

theorem outer_one_one_R_delay_bounds
    (s t : Nat → State) (a : Nat → Nat) (eta beta : Nat) (heta : eta ≤ 1) (hbeta : beta ≤ 1)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).high = beta ∧ (s 1).delay.toNat = 8+beta)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0)
    (hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) :
    (s 0).delay.toNat ≤ 2+eta+9*beta ∧
      2+eta+9*beta ≤ (s 0).delay.toNat+9 := by
  have hPinput := outer_one_one_forced_P_input
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    eta beta heta hbeta
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hP hL hK hJ hI hH hG hF hE hbinary
  have ha1 : a 1 = 2+eta+9*beta := hPinput
  have he0 : a 1 = (a 0 + (s 0).low) % 10 + (s 0).delay.toNat := by
    simpa only [emit,hR,Nat.one_ne_zero,if_false,Nat.reduceAdd]
      using (he 0 (by decide)).symm
  have hrem := Nat.mod_lt (a 0 + (s 0).low) (by decide : 0 < 10)
  omega

#print axioms outer_one_one_forced_P_input
#print axioms outer_one_one_R_delay_bounds
end Direct196Overflow.AZeroBinaryOuterDelay
