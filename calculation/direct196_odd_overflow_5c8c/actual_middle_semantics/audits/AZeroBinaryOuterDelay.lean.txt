import P196.Direct196Overflow.AZeroBinaryOuterDelay

open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s t : Nat → State) (a : Nat → Nat) (eta beta : Nat) (_heta : eta ≤ 1) (_hbeta : beta ≤ 1)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (_hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (_hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (_hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = eta ∧ (s 5).delay.toNat = 8+eta)
    (_hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (_hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (_hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (_hbinary : a 9 = 0 ∨ a 9 = 11),
    a 0 = 2+eta+9*beta :=
  @Direct196Overflow.AZeroBinaryOuterDelay.outer_one_one_forced_P_input

#print axioms Direct196Overflow.AZeroBinaryOuterDelay.outer_one_one_forced_P_input

example : ∀
    (s t : Nat → State) (a : Nat → Nat) (eta beta : Nat) (_heta : eta ≤ 1) (_hbeta : beta ≤ 1)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).high = beta ∧ (s 1).delay.toNat = 8+beta)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (_hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0)
    (_hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11),
    (s 0).delay.toNat ≤ 2+eta+9*beta ∧
      2+eta+9*beta ≤ (s 0).delay.toNat+9 :=
  @Direct196Overflow.AZeroBinaryOuterDelay.outer_one_one_R_delay_bounds

#print axioms Direct196Overflow.AZeroBinaryOuterDelay.outer_one_one_R_delay_bounds
