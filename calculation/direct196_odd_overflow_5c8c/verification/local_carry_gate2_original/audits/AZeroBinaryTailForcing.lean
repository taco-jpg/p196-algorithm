import P196.Direct196Overflow.AZeroBinaryTailForcing
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 1)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11),
a 0 = 12 :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_forces_twelve

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hP : (s 0).overflow = 1 ∧ (s 0).delay.toNat ≤ 2)
    (_hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (_hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0)
    (_hH : (s 5).overflow = 1 ∧ (s 5).low = 0 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 9)
    (_hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (_hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (_hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (_hbinary : a 9 = 0 ∨ a 9 = 11),
False :=
  @Direct196Overflow.AZeroBinaryTailForcing.small_source_delay_impossible

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_forces_twelve
#print axioms Direct196Overflow.AZeroBinaryTailForcing.small_source_delay_impossible

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11),
a 0 = 6+eta :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_forces_six_add_eta

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (_hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0)
    (_hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11),
6+eta ≤ (s 0).delay.toNat + (s 1).delay.toNat :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_delay_sum_lower_bound

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_forces_six_add_eta
#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_delay_sum_lower_bound

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hJI :
      ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
        ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∨
      ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
        ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1))
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11),
a 0 = 6+eta :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_complementary_ports_force_six_add_eta

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (_hJI :
      ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0) ∧
        ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∨
      ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
        ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1))
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11),
6+eta ≤ (s 0).delay.toNat + (s 1).delay.toNat :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_complementary_delay_sum_lower_bound

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_complementary_ports_force_six_add_eta
#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_complementary_delay_sum_lower_bound

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11),
a 0 = 10+eta :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_outer_one_one_forces_ten_add_eta

example : ∀ (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (_heta : eta ≤ 1)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hP : (s 0).overflow = 1)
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
1+eta ≤ (s 0).delay.toNat :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_outer_one_one_delay_lower_bound

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_outer_one_one_forces_ten_add_eta
#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_outer_one_one_delay_lower_bound

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11),
False :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_double_one_zero_impossible

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_double_one_zero_impossible

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧
      (s 0).high = 1)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧
      (s 1).high = 1)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧
      (s 2).high = 0)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 0)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧
      (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11) ,
    a 0 = 15 :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_double_high_forces_fifteen

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_double_high_forces_fifteen

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 0 ∧ (s 1).delay.toNat = 9)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧
      (s 2).high = 1)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 1)
    (_hJ : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧
      (s 4).high = 0)
    (_hI : (s 5).overflow = 0 ∧ (s 5).low = 0 ∧
      (s 5).high = 0)
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 0 ∧
      (s 6).high = 0 ∧ (s 6).delay.toNat = 9)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧
      (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧
      (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11) ,
    (s 0).delay.toNat ≤ 5 :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_fifteen_R_delay_upper

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_fifteen_R_delay_upper

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (_hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧
      (s 0).high = 0)
    (_hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧
      (s 1).high = 1)
    (_hJ : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧
      (s 2).high = 1)
    (_hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧
      (s 3).high = 0)
    (_hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (_hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 1)
    (_hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (_hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧
      (s 7).high = 0)
    (_hbinary : a 8 = 0 ∨ a 8 = 11) ,
    a 0 = 7 :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_high_J_forces_seven

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_high_J_forces_seven

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hR : (s 0).overflow = 1)
    (_hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1)
    (_hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧
      (s 2).high = 0)
    (_hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 1)
    (_hJ : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧
      (s 4).high = 1)
    (_hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 0)
    (_hH : (s 6).overflow = 1 ∧ (s 6).low = 0 ∧
      (s 6).high = 0 ∧ (s 6).delay.toNat = 9)
    (_hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧
      (s 7).high = 1)
    (_hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧
      (s 9).high = 0)
    (_hbinary : a 10 = 0 ∨ a 10 = 11) ,
    7 ≤ (s 0).delay.toNat + (s 1).delay.toNat :=
  @Direct196Overflow.AZeroBinaryTailForcing.binary_tail_seven_delay_sum_lower

#print axioms Direct196Overflow.AZeroBinaryTailForcing.binary_tail_seven_delay_sum_lower

example : ∀
    (g f e g' f' e' : State) (a b c d : Nat)
    (_hgt : Transition g a g') (_hft : Transition f b f')
    (_het : Transition e c e')
    (_hge : emit g a g'.high = b)
    (_hfe : emit f b f'.high = c)
    (_hee : emit e c e'.high = d)
    (_hg : g.overflow = 0 ∧ g.low = 1 ∧ g.high = 1)
    (_hf : f.overflow = 1 ∧ f.low = 1 ∧ f.high = 1 ∧ f.delay.toNat = 0)
    (_he : e.overflow = 0 ∧ e.low = 0 ∧ e.high = 0)
    (_hd : d = 0 ∨ d = 11),
    a = 14 ∨ a = 16 :=
  @Direct196Overflow.AZeroBinaryTailForcing.terminal_three_inputs_public

#print axioms Direct196Overflow.AZeroBinaryTailForcing.terminal_three_inputs_public
