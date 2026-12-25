import P196.Direct196Overflow.AZeroElevenFourTail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, r < 3 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (_hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (_hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).delay.toNat = 4+(s 1).high)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (_hb : a 3 = 0 ∨ a 3 = 11) (_hbn : b 3 = 0 ∨ b 3 = 11),
    a 0 = 16 ∧ a 1 = 14 ∧ a 2 = 10 ∧ a 3 = 0 :=
  @Direct196Overflow.AZeroElevenFourTail.eleven_four_two_columns

example :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, r < 3 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, r < 3 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, r < 3 → emit (u r) (c r) (v r).high = c (r+1))
    (_hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (_hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).delay.toNat = 0)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_h16 : a 0 = 16)
    (_hb : a 3 = 0 ∨ a 3 = 11) (_hbn : b 3 = 0 ∨ b 3 = 11)
    (_hbm : c 3 = 0 ∨ c 3 = 11),
    a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11 ∧
    b 0 = 16 ∧ b 1 = 14 ∧ b 2 = 10 ∧ b 3 = 0 :=
  @Direct196Overflow.AZeroElevenFourTail.sixteen_then_two_binary_columns

#print axioms Direct196Overflow.AZeroElevenFourTail.eleven_four_two_columns
#print axioms Direct196Overflow.AZeroElevenFourTail.sixteen_then_two_binary_columns
