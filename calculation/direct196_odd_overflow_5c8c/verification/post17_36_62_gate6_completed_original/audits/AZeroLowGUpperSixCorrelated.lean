import P196.Direct196Overflow.AZeroLowGUpperSixCorrelated
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
open Direct196Overflow.AZeroAbsorbingLow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (w : Nat → Nat) (s t u v z : Nat → State) (a b c d : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_htk : ∀ r, r < 10 → Transition (v r) (d r) (z r))
    (_hek : ∀ r, r < 10 → emit (v r) (d r) (z r).high = d (r+1))
    (_hp : SixContinuation w s) (_hw : w 1 = 8) (_hH : (s 6).high = 0)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hbn : b 10 = 0 ∨ b 10 = 11)
    (_hbm : c 10 = 0 ∨ c 10 = 11),
    LowTrapped (u 1) (u 2) ∨
      (a 7 = 16 ∧ b 7 = 16 ∧ c 7 = 9 ∧
       c 1 = 3 ∧ c 2 = 13 ∧ c 3 = 7 ∧ c 4 = 14 ∧ c 5 = 9 ∧
       c 6 = 0 ∧ c 8 = 0 ∧ c 9 = 5 ∧ c 10 = 11) :=
  @Direct196Overflow.AZeroLowGUpperSixCorrelated.first_arm_low_H_four_columns

#print axioms Direct196Overflow.AZeroLowGUpperSixCorrelated.first_arm_low_H_four_columns
