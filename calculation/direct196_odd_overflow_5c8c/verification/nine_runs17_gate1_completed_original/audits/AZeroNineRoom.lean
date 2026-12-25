import P196.Direct196Overflow.AZeroNineRoom

open FoldedDecimal
open Agent107.FoldedTransducer
set_option autoImplicit false

example :
    ∀ (q : Nat → Nat) (L j : Nat)
      (_ha : Admissible L q) (_hj : j < L)
      (_hl : (actualState L q j).low = 1)
      (_hh : (actualState L q j).high = 0)
      (_hn : q j = 9),
      (actualState L q (j+1)).low = 1 ∧
        (actualState L q (j+1)).high = 0 :=
  Direct196Overflow.AZeroNineRoom.nine_next_ports

example :
    ∀ (q : Nat → Nat) (L j : Nat)
      (_ha : Admissible L q) (_hroom : 2*j < L)
      (_hl : (actualState L q j).low = 1)
      (_hh : (actualState L q j).high = 0)
      (_hn : q j = 9), 2*(j+1) < L :=
  Direct196Overflow.AZeroNineRoom.actual_nine_advances_room

example :
    ∀ (q : Nat → Nat) (L W j : Nat)
      (_ha : Admissible L q) (_hwidth : L = W+1)
      (_hroom : 2*j ≤ W)
      (_hl : (actualState L q j).low = 1)
      (_hh : (actualState L q j).high = 0)
      (_hn : q j = 9), 2*(j+1) ≤ W :=
  Direct196Overflow.AZeroNineRoom.width_one_less_nine_advances_room

#print axioms Direct196Overflow.AZeroNineRoom.nine_next_ports
#print axioms Direct196Overflow.AZeroNineRoom.actual_nine_advances_room
#print axioms Direct196Overflow.AZeroNineRoom.width_one_less_nine_advances_room
