import P196.Direct196Nongrowth.TenSeventeenOneAncestralInverse
import P196.Direct196Nongrowth.TenSeventeenOneAncestralExtension

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
  CarryHistory DecimalPrefixObstruction

set_option Elab.async false
set_option autoImplicit false
set_option warningAsError true

example
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hb : b = 3 ∨ b = 12) (hc : c = 7 ∨ c = 16)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 14 b c) :
    carry q L = 0 ∧
      Prefix q L 7 (b / 2) (if b = 3 then 10 + c / 2 else c / 2)  :=
  Direct196TenSeventeenOne.AncestralInverse.incoming_fourteen q L b c ha hb hc hp

example
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hbc : (b = 1 ∧ (c = 13 ∨ c = 18)) ∨
      (b = 6 ∧ (c = 3 ∨ c = 8)))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 7 b c) :
    carry q L = 0 ∧
      Prefix q L 3 (10 + b / 2)
        (if b = 1 then 10 + (c - 1) / 2 else (c - 1) / 2)  :=
  Direct196TenSeventeenOne.AncestralInverse.incoming_seven q L b c ha hbc hp

example
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hbc : (b = 10 ∧ c = 18) ∨ (b = 13 ∧ (c = 1 ∨ c = 3)))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 b c) :
    carry q L = 0 ∧
      Prefix q L 1 (10 + b / 2)
        (if b = 10 then 8 else 9 + (c + 1) / 2)  :=
  Direct196TenSeventeenOne.AncestralInverse.incoming_three q L b c ha hbc hp

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 10 16)
    (hc : carry q L = 0) : Prefix q L 1 15 7  :=
  Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_nongrowth q L ha hp hc

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 10 16)
    (hc : carry q L = 1) :
    Prefix q L 12 7 9 ∨ Prefix q L 12 7 18 ∨ Prefix q L 12 16 18  :=
  Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_overflow q L ha hp hc

example
    (q : Nat → Nat) (L b c : Nat) (ha : Admissible L q)
    (hbc : (b = 7 ∧ (c = 9 ∨ c = 18)) ∨ (b = 16 ∧ c = 18))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 12 b c) :
    carry q L = 0 ∧
      ((b = 7 ∧ c = 9 ∧ (Prefix q L 6 3 9 ∨ Prefix q L 6 3 14)) ∨
       (b = 16 ∧ c = 18 ∧ Prefix q L 6 8 9))  :=
  Direct196TenSeventeenOne.AncestralExtension.incoming_twelve_survivors q L b c ha hbc hp

#check @Direct196TenSeventeenOne.AncestralInverse.incoming_fourteen
#check @Direct196TenSeventeenOne.AncestralInverse.incoming_seven
#check @Direct196TenSeventeenOne.AncestralInverse.incoming_three
#check @Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_nongrowth
#check @Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_overflow
#check @Direct196TenSeventeenOne.AncestralExtension.incoming_twelve_survivors

#print axioms Direct196TenSeventeenOne.AncestralInverse.incoming_fourteen
#print axioms Direct196TenSeventeenOne.AncestralInverse.incoming_seven
#print axioms Direct196TenSeventeenOne.AncestralInverse.incoming_three
#print axioms Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_nongrowth
#print axioms Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_overflow
#print axioms Direct196TenSeventeenOne.AncestralExtension.incoming_twelve_survivors
