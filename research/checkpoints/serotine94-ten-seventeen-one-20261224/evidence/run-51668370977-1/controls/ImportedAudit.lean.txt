import P196.Direct196Nongrowth.TenSeventeenOneInverse

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
  CarryHistory DecimalPrefixObstruction

set_option Elab.async false
set_option autoImplicit false
set_option warningAsError true

-- Imported definition availability, outside the registered endpoint set.
example : (Nat → Nat) → Nat → Nat := carry
example : Nat → (Nat → Nat) → Prop := Admissible
example : (Nat → Nat) → Nat → Nat → Nat → Nat → Prop := Prefix

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 17 1) :
    carry q L = 0 ∧ Prefix q L 5 8 10 :=
  Direct196TenSeventeenOne.prefix_ten_seventeen_one_inverse q L ha hp

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10)
    (hc : carry q L = 0) :
    Prefix q L 2 14 4 :=
  Direct196TenSeventeenOne.prefix_five_eight_ten_nongrowth_inverse q L ha hp hc

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10)
    (hc : carry q L = 1) :
    4 ≤ L ∧ q 0 = 14 ∧
      ((q 1 = 3 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 12 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 7 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 16 ∧ carry q (L - 2) = 1)) :=
  Direct196TenSeventeenOne.prefix_five_eight_ten_overflow_inverse q L ha hp hc

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10) :
    (carry q L = 0 ∧ Prefix q L 2 14 4) ∨
    (carry q L = 1 ∧
      (Prefix q L 14 3 7 ∨ Prefix q L 14 3 16 ∨
       Prefix q L 14 12 7 ∨ Prefix q L 14 12 16)) :=
  Direct196TenSeventeenOne.prefix_five_eight_ten_inverse q L ha hp

#check @Direct196TenSeventeenOne.prefix_ten_seventeen_one_inverse
#check @Direct196TenSeventeenOne.prefix_five_eight_ten_nongrowth_inverse
#check @Direct196TenSeventeenOne.prefix_five_eight_ten_overflow_inverse
#check @Direct196TenSeventeenOne.prefix_five_eight_ten_inverse

#print axioms Direct196TenSeventeenOne.prefix_ten_seventeen_one_inverse
#print axioms Direct196TenSeventeenOne.prefix_five_eight_ten_nongrowth_inverse
#print axioms Direct196TenSeventeenOne.prefix_five_eight_ten_overflow_inverse
#print axioms Direct196TenSeventeenOne.prefix_five_eight_ten_inverse
