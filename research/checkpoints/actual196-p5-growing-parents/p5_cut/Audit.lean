import P5AfterFiveExclusion
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.P5AfterFiveExclusion
set_option autoImplicit false
set_option pp.funBinderTypes true

#check @numeric_after_three_no_seven_four_twelve
#check @numeric_after_four_no_q_target
#check @numeric_after_five_no_p5
#check @decimal196_after_five_no_p5
#print axioms numeric_after_three_no_seven_four_twelve
#print axioms numeric_after_four_no_q_target
#print axioms numeric_after_five_no_p5
#print axioms decimal196_after_five_no_p5

example (n t : Nat) (hn : 0<n) (ht : 3≤t) (r : Nat → Nat) (L : Nat)
    (hr : Canonical (orbit n t) r L) :
    ¬ (3≤L ∧ columnSum r L 0=7 ∧ columnSum r L 1=4 ∧ columnSum r L 2=12) :=
  numeric_after_three_no_seven_four_twelve n t hn ht r L hr

example (n t : Nat) (hn : 0<n) (ht : 4≤t) (q : Nat → Nat) (L : Nat)
    (hq : Canonical (orbit n t) q L) (hL : 5≤L) :
    ¬ (columnSum q L 0=14 ∧ columnSum q L 1=9 ∧ columnSum q L 2=5 ∧
      ((columnSum q L 3=4 ∧ (columnSum q L 4=9 ∨ columnSum q L 4=18)) ∨
       (columnSum q L 3=13 ∧ columnSum q L 4=18))) :=
  numeric_after_four_no_q_target n t hn ht q L hq hL

example (n t : Nat) (hn : 0<n) (ht : 5≤t) (p : Nat → Nat) (L z : Nat)
    (hp : Canonical (orbit n t) p L) (hL : 5≤L) (hz : z=13 ∨ z=14) :
    ¬ (columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :=
  numeric_after_five_no_p5 n t hn ht p L z hp hL hz

example (t : Nat) (ht : 5≤t) (p : Nat → Nat) (L z : Nat)
    (hp : Canonical (orbit 196 t) p L) (hL : 5≤L) (hz : z=13 ∨ z=14) :
    ¬ (columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :=
  decimal196_after_five_no_p5 t ht p L z hp hL hz
