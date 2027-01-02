import P196.Research.Root95HundredFirstHitControls

open Lychrel196
open P196.Research.Root95HundredFirstHitControls

example :
    (List.range 5).map (orbit 174) = [174,645,1191,3102,5115] :=
  trace_174
example :
    (List.range 5).map (orbit 175) = [175,746,1393,5324,9559] :=
  trace_175
example  :
    (List.range 6).map (orbit 1793) =
      [1793,5764,10439,103840,152141,293392] ∧
    (∀ j : Nat, j < 5 → ¬ Palindrome (orbit 1793 j)) ∧
    Palindrome (orbit 1793 5) ∧
    1793 % 3 = 2 ∧ 1793 % 11 = 0 ∧
    orbit 1793 2 % 9 = orbit 196 5 % 9 ∧
    orbit 1793 2 % 11 = 0 ∧
    (10^4 ≤ orbit 1793 2 ∧ orbit 1793 2 < 10^5) ∧
    (10^5 ≤ orbit 1793 3 ∧ orbit 1793 3 < 10^6) ∧
    (10^5 ≤ orbit 1793 4 ∧ orbit 1793 4 < 10^6) ∧
    (10^5 ≤ orbit 1793 5 ∧ orbit 1793 5 < 10^6) :=
  unit_eleven_first_hit_hundred_control

#check trace_174
#check trace_175
#check unit_eleven_first_hit_hundred_control
#print axioms trace_174
#print axioms trace_175
#print axioms unit_eleven_first_hit_hundred_control
