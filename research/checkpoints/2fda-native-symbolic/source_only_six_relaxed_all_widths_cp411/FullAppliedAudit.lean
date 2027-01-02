import P196.Actual196SixRelaxedAllWidths
open Actual196SixRelaxedAllWidths
set_option autoImplicit false

example : advance 161 29 = some 17 ∧ advance 17 29 = some 17 :=
  explicit_repeatable_edge

example :
    oddClose 161 10 = true ∧ evenClose 161 10 1 = true ∧
    oddClose 17 10 = true ∧ evenClose 17 10 1 = true :=
  both_centers_at_entry_and_loop

example (n : Nat) : repeatAdvance 161 29 (n+1) = some 17 :=
  positive_depth n

example (n : Nat) :
    ∃ s, repeatAdvance 161 29 n = some s ∧
      oddClose s 10 = true ∧ evenClose s 10 1 = true :=
  local_all_depths n

example (L : Nat) (hL : 51 ≤ L) :
    ∃ n s, repeatAdvance 161 29 n = some s ∧
      ((L = 51+2*n ∧ oddClose s 10 = true) ∨
       (L = 52+2*n ∧ evenClose s 10 1 = true)) :=
  local_all_widths L hL

#print axioms explicit_repeatable_edge
#print axioms both_centers_at_entry_and_loop
#print axioms positive_depth
#print axioms local_all_depths
#print axioms local_all_widths
