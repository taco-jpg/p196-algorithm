import P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness
set_option autoImplicit false
set_option Elab.async false

example :
    Canonical 14260600000000000000000000069991 dA 32 ∧
    Canonical 34256600000000000000000000676232 dSAlt 32 :=
  new_canonical_rows

example :
    step 14260600000000000000000000069991 = 34256600000000000000000000676232 ∧
    step 34256600000000000000000000676232 = 57524200000000000000000001341475 :=
  new_numeric_steps

example :
    ∀ i, i < 32 → qSAlt i = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qS i :=
  same_entire_S_pair_word

example :
    (∀ i, i < 32 → nextColumns qA 32 i = qSAlt i) ∧
    (∀ i, i < 32 → nextColumns qSAlt 32 i = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qQ i) :=
  new_full_transition_maps

example :
    List.ofFn (fun i : Fin 32 => qA i.val) = [2, 13, 11, 15, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 15, 11, 13, 2] ∧
    List.ofFn (fun i : Fin 33 => carry qA i.val) = [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] ∧
    List.ofFn (fun i : Fin 32 => qSAlt i.val) = [5, 7, 4, 11, 13, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 11, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 33 => carry qSAlt i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] :=
  new_folded_rows_and_carries

example :
    carry qA 32 = 0 ∧ nextWidth qA 32 = 32 ∧
    carry qSAlt 32 = 0 ∧ nextWidth qSAlt 32 = 32 ∧
    qA 0 = 2 ∧ qA 1 = 13 ∧ qA 2 = 11 ∧ qA 3 = 15 ∧
    qA 4 = 6 ∧ qA 5 = 6 ∧ qA 6 = 0 ∧
    qSAlt 0 = 5 ∧ qSAlt 1 = 7 ∧ qSAlt 2 = 4 ∧
    carry qA 1 = 0 ∧ carry qA 2 = 1 ∧ carry qA 3 = 1 ∧
    carry qA 31 = 1 ∧ carry qA 30 = 1 ∧ carry qA 29 = 1 :=
  new_growth_and_ancestry_ports

example :
    (14260600000000000000000000069991 % 9 = 8 ∧ 14260600000000000000000000069991 % 11 = 0 ∧
     14260600000000000000000000069991 % 99 = 44 ∧ 107 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 107 + 7) ∧
    (34256600000000000000000000676232 % 9 = 7 ∧ 34256600000000000000000000676232 % 11 = 0 ∧
     34256600000000000000000000676232 % 99 = 88 ∧ 108 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 108 + 7) :=
  new_arithmetic_profile_107_108

example :
    14260600000000000000000000069991 % 9 = orbit 196 107 % 9 ∧
    14260600000000000000000000069991 % 99 = orbit 196 107 % 99 ∧
    34256600000000000000000000676232 % 9 = orbit 196 108 % 9 ∧
    34256600000000000000000000676232 % 99 = orbit 196 108 % 99 :=
  matching_new_phases_107_108

example :
    ∀ k : Nat, orbit 14260600000000000000000000069991 (k + 2) =
      orbit 57524200000000000000000001341475 k :=
  same_entire_future_from_Q

example :
    (∀ k, k ≤ 9 → ¬ Palindrome (orbit 14260600000000000000000000069991 k)) ∧
    Palindrome (orbit 14260600000000000000000000069991 10) :=
  first_palindrome_at_ten

example :
    ∀ k : Nat,
      14260600000000000000000000069991 ≠ orbit 196 k ∧
      34256600000000000000000000676232 ≠ orbit 196 k :=
  new_ancestors_outside_actual196

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_canonical_rows
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_numeric_steps
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.same_entire_S_pair_word
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_full_transition_maps
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_folded_rows_and_carries
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_growth_and_ancestry_ports
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_arithmetic_profile_107_108
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.matching_new_phases_107_108
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.same_entire_future_from_Q
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.first_palindrome_at_ten
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness.new_ancestors_outside_actual196
