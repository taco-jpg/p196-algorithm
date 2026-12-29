import P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness

set_option autoImplicit false
set_option Elab.async false

example :
    Canonical 1003069474 dS 10 ∧
    Canonical 5752672475 dQ 10 ∧
    Canonical 11495435050 dU 11 ∧
    Canonical 16548894461 dV 11 ∧
    Canonical 32998779022 dR 11 ∧
    Canonical 55096568945 dG 11 ∧
    Canonical 110083138000 dE 12 ∧
    Canonical 110914518011 dB 12 ∧
    Canonical 221729937022 dD 12 :=
  canonical_rows_1003069474

example :
    step 1003069474 = 5752672475 ∧
    step 5752672475 = 11495435050 ∧
    step 11495435050 = 16548894461 ∧
    step 16548894461 = 32998779022 ∧
    step 32998779022 = 55096568945 ∧
    step 55096568945 = 110083138000 ∧
    step 110083138000 = 110914518011 ∧
    step 110914518011 = 221729937022 :=
  steps_1003069474

example :
    List.ofFn (fun i : Fin 10 => qS i.val) = [5, 7, 4, 12, 6, 6, 12, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 11 => carry qS i.val) = [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 10 => qQ i.val) = [10, 14, 9, 4, 13, 13, 4, 9, 14, 10] ∧
    List.ofFn (fun i : Fin 11 => carry qQ i.val) = [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 11 => qU i.val) = [1, 6, 4, 14, 8, 8, 8, 14, 4, 6, 1] ∧
    List.ofFn (fun i : Fin 12 => carry qU i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qV i.val) = [2, 12, 9, 8, 17, 16, 17, 8, 9, 12, 2] ∧
    List.ofFn (fun i : Fin 12 => carry qV i.val) = [0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0] ∧
    List.ofFn (fun i : Fin 11 => qR i.val) = [5, 4, 9, 18, 15, 14, 15, 18, 9, 4, 5] ∧
    List.ofFn (fun i : Fin 12 => carry qR i.val) = [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qG i.val) = [10, 9, 9, 17, 12, 10, 12, 17, 9, 9, 10] ∧
    List.ofFn (fun i : Fin 12 => carry qG i.val) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    List.ofFn (fun i : Fin 12 => qE i.val) = [1, 1, 0, 8, 11, 4, 4, 11, 8, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 13 => carry qE i.val) = [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 12 => qB i.val) = [2, 2, 0, 17, 2, 9, 9, 2, 17, 0, 2, 2] ∧
    List.ofFn (fun i : Fin 13 => carry qB i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 12 => qD i.val) = [4, 4, 1, 14, 5, 18, 18, 5, 14, 1, 4, 4] ∧
    List.ofFn (fun i : Fin 13 => carry qD i.val) = [0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0] :=
  folded_rows_and_carries_1003069474

example :
    (∀ i, i < 10 → nextColumns qS 10 i = qQ i) ∧
    (∀ i, i < 11 → nextColumns qQ 10 i = qU i) ∧
    (∀ i, i < 11 → nextColumns qU 11 i = qV i) ∧
    (∀ i, i < 11 → nextColumns qV 11 i = qR i) ∧
    (∀ i, i < 11 → nextColumns qR 11 i = qG i) ∧
    (∀ i, i < 12 → nextColumns qG 11 i = qE i) ∧
    (∀ i, i < 12 → nextColumns qE 12 i = qB i) ∧
    (∀ i, i < 12 → nextColumns qB 12 i = qD i) :=
  transition_maps_1003069474

example :
    (carry qS 10 = 0 ∧ nextWidth qS 10 = 10) ∧
    (carry qQ 10 = 1 ∧ nextWidth qQ 10 = 11) ∧
    (carry qU 11 = 0 ∧ nextWidth qU 11 = 11) ∧
    (carry qV 11 = 0 ∧ nextWidth qV 11 = 11) ∧
    (carry qR 11 = 0 ∧ nextWidth qR 11 = 11) ∧
    (carry qG 11 = 1 ∧ nextWidth qG 11 = 12) ∧
    (carry qE 12 = 0 ∧ nextWidth qE 12 = 12) ∧
    (carry qB 12 = 0 ∧ nextWidth qB 12 = 12) ∧
    (carry qD 12 = 0 ∧ nextWidth qD 12 = 12) :=
  growth_bits_1003069474

example :
    qS 0 = 5 ∧ qS 1 = 7 ∧ qS 2 = 4 ∧
    qQ 0 = 10 ∧ qQ 1 = 14 ∧ qQ 2 = 9 ∧
    qU 0 = 1 ∧ qU 1 = 6 ∧ qU 2 = 4 ∧ qU 3 = 14 ∧ 9 ≤ qU 3 ∧
    qV 0 = 2 ∧ qV 1 = 12 ∧ qV 2 = 9 ∧
    qR 0 = 5 ∧ qR 1 = 4 ∧ qR 2 = 9 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧ qG 3 = 17 ∧
    carry qS 7 = 1 ∧ carry qQ 7 = 0 ∧
    carry qU 8 = 1 ∧ carry qV 8 = 0 ∧ carry qR 8 = 1 ∧
    carry qG 8 = 1 ∧ carry qG 9 = 1 ∧ carry qG 10 = 1 ∧
    qE 0 = 1 ∧ qE 1 = 1 ∧ qE 2 = 0 ∧
    qB 0 = 2 ∧ qB 1 = 2 ∧ qB 2 = 0 ∧
    qD 0 = 4 ∧ qD 1 = 4 ∧ qD 2 = 1 ∧ qD 2 ≤ 9 :=
  local_and_terminal_ports_1003069474

example :
    (1003069474 % 9 = 7 ∧ 1003069474 % 11 = 0 ∧
     18 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 18 + 7) ∧
    (5752672475 % 9 = 5 ∧ 5752672475 % 11 = 0 ∧
     19 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 19 + 7) ∧
    (11495435050 % 9 = 1 ∧ 11495435050 % 11 = 0 ∧
     20 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 20 + 7) ∧
    (16548894461 % 9 = 2 ∧ 16548894461 % 11 = 0 ∧
     21 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 21 + 7) ∧
    (32998779022 % 9 = 4 ∧ 32998779022 % 11 = 0 ∧
     22 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 22 + 7) ∧
    (55096568945 % 9 = 8 ∧ 55096568945 % 11 = 0 ∧
     23 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 23 + 7) ∧
    (110083138000 % 9 = 7 ∧ 110083138000 % 11 = 0 ∧
     24 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 24 + 7) ∧
    (110914518011 % 9 = 5 ∧ 110914518011 % 11 = 0 ∧
     25 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 25 + 7) ∧
    (221729937022 % 9 = 1 ∧ 221729937022 % 11 = 0 ∧
     26 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 26 + 7) :=
  arithmetic_profile_1003069474

example :
    ((iterPairs qU 11 3).1 = 11 ∧
     (∀ i, i < 11 → (iterPairs qU 11 3).2 i = qG i)) ∧
    ((iterPairs qG 11 2).1 = 12 ∧
     (∀ i, i < 12 → (iterPairs qG 11 2).2 i = qB i)) ∧
    ((iterPairs qG 11 3).1 = 12 ∧
     (∀ i, i < 12 → (iterPairs qG 11 3).2 i = qD i)) :=
  complete_iterate_maps_1003069474

example :
    Admissible 11 qG ∧ 3 ≤ 11 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧
    carry qG 11 = 1 ∧
    carry (nextColumns qG 11) 12 = 0 ∧
    carry (nextColumns (nextColumns qG 11) 12) 12 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 11) 12) 12 2 = 1 ∧
    nextColumns (nextColumns (nextColumns qG 11) 12) 12 2 ≤ 9 :=
  raw_terminal100_conditions_1003069474

example :
    ∀ s, 0 < s → s ≤ 3 → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 55096568945 s) f K →
      carry (columnSum f K) K = 0 :=
  literal_later_nongrowth_1003069474

example :
    1003069474 % 9 = orbit 196 18 % 9 ∧
    5752672475 % 9 = orbit 196 19 % 9 ∧
    11495435050 % 9 = orbit 196 20 % 9 ∧
    16548894461 % 9 = orbit 196 21 % 9 ∧
    32998779022 % 9 = orbit 196 22 % 9 ∧
    55096568945 % 9 = orbit 196 23 % 9 ∧
    110083138000 % 9 = orbit 196 24 % 9 ∧
    110914518011 % 9 = orbit 196 25 % 9 ∧
    221729937022 % 9 = orbit 196 26 % 9 :=
  matching_mod9_ages18_26_1003069474

example :
    ∀ k, k ≤ 8 → ¬ Palindrome (orbit 1003069474 k) :=
  no_palindrome_through_eight_1003069474

example :
    step 109924342000 = 110167771901 ∧
    step 110167771901 = 219345532912 ∧
    carry (columnSum (digitsOf 109924342000) 12) 12 = 0 ∧
    carry (columnSum (digitsOf 110167771901) 12) 12 = 0 ∧
    columnSum (digitsOf 219345532912) 12 2 = 18 ∧
    ¬ columnSum (digitsOf 219345532912) 12 2 ≤ 9 :=
  old_seed_terminal_obstruction

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.canonical_rows_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.steps_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.folded_rows_and_carries_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.transition_maps_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.growth_bits_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.local_and_terminal_ports_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.arithmetic_profile_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.complete_iterate_maps_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.raw_terminal100_conditions_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.literal_later_nongrowth_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.matching_mod9_ages18_26_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.no_palindrome_through_eight_1003069474
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness.old_seed_terminal_obstruction
