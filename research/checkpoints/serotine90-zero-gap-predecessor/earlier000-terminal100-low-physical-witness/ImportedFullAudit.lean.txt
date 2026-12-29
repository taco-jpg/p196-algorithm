import P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness

set_option autoImplicit false
set_option Elab.async false

example :
    Canonical 10024700000000000000000000599474 dS 32 ∧
    Canonical 57524200000000000000000001341475 dQ 32 ∧
    Canonical 114938510000000000000000001584050 dU 33 ∧
    Canonical 165423610000000000000000017423461 dV 33 ∧
    Canonical 329748320000000000000000033748022 dR 33 ∧
    Canonical 550595650000000000000000057595945 dG 33 ∧
    Canonical 1100191400000000000000000114191000 dE 34 ∧
    Canonical 1102105510000000000000000156101011 dB 34 ∧
    Canonical 2203122020000000000000000311113022 dD 34 ∧
    Canonical 4406233150000000000000000513326044 dP 34 :=
  canonical_rows

example :
    step 10024700000000000000000000599474 = 57524200000000000000000001341475 ∧
    step 57524200000000000000000001341475 = 114938510000000000000000001584050 ∧
    step 114938510000000000000000001584050 = 165423610000000000000000017423461 ∧
    step 165423610000000000000000017423461 = 329748320000000000000000033748022 ∧
    step 329748320000000000000000033748022 = 550595650000000000000000057595945 ∧
    step 550595650000000000000000057595945 = 1100191400000000000000000114191000 ∧
    step 1100191400000000000000000114191000 = 1102105510000000000000000156101011 ∧
    step 1102105510000000000000000156101011 = 2203122020000000000000000311113022 ∧
    step 2203122020000000000000000311113022 = 4406233150000000000000000513326044 :=
  numeric_steps

example :
    List.ofFn (fun i : Fin 32 => qS i.val) = [5, 7, 4, 11, 13, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 11, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 33 => carry qS i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 32 => qQ i.val) = [10, 14, 9, 3, 8, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 3, 9, 14, 10] ∧
    List.ofFn (fun i : Fin 33 => carry qQ i.val) = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 33 => qU i.val) = [1, 6, 4, 13, 11, 13, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 13, 11, 13, 4, 6, 1] ∧
    List.ofFn (fun i : Fin 34 => carry qU i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 33 => qV i.val) = [2, 12, 9, 7, 4, 7, 13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 13, 7, 4, 7, 9, 12, 2] ∧
    List.ofFn (fun i : Fin 34 => carry qV i.val) = [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0] ∧
    List.ofFn (fun i : Fin 33 => qR i.val) = [5, 4, 9, 15, 8, 15, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 15, 8, 15, 9, 4, 5] ∧
    List.ofFn (fun i : Fin 34 => carry qR i.val) = [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0] ∧
    List.ofFn (fun i : Fin 33 => qG i.val) = [10, 9, 9, 10, 18, 10, 13, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 13, 10, 18, 10, 9, 9, 10] ∧
    List.ofFn (fun i : Fin 34 => carry qG i.val) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    List.ofFn (fun i : Fin 34 => qE i.val) = [1, 1, 0, 1, 10, 10, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 5, 10, 10, 1, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 35 => carry qE i.val) = [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qB i.val) = [2, 2, 0, 3, 1, 1, 11, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 11, 1, 1, 3, 0, 2, 2] ∧
    List.ofFn (fun i : Fin 35 => carry qB i.val) = [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qD i.val) = [4, 4, 0, 6, 2, 3, 3, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 3, 3, 2, 6, 0, 4, 4] ∧
    List.ofFn (fun i : Fin 35 => carry qD i.val) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qP i.val) = [8, 8, 0, 12, 4, 6, 6, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 2, 6, 6, 4, 12, 0, 8, 8] ∧
    List.ofFn (fun i : Fin 35 => carry qP i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] :=
  folded_rows_and_carries

example :
    (∀ i, i < 32 → nextColumns qS 32 i = qQ i) ∧
    (∀ i, i < 33 → nextColumns qQ 32 i = qU i) ∧
    (∀ i, i < 33 → nextColumns qU 33 i = qV i) ∧
    (∀ i, i < 33 → nextColumns qV 33 i = qR i) ∧
    (∀ i, i < 33 → nextColumns qR 33 i = qG i) ∧
    (∀ i, i < 34 → nextColumns qG 33 i = qE i) ∧
    (∀ i, i < 34 → nextColumns qE 34 i = qB i) ∧
    (∀ i, i < 34 → nextColumns qB 34 i = qD i) ∧
    (∀ i, i < 34 → nextColumns qD 34 i = qP i) :=
  complete_transition_maps

example :
    (carry qS 32 = 0 ∧ nextWidth qS 32 = 32) ∧
    (carry qQ 32 = 1 ∧ nextWidth qQ 32 = 33) ∧
    (carry qU 33 = 0 ∧ nextWidth qU 33 = 33) ∧
    (carry qV 33 = 0 ∧ nextWidth qV 33 = 33) ∧
    (carry qR 33 = 0 ∧ nextWidth qR 33 = 33) ∧
    (carry qG 33 = 1 ∧ nextWidth qG 33 = 34) ∧
    (carry qE 34 = 0 ∧ nextWidth qE 34 = 34) ∧
    (carry qB 34 = 0 ∧ nextWidth qB 34 = 34) ∧
    (carry qD 34 = 0 ∧ nextWidth qD 34 = 34) ∧
    (carry qP 34 = 0 ∧ nextWidth qP 34 = 34) :=
  growth_bits

example :
    qS 0 = 5 ∧ qS 1 = 7 ∧ qS 2 = 4 ∧
    qQ 0 = 10 ∧ qQ 1 = 14 ∧ qQ 2 = 9 ∧
    qU 0 = 1 ∧ qU 1 = 6 ∧ qU 2 = 4 ∧ qU 3 = 13 ∧ 9 ≤ qU 3 ∧
    qV 0 = 2 ∧ qV 1 = 12 ∧ qV 2 = 9 ∧
    qR 0 = 5 ∧ qR 1 = 4 ∧ qR 2 = 9 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧ qG 3 = 10 ∧
    carry qS 29 = 1 ∧ carry qQ 29 = 0 ∧
    carry qU 30 = 1 ∧ carry qV 30 = 0 ∧ carry qR 30 = 1 ∧
    carry qG 30 = 1 ∧ carry qG 31 = 1 ∧ carry qG 32 = 1 ∧
    qE 0 = 1 ∧ qE 1 = 1 ∧ qE 2 = 0 ∧
    qB 0 = 2 ∧ qB 1 = 2 ∧ qB 2 = 0 ∧
    qD 0 = 4 ∧ qD 1 = 4 ∧ qD 2 = 0 ∧ qD 2 ≤ 9 :=
  local000_and_terminal_ports

example :
    (10024700000000000000000000599474 % 9 = 7 ∧ 10024700000000000000000000599474 % 11 = 0 ∧
     10024700000000000000000000599474 % 99 = 88 ∧
     108 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 108 + 7) ∧
    (57524200000000000000000001341475 % 9 = 5 ∧ 57524200000000000000000001341475 % 11 = 0 ∧
     57524200000000000000000001341475 % 99 = 77 ∧
     109 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 109 + 7) ∧
    (114938510000000000000000001584050 % 9 = 1 ∧ 114938510000000000000000001584050 % 11 = 0 ∧
     114938510000000000000000001584050 % 99 = 55 ∧
     110 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 110 + 7) ∧
    (165423610000000000000000017423461 % 9 = 2 ∧ 165423610000000000000000017423461 % 11 = 0 ∧
     165423610000000000000000017423461 % 99 = 11 ∧
     111 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 111 + 7) ∧
    (329748320000000000000000033748022 % 9 = 4 ∧ 329748320000000000000000033748022 % 11 = 0 ∧
     329748320000000000000000033748022 % 99 = 22 ∧
     112 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 112 + 7) ∧
    (550595650000000000000000057595945 % 9 = 8 ∧ 550595650000000000000000057595945 % 11 = 0 ∧
     550595650000000000000000057595945 % 99 = 44 ∧
     113 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 113 + 7) ∧
    (1100191400000000000000000114191000 % 9 = 7 ∧ 1100191400000000000000000114191000 % 11 = 0 ∧
     1100191400000000000000000114191000 % 99 = 88 ∧
     114 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 114 + 7) ∧
    (1102105510000000000000000156101011 % 9 = 5 ∧ 1102105510000000000000000156101011 % 11 = 0 ∧
     1102105510000000000000000156101011 % 99 = 77 ∧
     115 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 115 + 7) ∧
    (2203122020000000000000000311113022 % 9 = 1 ∧ 2203122020000000000000000311113022 % 11 = 0 ∧
     2203122020000000000000000311113022 % 99 = 55 ∧
     116 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 116 + 7) ∧
    (4406233150000000000000000513326044 % 9 = 2 ∧ 4406233150000000000000000513326044 % 11 = 0 ∧
     4406233150000000000000000513326044 % 99 = 11 ∧
     117 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 117 + 7) :=
  arithmetic_profile_ages108_117

example :
    ((iterPairs qU 33 3).1 = 33 ∧
     (∀ i, i < 33 → (iterPairs qU 33 3).2 i = qG i)) ∧
    ((iterPairs qG 33 2).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qG 33 2).2 i = qB i)) ∧
    ((iterPairs qG 33 3).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qG 33 3).2 i = qD i)) ∧
    ((iterPairs qS 32 8).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qS 32 8).2 i = qD i)) ∧
    ((iterPairs qS 32 9).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qS 32 9).2 i = qP i)) :=
  complete_iterate_maps

example :
    Admissible 33 qG ∧ 3 ≤ 33 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧
    carry qG 33 = 1 ∧
    carry (nextColumns qG 33) 34 = 0 ∧
    carry (nextColumns (nextColumns qG 33) 34) 34 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 ≤ 9 :=
  raw_terminal100_conditions

example :
    (∀ i, i < 34 → qD i ≤ 6) ∧
    (∀ i, i < 34 → qD i ≤ 9) ∧
    BadWord 34 qD ∧
    (∀ i, i < 34 → (iterPairs qG 33 3).2 i ≤ 9) :=
  all_terminal_columns_low

example :
    ∀ s, 0 < s → s ≤ 3 → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 550595650000000000000000057595945 s) f K →
      carry (columnSum f K) K = 0 :=
  literal_later_nongrowth

example :
    10024700000000000000000000599474 % 9 = orbit 196 108 % 9 ∧
    57524200000000000000000001341475 % 9 = orbit 196 109 % 9 ∧
    114938510000000000000000001584050 % 9 = orbit 196 110 % 9 ∧
    165423610000000000000000017423461 % 9 = orbit 196 111 % 9 ∧
    329748320000000000000000033748022 % 9 = orbit 196 112 % 9 ∧
    550595650000000000000000057595945 % 9 = orbit 196 113 % 9 ∧
    1100191400000000000000000114191000 % 9 = orbit 196 114 % 9 ∧
    1102105510000000000000000156101011 % 9 = orbit 196 115 % 9 ∧
    2203122020000000000000000311113022 % 9 = orbit 196 116 % 9 ∧
    4406233150000000000000000513326044 % 9 = orbit 196 117 % 9 :=
  matching_mod9_ages108_117

example :
    10024700000000000000000000599474 % 99 = orbit 196 108 % 99 ∧
    57524200000000000000000001341475 % 99 = orbit 196 109 % 99 ∧
    114938510000000000000000001584050 % 99 = orbit 196 110 % 99 ∧
    165423610000000000000000017423461 % 99 = orbit 196 111 % 99 ∧
    329748320000000000000000033748022 % 99 = orbit 196 112 % 99 ∧
    550595650000000000000000057595945 % 99 = orbit 196 113 % 99 ∧
    1100191400000000000000000114191000 % 99 = orbit 196 114 % 99 ∧
    1102105510000000000000000156101011 % 99 = orbit 196 115 % 99 ∧
    2203122020000000000000000311113022 % 99 = orbit 196 116 % 99 ∧
    4406233150000000000000000513326044 % 99 = orbit 196 117 % 99 :=
  matching_mod99_ages108_117

example :
    (∀ k, k ≤ 8 → ¬ Palindrome (orbit 10024700000000000000000000599474 k)) ∧
    Palindrome (orbit 10024700000000000000000000599474 9) ∧
    orbit 10024700000000000000000000599474 8 = 2203122020000000000000000311113022 ∧
    orbit 10024700000000000000000000599474 9 = 4406233150000000000000000513326044 :=
  first_palindrome_at_nine

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.canonical_rows
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.numeric_steps
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.folded_rows_and_carries
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.complete_transition_maps
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.growth_bits
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.local000_and_terminal_ports
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.arithmetic_profile_ages108_117
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.complete_iterate_maps
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.raw_terminal100_conditions
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.all_terminal_columns_low
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.literal_later_nongrowth
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.matching_mod9_ages108_117
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.matching_mod99_ages108_117
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.first_palindrome_at_nine
