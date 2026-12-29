import P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation
open Lychrel196
open P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation
set_option autoImplicit false
set_option Elab.async false

example : orbit 196 108 = 72330202862429975735485955958452668991327820213217 :=
  actual196_age108_value

example :
    ∀ k : Nat,
      10024700000000000000000000599474 ≠ orbit 196 k ∧
      57524200000000000000000001341475 ≠ orbit 196 k ∧
      114938510000000000000000001584050 ≠ orbit 196 k ∧
      165423610000000000000000017423461 ≠ orbit 196 k ∧
      329748320000000000000000033748022 ≠ orbit 196 k ∧
      550595650000000000000000057595945 ≠ orbit 196 k ∧
      1100191400000000000000000114191000 ≠ orbit 196 k ∧
      1102105510000000000000000156101011 ≠ orbit 196 k ∧
      2203122020000000000000000311113022 ≠ orbit 196 k ∧
      4406233150000000000000000513326044 ≠ orbit 196 k :=
  all_ten_fixture_rows_outside_actual196

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation.actual196_age108_value
#print axioms P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation.all_ten_fixture_rows_outside_actual196
