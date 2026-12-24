import P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.trace :
  ∀ (j : Nat) (_hj : j ≤ 8), orbit seed j = traceValue j)

#check (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.canonical_clock :
  (∀ j, j ≤ 8 →
    Canonical (orbit seed j) (digit (orbit seed j)) (traceWidth j)) ∧
  (∀ j, j < 8 →
    carry (columnSum (digit (orbit seed j)) (traceWidth j))
      (traceWidth j) = traceCarry j))

#check (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.first_hit :
  Palindrome (orbit seed 8) ∧
    ∀ j, j < 8 → ¬ Palindrome (orbit seed j))

#check (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.late_prefix_and_postgrowth_word :
  Canonical (orbit seed 4) (digit (orbit seed 4)) 13 ∧
  columnSum (digit (orbit seed 4)) 13 0 = 10 ∧
  columnSum (digit (orbit seed 4)) 13 1 = 8 ∧
  columnSum (digit (orbit seed 4)) 13 2 = 10 ∧
  (List.range 14).map (fun i => columnSum (digit (orbit seed 5)) 14 i) =
    postWord ∧
  orbit seed 4 % 9 = 5 ∧
  (∀ j, j ≤ 8 → orbit seed j % 3 ≠ 0 ∧ orbit seed j % 9 ≠ 0))

#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.trace
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.canonical_clock
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.first_hit
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.late_prefix_and_postgrowth_word
