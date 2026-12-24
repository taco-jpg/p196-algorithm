import P196.Actual196NongrowthAdjacency.PriorElevenFirstHitCounterexample

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.PriorElevenFirstHitCounterexample.counterexample :
    0 < 99582717599 ∧
    99582717599 % 11 = 2 ∧
    (∀ (j : Nat), j ≤ 6 →
      DecimalDigits.Canonical (Lychrel196.orbit 99582717599 j) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599 j)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j))) ∧
    (∀ (j : Nat), j < 6 →
      DecimalDigits.carry (DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599 j)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j)))
        (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j)) = (if j < 3 then 1 else 0)) ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599 0)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 0)) 0 = 18 ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599 0)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 0)) 1 = 18 ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599 3)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 3)) 1 = 9 ∧
    Lychrel196.Palindrome (Lychrel196.orbit 99582717599 6) ∧
    (∀ (j : Nat), j < 6 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 99582717599 j)))

#check (P196.Actual196NongrowthAdjacency.PriorElevenFirstHitCounterexample.not_universal_pullback :
    ¬ (∀ (n : Nat) (d : Nat → Nat → Nat) (L : Nat → Nat),
      0 < n →
      (∀ (j : Nat), j ≤ 6 →
        DecimalDigits.Canonical (Lychrel196.orbit n j) (d j) (L j)) →
      (∀ (j : Nat), j < 6 →
        DecimalDigits.carry (DecimalDigits.columnSum (d j) (L j)) (L j) =
          (if j < 3 then 1 else 0)) →
      DecimalDigits.columnSum (d 0) (L 0) 0 = 18 →
      DecimalDigits.columnSum (d 0) (L 0) 1 = 18 →
      DecimalDigits.columnSum (d 3) (L 3) 1 = 9 →
      Lychrel196.Palindrome (Lychrel196.orbit n 6) →
      ∃ (j : Nat), j < 6 ∧ Lychrel196.Palindrome (Lychrel196.orbit n j)))

#print axioms P196.Actual196NongrowthAdjacency.PriorElevenFirstHitCounterexample.counterexample
#print axioms P196.Actual196NongrowthAdjacency.PriorElevenFirstHitCounterexample.not_universal_pullback
