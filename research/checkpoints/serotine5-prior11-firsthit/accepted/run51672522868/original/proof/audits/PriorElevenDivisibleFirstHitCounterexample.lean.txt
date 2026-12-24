import P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample.counterexample :
    0 < 99582717599000099582717599 ∧
    11 ∣ 99582717599000099582717599 ∧
    99582717599000099582717599 % 11 = 0 ∧
    (∀ (j : Nat), j ≤ 6 →
      DecimalDigits.Canonical (Lychrel196.orbit 99582717599000099582717599 j) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599000099582717599 j)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j) + 15)) ∧
    (∀ (j : Nat), j < 6 →
      DecimalDigits.carry (DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599000099582717599 j)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j) + 15))
        (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + j) + 15) = (if j < 3 then 1 else 0)) ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599000099582717599 0)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 0) + 15) 0 = 18 ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599000099582717599 0)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 0) + 15) 1 = 18 ∧
    DecimalDigits.columnSum (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.digit (Lychrel196.orbit 99582717599000099582717599 3)) (P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl.traceWidth (2 + 3) + 15) 1 = 9 ∧
    Lychrel196.Palindrome (Lychrel196.orbit 99582717599000099582717599 6) ∧
    (∀ (j : Nat), j < 6 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 99582717599000099582717599 j)) ∧
    (∀ (j : Nat), j ≤ 6 →
      (Lychrel196.orbit 99582717599000099582717599 j) % 9 =
        (match j with
         | 0 => 7
         | 1 => 5
         | 2 => 1
         | 3 => 2
         | 4 => 4
         | 5 => 8
         | _ => 7) ∧
      (Lychrel196.orbit 99582717599000099582717599 j) % 9 ≠ 0))

#check (P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample.not_eleven_divisible_universal_pullback :
    ¬ (∀ (n : Nat) (d : Nat → Nat → Nat) (L : Nat → Nat),
      0 < n →
      11 ∣ n →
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

#print axioms P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample.counterexample
#print axioms P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample.not_eleven_divisible_universal_pullback
