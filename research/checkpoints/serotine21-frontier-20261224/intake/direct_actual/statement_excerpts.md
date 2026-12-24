# Exact statement excerpts

These are source excerpts, with proof bodies omitted. Pending-source excerpts are not accepted theorem claims. Source URLs 和 exact hashes appear in provenance.json.

## base_constraints

Namespace: `Direct196Nongrowth.TripleProductConstraints`. Source: https://github.com/taco-jpg/p196-algorithm/blob/43a57dce326e4b088564bf00740f4cee1aa8398e/lean/P196/Direct196Nongrowth/TripleProductConstraints.lean

```lean
theorem no_six_six (p q r : ProductState)
    (hp : edgeB (6 : Symbol) p q = true)
    (hq : edgeB (6 : Symbol) q r = true) : False
```

```lean
theorem no_eighteen_eighteen (p q r : ProductState)
    (hp : edgeB (18 : Symbol) p q = true)
    (hq : edgeB (18 : Symbol) q r = true) : False
```

## base_profiles

Namespace: `Direct196Nongrowth.TripleProductProfiles`. Source: https://github.com/taco-jpg/p196-algorithm/blob/43a57dce326e4b088564bf00740f4cee1aa8398e/lean/P196/Direct196Nongrowth/TripleProductProfiles.lean

```lean
theorem actual196_four_nongrowth_product_path (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    ∃ s : Nat → ProductState, s 0 = 0 ∧ s L = 0 ∧
      ∀ (i : Nat) (hi : i < L),
        edgeB ⟨columnSum d L i,
          by have h := columnSum_bounded d L hcan.2.1 i hi; omega⟩
          (s i) (s (i + 1)) = true
```

```lean
theorem actual196_four_nongrowth_second_small (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (hL : 1 < L) (houter : columnSum d L 0 = 1) : columnSum d L 1 ≤ 3
```

```lean
theorem actual196_four_nongrowth_adjacent_exclusions
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (i : Nat) (hi : i + 1 < L) :
    ¬ (columnSum d L i = 6 ∧ columnSum d L (i + 1) = 6) ∧
      ¬ (columnSum d L i = 18 ∧ columnSum d L (i + 1) = 18)
```

## A_sharp

Namespace: `Direct196Overflow.FirstHitSharpFrontier`. Source: https://github.com/taco-jpg/p196-algorithm/blob/e794929d6bfd425df30c48d9747e5775ff7c562d/lean/P196/Direct196Overflow/FirstHitSharpFrontier.lean

```lean
theorem actual_first_hit_overflow_sharp_frontier (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            ((wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)
```

## A_alltimes

Namespace: `Direct196Overflow.FirstHitSharpAllTimes`. Source: https://github.com/taco-jpg/p196-algorithm/blob/e794929d6bfd425df30c48d9747e5775ff7c562d/lean/P196/Direct196Overflow/FirstHitSharpAllTimes.lean

```lean
theorem actual_first_hit_overflow_sharp_frontier (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            ((wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)
```

## B_source

Namespace: `P196Research13.BNonfullMinimumWidth`. Source: https://github.com/taco-jpg/p196-algorithm/blob/0c069159b3f999de4248f81c6a87fbb25b277167/research/checkpoints/serotine13-nonfull-b-20261224/minimum_width_verified/BNonfullMinimumWidth.lean.txt

```lean
theorem actual_minimum_width_impossible (t m b : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 8))
    (hb : b = 0 ∨ b = 11)
    (hp : wordPrefix (columnSum d (2 * m + 8)) (m + 4) = ZeroGapB.target m b) :
    False
```

```lean
theorem actual_nonfull_width_strict (t L m b : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hwidth : 2 * m + 8 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    2 * m + 8 < L
```

```lean
theorem actual_first_hit_overflow_stricter_coverage (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
         (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 9 ≤ L)
```

## core3_source

Namespace: `P196.Actual196NongrowthAdjacency.Incoming1000CoreThree`. Source: https://github.com/taco-jpg/p196-algorithm/blob/787bdeb2bec6ebb1cf80d58253345f8908d38a00/research/checkpoints/serotine18-incoming1000-core-three-20261224/sources/Incoming1000CoreThree.lean.txt

```lean
theorem actual1961000_core_three (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9) :
    k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14
```

```lean
theorem actual1961000_bad_core_three_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hbad : ¬ (k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14)) :
    ¬ Palindrome (orbit 196 (t+4))
```

```lean
def CoreTriple (q : Nat → Nat) (k a b : Nat) : Prop :=
  q (k+1) = a ∧ q (k+2) = b ∧ q (k+3) = a
```

## core3phase_source

Namespace: `P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase`. Source: https://github.com/taco-jpg/p196-algorithm/blob/81d2f95f05d535d73a9cae55f830c15442207b2b/research/checkpoints/serotine18-incoming1000-core-three-20261224/sources/Incoming1000CoreThreePhase.lean.txt

```lean
theorem actual1961000_core_three_phase (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9) :
    t%6 = 0
```

```lean
theorem actual1961000_wrong_core_three_phase_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hphase : t%6 ≠ 0) : ¬ Palindrome (orbit 196 (t+4))
```
