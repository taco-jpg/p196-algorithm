# Task42 — eight Lean-verified endpoints

Status: LEAN_VERIFIED_NATIVE_ACCEPTED. P196 remains UNDECIDED.

The actual run52305013482, job161761059917, compiled the52383-byte module, replayed the SAME5043904-byte object through the official checker, 和 checked all eight complete imported theorem types 和 standard axioms. The corrected caller produced150/0 transcript checks. The earlier caller-only metadata rejection is retained separately; it did not enter generic proof admission. Total acquisitions1, wrapper entries2, actual generic validation1.

For actual canonical width W>=5, [1,5,10] has fourth column<=16; [10,13,18], [10,4,9,0] 和 [10,4,18,0] are impossible. Actual[1,5,13,9] forces W>=9 和 the SAME growing predecessor[10,4,18,9]. The complete return frontier retains further actual nongrowing predecessors[5,2,9,4] 和 [2,11,9,1], all clocks, widths, canonical witnesses, full joins 和 carry vectors. These are necessary restrictions; no global original196 entry, unrestricted first-palindrome exclusion or P196 resolution follows by itself.

## Complete public statements

```lean
theorem admissible_one_five_ten_fourth_le_sixteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 10) :
    nextColumns p L 3 ≤ 16
```

```lean
theorem actual196_one_five_ten_fourth_le_sixteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 10) :
    columnSum d W 3 ≤ 16
```

```lean
theorem no_admissible_into_ten_thirteen_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 18) :
    False
```

```lean
theorem actual196_ten_thirteen_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 18) :
    False
```

```lean
theorem actual196_ten_four_nine_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 9) (h3 : columnSum d W 3 = 0) :
    False
```

```lean
theorem actual196_ten_four_eighteen_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 18) (h3 : columnSum d W 3 = 0) :
    False
```

```lean
theorem actual196_one_five_thirteen_nine_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 13) (h3 : columnSum d W 3 = 9) :
    9 ≤ W ∧ 0 < k ∧ (k-1) < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p (W-1) ∧
      Admissible (W-1) (columnSum p (W-1)) ∧
      carry (columnSum p (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum p (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
      [columnSum p (W-1) 0,columnSum p (W-1) 1,
       columnSum p (W-1) 2,columnSum p (W-1) 3] = [10,4,18,9] ∧
      [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
       carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
       carry (columnSum p (W-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
       carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
       carry (columnSum p (W-1)) ((W-1)-4)] = [1,0,1,1,1]
```

```lean
theorem actual196_one_five_thirteen_nine_return_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 13) (h3 : columnSum d W 3 = 9) :
    9 ≤ W ∧ 0 < k ∧ (k-1) < k ∧ ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p (W-1) ∧
      Admissible (W-1) (columnSum p (W-1)) ∧
      carry (columnSum p (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum p (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
      [columnSum p (W-1) 0,columnSum p (W-1) 1,
       columnSum p (W-1) 2,columnSum p (W-1) 3] = [10,4,18,9] ∧
      [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
       carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
       carry (columnSum p (W-1)) 4] = [0,1,0,1,1] ∧
      [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
       carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
       carry (columnSum p (W-1)) ((W-1)-4)] = [1,0,1,1,1] ∧
      ((k-1)-1) < (k-1) ∧ ∃ q : Nat → Nat,
        Canonical (orbit 196 ((k-1)-1)) q (W-1) ∧
        Admissible (W-1) (columnSum q (W-1)) ∧
        carry (columnSum q (W-1)) (W-1) = 0 ∧
        nextWidth (columnSum q (W-1)) (W-1) = (W-1) ∧
        (∀ i : Nat, i < (W-1) →
          nextColumns (columnSum q (W-1)) (W-1) i = columnSum p (W-1) i) ∧
        [columnSum q (W-1) 0,columnSum q (W-1) 1,
         columnSum q (W-1) 2,columnSum q (W-1) 3] = [5,2,9,4] ∧
        [carry (columnSum q (W-1)) 0,carry (columnSum q (W-1)) 1,
         carry (columnSum q (W-1)) 2,carry (columnSum q (W-1)) 3,
         carry (columnSum q (W-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum q (W-1)) (W-1),carry (columnSum q (W-1)) ((W-1)-1),
         carry (columnSum q (W-1)) ((W-1)-2),carry (columnSum q (W-1)) ((W-1)-3),
         carry (columnSum q (W-1)) ((W-1)-4)] = [0,0,0,0,1] ∧
        (0 < ((k-1)-1) ∧ (((k-1)-1)-1) < ((k-1)-1) ∧ ∃ r : Nat → Nat, ∃ s : Nat,
      s ≤ 1 ∧ Canonical (orbit 196 (((k-1)-1)-1)) r (W-1) ∧
      Admissible (W-1) (columnSum r (W-1)) ∧
      carry (columnSum r (W-1)) (W-1) = 0 ∧
      nextWidth (columnSum r (W-1)) (W-1) = (W-1) ∧
      (∀ i : Nat, i < (W-1) →
        nextColumns (columnSum r (W-1)) (W-1) i = columnSum q (W-1) i) ∧
      [columnSum r (W-1) 0,columnSum r (W-1) 1,columnSum r (W-1) 2,columnSum r (W-1) 3] =
        [2,11,4+5*s,2+7*0-s] ∧
      [carry (columnSum r (W-1)) 0,carry (columnSum r (W-1)) 1,carry (columnSum r (W-1)) 2,
       carry (columnSum r (W-1)) 3,carry (columnSum r (W-1)) 4] = [0,0,1,s,0] ∧
      [carry (columnSum r (W-1)) (W-1),carry (columnSum r (W-1)) ((W-1)-1),
       carry (columnSum r (W-1)) ((W-1)-2),carry (columnSum r (W-1)) ((W-1)-3),
       carry (columnSum r (W-1)) ((W-1)-4)] = [0,1,0,0,s] ∧
      ((s = 1 ∧
        [columnSum r (W-1) 0,columnSum r (W-1) 1,columnSum r (W-1) 2,columnSum r (W-1) 3] =
          [2,11,9,1+7*0]) ∨
       (s = 0 ∧ 0 = 1 ∧ ((((k-1)-1)-1)-1) < (((k-1)-1)-1) ∧ ∃ z : Nat → Nat,
        Canonical (orbit 196 ((((k-1)-1)-1)-1)) z (W-1) ∧
        Admissible (W-1) (columnSum z (W-1)) ∧
        carry (columnSum z (W-1)) (W-1) = 0 ∧
        nextWidth (columnSum z (W-1)) (W-1) = (W-1) ∧
        (∀ i : Nat, i < (W-1) →
          nextColumns (columnSum z (W-1)) (W-1) i = columnSum r (W-1) i) ∧
        [columnSum z (W-1) 0,columnSum z (W-1) 1,columnSum z (W-1) 2,columnSum z (W-1) 3] =
          [1,5,12,9] ∧
        [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,
         carry (columnSum z (W-1)) 3,carry (columnSum z (W-1)) 4] = [0,0,0,1,1] ∧
        [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),
         carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3),
         carry (columnSum z (W-1)) ((W-1)-4)] = [0,0,1,0,0])) ∧ s = 1)
```
