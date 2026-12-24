# Exact accepted public specifications

## BTwelfthCanonicalResidue

```lean
theorem odd_paired_value_mod_eleven (d : Nat → Nat) (h : Nat) :
    value d (2 * h + 1) % 11 =
      (value (columnSum d (2 * h + 1)) h + d h * 10 ^ h) % 11
theorem half_residue_value_mod_eleven (q : Nat → Nat) (h : Nat) :
    (halfResidue (wordPrefix q h) * 10 ^ h) % 11 = value q h % 11
theorem canonical_odd_zero_iff (n h : Nat) (d : Nat → Nat)
    (hcan : Canonical n d (2 * h + 1)) :
    n % 11 = 0 ↔
      (halfResidue (wordPrefix (columnSum d (2 * h + 1)) h) + d h) % 11 = 0
theorem actual_late_odd_center (t h : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hcan : Canonical (orbit 196 t) d (2 * h + 1)) :
    (halfResidue (wordPrefix (columnSum d (2 * h + 1)) h) + d h) % 11 = 0
theorem actual_twelfth_growth_source_residue (t m : Nat) (d : Nat → Nat)
    (ht : 112 ≤ t) (hcan : Canonical (orbit 196 (t - 12)) d (2 * m + 5)) :
    (halfResidue (wordPrefix (columnSum d (2 * m + 5)) (m + 2)) +
      d (m + 2)) % 11 = 0
```

## BDeltaOneThirteenthHistory

```lean
theorem actual_delta_one_thirteenth_history
    (t m : Nat) (d : Nat → Nat) (ht : 113 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ (e11 e12 e13 : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t - 11)) e11 (2 * m + 6) ∧
      carry (columnSum e11 (2 * m + 6)) (2 * m + 6) = 0 ∧
      wordPrefix (columnSum e11 (2 * m + 6)) 3 ∈
        BDeltaOneEleventhNongrowth.nongrowth11Prefixes ∧
      Canonical (orbit 196 (t - 12)) e12 K ∧
      Canonical (orbit 196 (t - 13)) e13 (2 * m + 5) ∧
      ((K = 2 * m + 6 ∧ carry (columnSum e12 K) K = 0 ∧
          carry (columnSum e13 (2 * m + 5)) (2 * m + 5) = 1 ∧
          wordPrefix (columnSum e13 (2 * m + 5)) 3 ∈
            BDeltaOneThirteenthNongrowthProfiles.growthSources) ∨
       (K = 2 * m + 5 ∧ carry (columnSum e12 K) K = 1 ∧
          carry (columnSum e13 (2 * m + 5)) (2 * m + 5) = 0 ∧
          wordPrefix (columnSum e13 (2 * m + 5)) 3 ∈
            BDeltaOneThirteenthProfiles.nongrowthSources)) ∧
      (∀ i, i < 2 * m + 6 →
        nextColumns (columnSum e12 K) K i = columnSum e11 (2 * m + 6) i) ∧
      (∀ i, i < K →
        nextColumns (columnSum e13 (2 * m + 5)) (2 * m + 5) i =
          columnSum e12 K i)
theorem actual_delta_one_thirteenth_time_window
    (t m : Nat) (d : Nat → Nat) (ht : 113 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    4 * m + 16 ≤ t ∧ t ≤ 8 * m + 22
```

## BThirteenthFixedWordActual

```lean
theorem actual_late_excludes_fixed_control_source
    (s : Nat) (d : Nat → Nat) (hs : 101 ≤ s)
    (hcan : Canonical (orbit 196 s) d 33)
    (hp : wordPrefix (columnSum d 33) 16 = targetHalf)
    (hcenter : columnSum d 33 16 = 10) : False
```

## BThirteenthCenterSearchSpec

```lean
theorem qualifies_original_center_complete
    (s : SearchState) (d : Nat)
    (hg : s.node.grammar = 6) (hlen : s.depthCap = 14)
    (hd : d < 10) (hr : (s.residue + d) % 11 = 0)
    (hf : PhysicalFlush s.node.ports [] (some (2*d)) [11,11] (some 0)) :
    qualifies ⟨normalize s.node,s.residue,s.depthCap⟩ = true
```
