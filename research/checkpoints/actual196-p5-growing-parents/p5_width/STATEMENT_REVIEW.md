# Independent statement review: physical widths

Reviewer role: `/root/research_intake`, independent static specification reviewer. Author role: `/root`, researcher530. This role attribution binds the source identity below; it is not a cryptographic signature.

**Verdict: accepted.** Both endpoints preserve the intended actual-word scope and exact carry identities. No specification problem was found. The reviewer executed zero compiler or checker runs and made no source edits.

Reviewed source: `P5GrowingWidthBounds.lean`, 3914 bytes, SHA256 `0632dfcb42eda23a39e4c53ba9c45c780bf998f07fa9c02c01dcf293911da8bd`, Git blob `f5161155252413d2a2b60738541edd52fb31c653`.

Namespace: `P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing`.

## Raw width statement

`profile_width_bounds` retains the same supplied full function `q`, width `N`, tail `z`, admissibility `Admissible N q`, initial bound `5 ≤ N`, and `GrowingProfile q N z`. It proves exactly

```lean
9 ≤ N ∧ (q 4=9 → 10 ≤ N) ∧ (z=14 → 11 ≤ N)
```

The reviewed `profile_fringe` projection preserves `q0=14`, `q2=5`, alternatives `q3=4 ∨ q3=13` and `q4=9 ∨ q4=18`. The tail14 projection also retains the coupled actual values `q4=9`, `carry q 5=0`, and `backCarry q N 5=1`.

The symmetry comparisons correctly exclude source widths5–8. At width9, index4 is the center; admissibility requires an even column, excluding `q4=9`. For tail14, width10 is additionally impossible because the actual reflected carry is definitionally the actual low carry:

```lean
backCarry q 10 5 = carry q 5
```

This contradicts the profile's coupled values1 and 0. The argument uses the same actual carry function on both sides; it does not assume reflected carries are independent abstract bits. Consequently the bound is `N≥11`, not merely `N≥10`, for tail14. The theorem makes no minimal-width existence claim.

## Canonical wrapper

`canonical_supplied_growing_width_bounds` retains the supplied `n,t,q,p,N,L,z`, the exact canonical predecessor at `orbit n (t-1)`, the exact canonical current row at `orbit n t`, and the explicit age premise `1≤t`. Actual growth remains an explicit hypothesis `carry (columnSum q N) N=1`.

Its output retains the existing complete profile and transition map, with strengthened bounds:

| Condition | Source width | Current width |
| --- | --- | --- |
| Every supplied growing profile | `N≥9` | `L≥10` |
| `columnSum q N 4=9` | `N≥10` | `L≥11` |
| `z=14` | `N≥11` | `L≥12` |

The same conclusion retains `N+1=L`, `nextWidth (columnSum q N) N=L`, and

```lean
∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i
```

The wrapper obtains its original map and profile directly from the previously reviewed `canonical_supplied_growing_q_profile`, then applies the new width result to `columnSum q N`. Neither canonical row, its width, its orbit age, nor its full map is replaced by an existential reconstruction.

## Evidence and limits

Existing `compile01.json` was read after source inspection. It records exit0, elapsed1.8417154700000538s, the exact reviewed source hash, and object SHA256 `c1e06938c0c80f16c3ad0f71bc68342d52ddfbec3ffc241ef65df59ffb74eba8`. The existing compilation log reports only `propext`, `Classical.choice`, and `Quot.sound` for both public endpoints. Further kernel replay or imported audit belongs to the author's separate verification record; this static review did not execute those stages.

The result sharpens conditional physical widths. It does not supply the pending age-to-growth theorem, prove original-orbit occurrence of any profile, close a universal branch, or decide P196.
