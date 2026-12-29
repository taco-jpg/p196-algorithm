# Independent statement review: whole nongrowing [10,9,11] inverse

Reviewer role: `/root/research_intake`. Review method: read-only inspection of the stable Lean source, expanded imported audit, and the author's existing execution receipts. Reviewer compiler, provider, checker, inverse-search, and numeric-orbit executions: zero.

**Verdict: accepted.** The public theorem preserves the same supplied complete source and its actual carries. It assumes only admissibility, actual nongrowth, and the first three output coefficients. No fourth/fifth-column condition or unguarded short-width assumption was found.

## Exact reviewed identities

Source: `sources/P196/Direct196Nongrowth/TenNineElevenFirstThreeInverse.lean`, 3415 bytes, SHA256 `6ab5f93879fadc951b5d1a81ed0f868376718bb846e283db66a02daa591188ad`, Git blob `488594c20a1c5138cbcc4012246405627b87d597`.

Expanded audit: `Audit.lean`, 831 bytes, SHA256 `b2dff9c53bc15e2704a61b9211e94777081a274276d8768337e54195dd0fcd46`, Git blob `10764b62f136c48a8df08c3779acf1bb286df2a5`.

Namespace: `P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse`. Public endpoint: `raw_nongrowing_ten_nine_eleven_inverse`.

## Contract and complete source identity

The five arguments are the supplied function `p`, width `N`, `Admissible N p`, the actual equality `carry p N = 0`, and

```lean
Prefix (nextColumns p N) (nextWidth p N) 10 9 11
```

The conclusion retains that identical `p,N` and is exactly

```lean
Prefix p N 5 4 15 ∧
  carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
  backCarry p N 1 = 0 ∧ backCarry p N 2 = 1 ∧
  backCarry p N 3 = 1
```

These are actual carries of the complete source, not independently selected fringe bits. The low profile is `001` and the reflected profile is `011`, both at indices 1 through 3. No later source or output coefficient is fixed by the hypotheses. The theorem introduces no substituted source, width, orbit age, saved inverse row, or occurrence assumption.

## Width and arithmetic coverage

The accepted `input_width_ge_four` theorem derives `4 ≤ N` from the actual admissible output and the unequal target coefficients. All first-three-column accesses are therefore justified without excluding short widths by an additional premise.

At index 0 the existing even nongrowing inverse forces source coefficient 5 and both adjacent carries 0. The index 1 recurrences and balance force coefficient 4, low carry 0, and reflected carry 1. The index 2 recurrences and balance force coefficient 15 and both outgoing carries 1. Every recurrence refers to the same `carry p` and `backCarry p N`; the reflected-index subtraction identity is justified arithmetically in the shared helper. No independent carry choice is used between columns.

Nongrowth remains an explicit raw premise. This theorem alone does not eliminate a growing input or assert that the target occurs on an orbit. The separate canonical consumer supplies actual nongrowth from an established orbit theorem.

## Expanded audit and observed verification

The imported audit expands both `Prefix` occurrences into their full width/coordinate conjunctions and spells out all six carry conclusions. Its example has the same source, width, admissibility, and nongrowth assumptions as the public theorem. The expansion introduces no weaker stand-in definition or extra tail premise.

Existing execution receipts were read directly:

| Stage | Receipt | Exit | Elapsed seconds |
|---|---|---:|---:|
| Compilation | `compile01.json` | 0 | 2.183436980994884 |
| Same-object kernel replay | `checker01.json` | 0 | 1.041902950993972 |
| Expanded imported audit | `audit01.json` | 0 | 0.4785815400100546 |

The object is 328504 bytes, SHA256 `3d745afbbe9e19095db53ec4fb20eda14f67dc67dde97d51e72209bbc6c17966`, Git blob `d1334c285abba57f56fac37d61f93e185d1fa3ba`. Replay and audit receipts record equal before/after object identities. The source and audit identities remain unchanged. The two accepted providers were loaded without recompilation or replay. Existing source and audit axiom output lists only `propext`, `Classical.choice`, and `Quot.sound`.

## Significance and limit

The exact inverse links the entire nongrowing [10,9,11] output prefix to the established [5,4,15] obstruction, without the older fourth/fifth-column restrictions. It supplies a direct reusable component for the all-age literal196 consumer. It does not by itself decide P196.
