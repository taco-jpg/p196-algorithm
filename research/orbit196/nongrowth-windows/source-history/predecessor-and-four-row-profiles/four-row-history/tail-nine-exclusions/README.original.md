# Four actual rows exclude two tail-nine histories

`P196.Direct196Nongrowth.FourHistoryTailNineCut` is THREEPASS: strict Lean 4.19.0 compilation, official default-kernel replay of the identical compiled object, and a separate imported full-statement/axiom audit. Its two public endpoints have exactly 22 and 19 arguments. Both report only `propext`, `Classical.choice`, and `Quot.sound`.

The result adds a restriction on four consecutive rows of the same reverse-and-add orbit. In the specified current-prefix branch, two previously retained five-column tails of the oldest row are impossible. A further, explicitly conditional conclusion fixes six columns in each of the three preceding rows. This is a conditional structural restriction; **P196 remains open**.

## Conventions

Indices start at zero, so index four denotes the fifth column and index five the sixth. The displayed words are folded column sums, which may exceed nine; they are not ordinary decimal digit strings. `carry v i` is the low-side carry at index `i`, and `backCarry v L i` is the reflected carry `carry v (L-i)`.

In the raw theorem, `r`, `q`, and `p` are already coefficient functions. In the canonical theorem, `r`, `q`, `p`, and `o` are digit functions of specified actual orbit values; their coefficient functions are `columnSum r R`, `columnSum q Q`, `columnSum p P`, and `columnSum o O`.

## Raw theorem: 22 explicit arguments

Endpoint: `raw_tail_nine_forces_sixth_columns`.

The first six arguments are coefficient functions `r,q,p : Nat → Nat` and widths `R,Q,P : Nat`. The remaining sixteen hypotheses are exactly:

| Hypotheses | Required facts |
| --- | --- |
| Three admissibility hypotheses | `Admissible R r`, `Admissible Q q`, `Admissible P p` |
| Three width hypotheses | `6 ≤ R`, `6 ≤ Q`, `6 ≤ P` |
| Two facts about the oldest row | `carry r R = 0`, `backCarry r R 5 = 0` |
| Five facts about the middle row | `carry q Q = 1`, `q 4 = 9`, `carry q 5 = 0`, `backCarry q Q 4 = 0`, `backCarry q Q 5 = 0` |
| One fact about the newest raw row | `backCarry p P 5 = 0` |
| Two complete bounded maps | `∀ i, i < Q → nextColumns r R i = q i` and `∀ i, i < P → nextColumns q Q i = p i` |

No independent width equality or canonical-orbit premise is part of this raw theorem. Under precisely the hypotheses above, its full conclusion is:

```lean
q 5 = 0 ∧ p 5 = 9 ∧ r 5 = 0 ∧
  carry r 5 = 0 ∧ carry r 6 = 0 ∧
  backCarry r R 6 = 0 ∧ carry q 6 = 0
```

The reflected-column equations, together with the zero reflected carries at index five, bound both `q 5` and `p 5` by nine. The low carry hypothesis gives `carry q 6 = 0`. The growing fifth-index emission equation and the same-row `q → p` map then give `p 5 = q 5 + 9`, forcing `q 5 = 0` and `p 5 = 9`. The same-row `r → q` map turns this zero into two zero output digits of the nongrowing `r` row. The accepted simultaneous-zero carry relation and the actual column equation then force the remaining four zero quantities involving `r`. The source contains this argument in Lean; no predecessor search is used.

## Canonical theorem: 19 explicit arguments

Endpoint: `canonical_o100209_four_history_tail_cut`.

Its hypotheses bind all four supplied rows to one literal positive-seed orbit:

| Arguments or hypotheses | Exact requirement |
| --- | --- |
| Seed and clock | `n,t : Nat`, `0 < n`, `4 ≤ t` |
| Four digit functions and widths | `r,q,p,o : Nat → Nat`, `R,Q,P,O : Nat` |
| Oldest row | `Canonical (orbit n (t-3)) r R` |
| Next row | `Canonical (orbit n (t-2)) q Q` |
| Immediate predecessor | `Canonical (orbit n (t-1)) p P` |
| Current row | `Canonical (orbit n t) o O` |
| Current width | `5 ≤ O` |
| Current folded prefix | `[columnSum o O 0, columnSum o O 1, columnSum o O 2, columnSum o O 3, columnSum o O 4] = [10,0,2,0,9]`, expressed in the theorem as the conjunction of its five component equalities |
| Explicit phase premise | `carry (columnSum q Q) Q = 1` |

The last premise concerns the actual `q → p` edge. There is no separate assumption that the oldest row has either forbidden tail, that the fifth coefficient of `q` is nine, or that the three predecessor maps exist. The theorem derives those maps from the supplied canonical rows using the accepted predecessor results.

### Unconditional conclusions within these hypotheses

The theorem retains the exact width relations

```lean
R = Q ∧ Q+1 = P ∧ P+1 = O
```

and all three exact `nextWidth` equations:

```lean
nextWidth (columnSum r R) R = Q
nextWidth (columnSum q Q) Q = P
nextWidth (columnSum p P) P = O
```

It also retains the complete bounded maps for all three edges, rather than only a five- or six-column fragment:

```lean
∀ i, i < Q → nextColumns (columnSum r R) R i = columnSum q Q i
∀ i, i < P → nextColumns (columnSum q Q) Q i = columnSum p P i
∀ i, i < O → nextColumns (columnSum p P) P i = columnSum o O i
```

Finally, it excludes both oldest-row prefixes:

```lean
¬ (wordPrefix (columnSum r R) 5 = [9,0,9,10,9] ∨
   wordPrefix (columnSum r R) 5 = [9,0,14,9,14])
```

This two-tail exclusion needs no extra `columnSum q Q 4 = 9` assumption. Each forbidden word independently forces that equality through the accepted correlated `RProfile`, after which the six-column consequence below makes its fifth oldest-row coefficient equal to four, contradicting nine or fourteen.

### Conditional six-column strengthening

The final conjunct is an implication with the explicit additional condition `columnSum q Q 4 = 9`. Under that condition, the first six folded columns are exactly:

| Actual orbit time | Supplied row | Forced six-column word |
| --- | --- | --- |
| `t-3` | `r` | `[9,0,9,10,4,0]` |
| `t-2` | `q` | `[18,1,9,0,9,0]` |
| `t-1` | `p` | `[9,10,10,9,9,9]` |

The same implication also concludes:

```lean
carry (columnSum r R) 5 = 0 ∧
carry (columnSum r R) 6 = 0 ∧
backCarry (columnSum r R) R 6 = 0 ∧
carry (columnSum q Q) 6 = 0
```

The fourth actual row supplies the essential extra information. Its fifth coefficient is nine, so the accepted `OThreeRemainingPParents` theorem forces the immediate predecessor's fifth coefficient to nine and its fifth reflected carry to zero. Applying `P9GrowingQGrandparents` at time `t-1` keeps the same supplied `r,q,p` rows and supplies their correlated profiles. The age hypothesis `t ≥ 4` meets both dependencies' required ages. The raw theorem then applies without adding a width premise: the accepted composition already gives enough room for indices five and six.

The theorem does not assert that this branch occurs on the 196 orbit, exclude every member of the whole current-prefix family, or fix six columns when its additional condition fails.

## Accepted source, object, and audit

| Artifact | Bytes | Git blob |
| --- | ---: | --- |
| Initially reviewed source | 9766 | `1ef76714c4409081288e72bfed7fabbce1a2b066` |
| Accepted source | 9992 | `c9b368f7921deefd2fe9f402395af94f2354a589` |
| Accepted object | 1417728 | `cdaa1f0c1fde8cb1deb893e56c51d91bd49cb419` |
| Imported full audit | 2785 | `0da8dcd56c4b6137c6261cb345695883dc498ec1` |

Accepted source SHA-256: `3e3f38f9a2bf0a5b2c55565552f372131d7bdf71441816125da2f11d96ed477d`.

Accepted object SHA-256: `0042ddcf310965b518010d34cbb56714e0628b5a97ca21a79dcf4ac77d69e3b9`.

The full audit applies every raw argument and every canonical argument. It expands the five- and six-column prefixes into literal lists in the canonical conclusion, so those lists are checked directly rather than inferred from abbreviated theorem names.

## Verification history and retained failure

| Stage | Exit | Elapsed seconds |
| --- | ---: | ---: |
| Initial strict compile | 1 | 6.055 |
| Repaired strict compile | 0 | 5.708 |
| Official default-kernel replay of the same object | 0 | 2.707 |
| Imported full 22/19-argument audit | 0 | 0.933 |

The first compile failed because `omega` treated applications at the syntactically different indices `5+1` and `6` separately. The repair inserts exactly four local `change` commands that expose their definitional equality. No hypothesis, conclusion, canonical argument, imported module, private lemma, or other proof step changed. `FINAL_SOURCE_REVIEW.json` independently binds that comparison to the accepted source hash. The earlier independent review remains preserved as `INDEPENDENT_STATEMENT_REVIEW.json` and explicitly identifies the initial source.

The failed source snapshot is `logs/compile1-source.lean.txt`; the complete original diagnostics are `logs/compile1.log`, with their command and result records. The failed diagnostic's temporary `sorryAx` reports belong only to the rejected first elaboration. Both accepted endpoints report only the three standard axioms listed above. The accepted source and audit contain no `sorry`, `admit`, `native_decide`, or new axiom declarations.

The verifier reused all 16 accepted provider source/object pairs recorded in `PLAN.json`. Its direct imports are the accepted `P9GrowingQGrandparents` and repaired, accepted `OThreeRemainingPParents`; their complete transitive closure is identity-bound in that plan. Provider identities were checked before and after the native run. No provider was recompiled or replayed, and no new inverse or rank enumeration was performed.

The native stages used Lean 4.19.0, one thread, strict warnings, `autoImplicit=false`, and `Elab.async=false`, with an 8 GiB address-space limit and a 1200-second stage timeout. The official checker is identified by SHA-256 and upstream commit in the plan. `RESULT.json` records both unchanged-object checks after replay and audit, all original stage evidence, and the final THREEPASS status. This documentation and final identity review performed no native rerun and did not modify the accepted source or object.
