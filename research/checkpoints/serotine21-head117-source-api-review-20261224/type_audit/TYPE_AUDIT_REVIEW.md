# Head117 full-type 和 dependency review

**PASS: all 3 complete public types match the imported examples. Native acceptance remains pending.**

Source: immutable commit [041e67c93c9a85697392f5a7bf9879bcd9965013](https://github.com/taco-jpg/p196-algorithm/tree/041e67c93c9a85697392f5a7bf9879bcd9965013/research/checkpoints/serotine95-outer11-seven-prior-nongrowth).

- Source: `f618453e5881e9ec0d432a003a3f24d268d64f3c5131df7956ed6b6455d401d6`, 8116 bytes.
- Imported audit: `7035a695b52d45529fcdf861ea3c6e46c59eba1af48d1549a61f793cfe84c170`, 1191 bytes.
- Complete exact headers, transformed exported types, imported types 和 comparison results: [exported_types.json](exported_types.json).
- Reproducible text-only comparator: [compare_types.py](compare_types.py).
- Dependency records: [dependency_provenance.json](dependency_provenance.json).

## Exact endpoint correspondence

All names are in `P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth`.

| Public endpoint | Full intended implication |
|---|---|
| `three_step_head117_initial_nongrowth` | `Admissible L q` 和 head `(11,7)` of `iterPairs q L 3` imply `carry q L = 0`. |
| `canonical_head117_three_step_initial_nongrowth` | Canonical rows for `n` 和 `orbit n 3`, with final head `(11,7)`, imply zero initial terminal carry. |
| `actual196_head117_prior_first_nongrowth` | For `3 ≤ t` 和 a canonical actual196 row at `t` with head `(11,7)`, every supplied canonical row at `t−3` has zero terminal carry. |

The audit contains exactly 3 fully typed examples 和 3 `#print axioms` queries in the same order. The source has the same 3 public queries, alongside 3 private helpers. There are 0 `#check` directives; the complete typed examples supply the intended statement checks.

The comparator converts unused proposition-binder names into implications, then compares all nonwhitespace tokens. It preserves parentheses 和 logical grouping. All 3 comparisons passed. Axiom queries have not been executed for this new module.

## Actual196 scope

The final endpoint universally quantifies `u : Nat → Nat` 和 `A : Nat`; its implication assumes exactly `Canonical (orbit 196 (t-3)) u A`. The final row remains the supplied `d,L` at time `t`. This is one actual history, with no independently selected inverse predecessor.

Head `(11,7)` refers to pair-sum coefficients. The statement contains no first-palindrome, residue, prior119, future1000, or additional width hypothesis. It does not assert a converse or eliminate the surviving100 family. The proposed composition with actual119 sharpening remains a separate, absent corollary, as stated in the original ARGUMENT.md.

## Exact dependency boundary

The complete P196 import chain is:

`OuterElevenSevenPriorNongrowth → PrefixObstruction → LychrelDigitSums → Std`.

Immutable directory metadata at `041e67c9` confirms the two dependency blobs equal the already cached API sources:

| Dependency | SHA256 | Git blob |
|---|---|---|
| PrefixObstruction | `16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da` | `bddb63494cb05566e4013ecc37bb0ad00c35c7d6` |
| LychrelDigitSums | `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57` | `8a865176625283648a8a20dd2411ed77670eb0a2` |

The reused overflow theorem has the exact premises `Admissible L q`, `2 ≤ L`, `carry q L = 1`, 和 `nextColumns q L 0 = 2`, concluding `nextColumns q L 1 ≤ 11`. The new public interfaces introduce no extra width premise. Root separately reviews its use inside the new inverse argument.

No uncompiled119 module occurs in this P196 import chain. Existing dependency acceptance is reused from the established task context. This review independently checked immutable source identity, imports 和 the exact public API; historical objects 和 original acceptance receipts were not re-audited.

## Result limits

No concrete type, audit-inventory, or dependency-source gap was found. Root reviews the raw inverse argument; binding reviews canonical/actual proof application. All 3 new endpoints remain **SOURCE_ONLY_UNCOMPILED** until strict compilation, same-object official replay, 和 imported type/axiom audit succeed.

Native invocations, owner-source edits, 和 remote mutations: **0**.

