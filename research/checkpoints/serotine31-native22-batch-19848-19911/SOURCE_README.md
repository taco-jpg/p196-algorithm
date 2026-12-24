# Saved native22 local implications 19848–19911

This packet contains source for the exact64 saved local clause implications. Generation is separate from compilation, official same-object replay, imported endpoint audits 和 dependency acceptance. Those verification receipts are maintained by the root researcher.

Each action preserves its original learned clause, then-live hints, compact variable labels, signs, clause order 和 hint order. `EntailsClause savedHints savedLearned` is only a local implication. Global entailment of the hints, the complete native22 refutation 和 P196 remain separate obligations.

## Exact input binding

The independent chronological audit reconstructs LRAT deletions 和 live clauses. The selected64 actions use2929 hint occurrences,514 distinct initial-core clauses,128 learned literals 和 no learned-clause hints. One-based saved IDs, zero-based global clause indices 和 zero-based learned-sequence indices are retained.

Original repository: `taco-jpg/p196-algorithm`; commit `ee10fb7f271492b4dd714b695bf6c35349e1a3e5`; prefix `reproduction/actual196_saved_direct22_41ada/extraction/results/`.

| Input | SHA256 |
| --- | --- |
| `rebased_core.cnf` | `39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529` |
| `rebased_core.lrat` | `9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1` |
| Independent input audit | `70029590782428587e8cc032d26ba61a34af0a728369be8e1281407b82fb8775` |

## Active source plans

| Plan | Actions | Method |
| --- | ---: | --- |
| `data/generation_internal_split.json` |42|Eight direct representatives plus34 one-action exact ordered-renaming transports. |
| `data/generation_literal.json` |6|Prior normalized `LiteralRup.first_literal_unsat`, with explicit `PosFin 4` to original-target-variable renaming. |
| `data/generation_external19600_19665.json` |4|Exact accepted original representatives19600 和19665. |
| `data/generation_permutation.json` |12|Accepted representative19853, pure variable renaming, literal sorting 和 a kernel-checked clause `List.Perm`. Includes the five-endpoint helper. |

The eight new direct representatives are19853,19857,19863,19864,19869,19871,19873,19893. Their emitter is an unchanged researcher21 generator, originally adapted from researcher14; original authors retain credit.

The last twelve actions have the earlier ordered shape19515, but need no19515 source or duplicated unit proof. Their complete48-clause formulas are pure variable-renamings of accepted19853 after literal/clause permutation. The helper proves evaluation invariance; each target supplies its own finite `List.Perm` certificate through ordinary kernel reduction. Original target formulas remain unchanged.

## Reproduction

```sh
python3 -B generate_sources.py
python3 -B generate_transports.py
python3 -B generate_split_transports.py
python3 -B generate_literal_transports.py
python3 -B generate_external_transports.py
python3 -B generate_permutation_transports.py
```

Source generation verifies the pinned input audit 和 original core/trace hashes. It invokes no solver or compiler. External source/object receipt intake is explicit. Generation manifests remain `GENERATED_UNCOMPILED`; actual accepted statuses belong to verification receipts.

## Preserved unsuccessful packaging

The first grouped16-alias compilation ended with signal-9, an empty log 和 no accepted object. Original grouped sources/manifest remain unchanged. The eight accepted direct sources were not changed. Only unchecked aliases were split into individual modules.

`history/grouped_aliases/preserved_sources.zip` preserves exact redundant history copies; SHA256 `e3e019db55aa3cfe987a2383c8e431c72c5d1674d2c64956f2b805b12a13c07a`. The copies were compressed during ENOSPC recovery; original grouped sources, manifests, verification logs 和 accepted objects were retained.

Offline repository snapshots should use `.lean.txt` until canonical registration. Active `.lean` publication requires the existing registry/verification gates.
