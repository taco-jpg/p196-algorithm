# Word40 source/API intake

**Status: four frozen sources reviewed; no new Lean compilation, checker replay, or imported audit executed.** All 41,293 source bytes match the handed-off pins. Forty selected source signatures match the supplied typed audit source 和 its JSON contract after whitespace normalization. No mathematical gap was identified in these conditional statements. Two concrete proof elaboration obstructions remain for the dedicated gate.

## Source inventory

| Module | Bytes | Selected endpoints | Source SHA-256 |
|---|---:|---:|---|
| `P196.K1WindowRetention.Support` | 12147 | 11 | `e64776dabcc69795e052045aa1422905882371ba006f2023d1878acce404cb2c` |
| `P196.K1WindowRetention.WordScans` | 8474 | 9 | `1a039e9dafd3262bbf75fec438670c8da2e275bcffc134b6234a4a323e14e871` |
| `P196.K1WindowRetention.WordStep` | 9474 | 11 | `4747ea98eb3a1b64ca8f6c8b12a0b0f5886db8cc42ae502b1a399a3dc6def61f` |
| `P196.K1WindowRetention.WordHorizon` | 11198 | 9 | `df712b5036ed549ac571aaf9f36a7ef43e8ed576744a32d15cac834b33e0708e` |

`endpoint_inventory.json` records every exact binder, conclusion, source line, import, selected endpoint, 和 all 87 top-level declarations. None of the 87 names collides with the nine accepted project dependencies. No forbidden declaration/escape tokens occur in the four frozen sources. This is a textual check, not kernel evidence.

## Exact minimal import closure

The four target modules compile in the order `Support`, `WordScans`, `WordStep`, `WordHorizon`. Their nine existing project dependencies are:

- `P196.K1MaskNormalization.Norm`, `Bounds`, `Word64`, `ClearBit`, `PairSum`, `PairSumWord64`.
- `P196.K1WindowRetention.Scans`, `Step`, `Horizon`.

`PairSumComposition` is absent from the transitive imports. The restored composition artifact carries the six accepted primitive objects; its composition module does not need loading. Explicit core roots are `Init.Data.Nat.Bitwise.Lemmas`, `Init.Omega`, 和 `Init.Data.UInt.Bitwise`, in addition to Lean's default `Init` import. `import_closure.json` supplies all exact source/object hashes, byte counts, direct import edges, 和 a topological order.

The Nat prerequisites now have actual acceptance evidence in run `51664678232`, carrier `398d0305dfc2cb10f3fdb3547ce757022f0ceec6`. Seven new stages have actual exit0 receipts, including the final twelve-endpoint audit. Scans retains its genuine prior accepted prefix. This review does not create replacement compile/replay receipts for any dependency.

## Historical binding correction

The frozen handoff's `SOURCE_BINDING.json` 和 comments still name original Step `ac81970abf7f6b3601272e7dff67a8a19d5068923879164983d59b9d7284c887` as SOURCE_ONLY. The accepted dependency is source `5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7`, object `0773cddd8caeed3994d6bcad2deea6633f5b6e1bf7074cc762a001ea84548f4c`.

Reversing only the three recorded proof edits in the accepted Step reproduces the complete original 9,282-byte hash. Thus the imported theorem headers, definitions, structures, 和 imports are preserved exactly. The new gate should carry an explicit acceptance overlay with the current source/object/receipts while preserving the original four source files 和 historical handoff bytes.

## Technical proof issues

`WordStep.lean.txt` lines70 和81 each start an untyped application:

```lean
have heq := selected_sources64_toNat
```

The declaration's implicit `n` appears only in its result. The supplied hypotheses determine `K`, `g`, `j`, `UW`, `DW`, `U`, 和 `D`, but do not determine `n`. These calls have no expected result type at the `have` declaration. This is the same elaboration pattern that actually failed in the earlier Nat Step gate. A statement-preserving candidate is to supply `(n := F.length)` at each call if confirmed by the allocated compiler. No source edit was made; no new compiler failure is claimed here.

The corresponding `Support.selected_masks_lt` call uses `exact selected_sources_lt ...` against a fully specified goal, so that site has expected-result information 和 is not the same obstruction. No additional definite project API mismatch was identified. The former pinned Lean core source directory is unavailable after recovery; no remote fallback was attempted. Accepted exact primitive sources corroborate their used APIs, while fresh UInt32 elaboration still requires the actual gate.

## Mathematical contracts 和 bindings

### Support derives the necessary invariant

`CoefficientMasks b K S` requires every mask in the window to be less than `2^(2*b-1)`. This is stronger than representing one legal scalar row. The code derives support for initialization from frozen/fixed coefficient bounds, preserves it through `rawNextMask` 和 `nextMask`, 和 carries it through successful finite runs. `possible_lt` derives both digit-mask operand bounds before invoking the accepted sparse Nat pair-sum theorem. Support is not inferred merely from `Represents`, 和 no accepted-step equality is assumed.

Carry-mask bounds are separate: the initial singleton uses `incoming≤1`; subsequent normalization carries are bounded by three without a coefficient-mask premise. The forward final carry feeds the reverse scan exactly. The odd central cell still uses the forward digit, while the noncentral reverse indices remain the original `downCount K odd - 1 - i`.

### Literal word correspondence

`Matches K W S` is exact `toNat` equality on each actual window cell. `OptionMatches` preserves both failure 和 success, with all successful output cells matched. The selectors preserve the original zero/one growth branches 和 seam. Under legal frame bounds `2≤base≤32`, each singleton shift count, the full-mask boundary bit, 和 sparse pair-sum operand support stays inside the UInt64 width. UInt32 is used for carry masks, with exact normalization correspondence reused from the accepted primitive module.

The eight frozen-cell intersection tests, two unconditional boundary insertions, centre even-mask intersection, 和 centre-zero rejection remain in `oneStep64`. Coefficient support is derived before the accepted `pairSum64_toNat` theorem is applied. The result `oneStep64_matches` does not assume one-step correspondence.

### Initialization, horizon, 和 continuation

`feasible64_eq` proves Boolean equality with the accepted Nat model from initialization numeric bounds 和 legal frames. Equality is stated for arbitrary finite `H`, including zero. It does not assume the desired full-run correspondence. `run64_matches` derives the latter by induction, carrying support to the next step. Out-of-window function values are unrestricted, while selector legality ensures all relevant accesses lie in the matched window.

`feasible64_of_concrete_continuation` uses the same `E`, assigned prefix, digits, horizon, 和 scalar continuation `X` throughout. It retains every premise of the accepted Nat retention theorem: `1≤H`, the first legal frame, `PrefixFits`, legal frames across the horizon, 和 every exact `ConcreteStep` between `X k` 和 `X(k+1)`. `ConcreteStep` retains its source/target bounds, frozen equations, transition equations, 和 parity conditions. No physical continuation is constructed or replaced by a weaker existence condition.

The control coordinates remain Nat/Int. Concrete periodic-table/constructor/growth/carry instantiation, ordinary-word extraction of the continuation contracts, C++ signed arithmetic/storage/ABI, DFS completeness/output counting, 和 connection to the original decimal196 orbit remain outside the claimed statements.

## Verification boundary

All forty new endpoints remain uncompiled. The supplied `WordImportedTypeAudit.lean.txt` is an unexecuted contract, despite its exact textual agreement with the theorem statements. Exclusive execution remains with researcher75, mathematical ownership with researcher88, 和 canonical integration with researcher28. This intake performed source/object hashing, source/API inspection, contract comparison, 和 atomic evidence writes only. No native Lean/checker execution, remote action, dependency reconstruction, or source mutation occurred.
