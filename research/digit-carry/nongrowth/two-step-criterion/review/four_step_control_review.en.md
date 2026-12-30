> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine1-nongrowth/review/four_step_control_review.md). The [preserved original](four_step_control_review.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# FourStepControl.lean source review

**Result: PASS_STATIC_SEMANTIC_SOURCE_REVIEW.** No specification defect identified. No recompilation or additional replay performed.

## Artifact binding

- Source SHA256: `6913715effee0d3510e4f4679464e67e1396f64577f617c2e47102a29f3b63e9` (2217 bytes).
- Object SHA256: `20494df8cd05a81c467153818cef5b3ed6ef14f001a5961f4250ba039871a433` (81864 bytes).
- Exact paths, review checks, and receipt hashes: `four_step_control_review.json`.

## Verified scope

The four public statements concern the explicit ordinary seed `10900400400`. `exact_orbit` records

```text
10900400400 → 11300801301 → 21611601612 → 43222213224 → 85453435458
```

`first_palindrome_four` excludes every earlier index `k < 4`, including the initial state, and proves the palindrome at index four. The finite quantifier `Fin 4` covers exactly the required prefix; the conversion to natural indices does not omit a boundary case.

`canonical_eleven` proves genuine width eleven at every index from zero through four. The proof includes bounded digits, a positive digit at index ten, and exact numeric value. Consequently the width claim is stronger than a representation padded with leading zeros.

`four_zero_terminal_carries` computes the complete carry at width eleven from the canonical digits of each actual input state, at indices zero through three. Combined with the canonical-width theorem, the statement certifies the four consecutive nongrowth transitions along one literal history. No independent comparison profile is substituted.

## Formal verification evidence

The source uses ordinary `decide` for its finite arithmetic certificates. Its source scan contains no `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` token. Existing strict compile and official replay receipts both record return code zero and match the inspected source/object hashes. The coordinator owns the separate imported endpoint audit.

## Relation to existing results and P196

The named existing theorem `CarryNormalizationSharpness.four_is_optimal` uses `99500`, with displayed successor values `100099`, `1090100`, `1101001`, and `2102012`. Those values grow in width on their first two transitions. Therefore that theorem does not already supply the fixed-width four-nongrowth control requested here.

The new control invalidates a seed-independent impossibility argument for four nongrowth transitions before a first palindrome. It does not assert that the example occurs in the orbit of 196. A global P196 argument must still exclude the relevant guard configuration using properties of the actual 196 history.
