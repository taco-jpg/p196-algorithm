# NongrowthPredecessorCycle: accepted mathematical scope

**MATHEMATICAL SCOPE ACCEPTANCE.** The attempt02 artifact preserves the original five public propositions exactly. Accepted source: commit `5b334ea028bc39250d906c2248188b7db70b8539`, SHA256 `c448882d34e66cafbafc61a53c280fa20947e39bfa2e6e8105c95f76642d7a99`, 4851 bytes. Mathematical source credit: researcher18. Proof repair 和 verification handoff: Serotine69.

The canonical receipt `../evidence/attempt02/artifact/r69-cycle-verification.json` reports `passed`: one selected module, successful build 和 kernel replay, five imported endpoint axiom checks, zero errors. Receipt SHA256: `6d21bb4e406e398ef09864f43a46a156d83c8731cd3c5717554bd13391605bdf`. The observed endpoint axioms remain within `propext`, `Classical.choice`, 和 `Quot.sound`. This document reviews mathematical scope using the earlier source/API review; it launches no native command 和 does not replace the separate runtime/provenance audit.

## Exact accepted endpoints

All names below belong to module 和 namespace `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle`.

| Exact theorem name | Mathematical content |
| --- | --- |
| `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle.triple_paths` | For every `j : Nat`, three explicitly shared inverse-fiber paths `qHalf → rHalf → tHalf → uHalf`, each starting from state zero. |
| `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle.actual_triple` | For every `j`, the corresponding three `ActualFiber` propositions on the exact shared intermediate words. |
| `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle.canonical_triple` | The same three predecessors belong to `canonicalPreimages`; their outer coefficients equal 5, 2, 和 1 respectively. |
| `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle.third_inverse_not_small` | For every `j`, some coefficient in `(uHalf j).map Fin.val` exceeds 9. The proof retains coefficient 17. |
| `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle.same_width` | All four full mirrored coefficient words have length exactly `8*j+10`. |

## Direction, representation, 和 quantifiers

The existing `ActualFiber ss xs` API has target first 和 predecessor second. Its definition requires equal half lengths, every predecessor coefficient below 19, zero final carry from `scan (mirror xs) 0`, 和 the exact equality

```lean
Agent8.stepWord (mirror xs) = mirror (ss.map Fin.val)
```

Consequently the forward history runs `mirror(uHalf) → mirror(tHalf) → mirror(rHalf) → mirror(qHalf)`. All three transitions use literal shared intermediate words 和 retain zero final carry. `canonicalPreimages` adds the positive-head condition to that same coefficient relation. It does not introduce a decimal digit function, an ordinary integer, or a `Canonical n d L` witness.

The universal parameter `j` gives an unbounded family in spatial width: lengths 10, 18, 26, ... . Coefficients remain bounded below 19; temporal depth remains exactly three transitions. These endpoints assert neither every possible width nor a temporal cycle.

## Integration significance 和 exact limit

Together the endpoints provide verified counterexamples to the proposed inference that three successive canonical, same-width, no-overflow coefficient inverses must leave only coefficients at most 9. The third inverse still contains 17 for every family member. An integration argument using that inference therefore requires additional premises that exclude this family.

The accepted statements supply no ordinary-integer realization, actual196 trajectory membership, full `1000` clock, palindrome condition, or infinite nonpalindromic orbit. The family cannot alone refute an integer-history claim carrying those additional hypotheses. P196 remains unresolved by these five endpoints.

The repair changes only the first positive-head proof to `by change (0 : Nat) < 5; decide`. A static comparison of the artifact against researcher18's original source confirms all five theorem statement texts, imports, namespace, definitions, 和 remaining proof text unchanged. Existing source/API review findings therefore retain their mathematical scope.

## Original source locator correction

The original source in `review/source_review.md` can be linked to the immutable GitHub blob:

[NongrowthPredecessorCycle.lean.txt](https://github.com/taco-jpg/p196-algorithm/blob/322538655fd59903080f1a07d4a7155a6863450b/research/checkpoints/serotine18-nine-frame-nongrowth-predecessor-20261224/sources/NongrowthPredecessorCycle.lean.txt)

Read-only `git show` confirms exactly 4835 bytes, SHA256 `e4f3ff4a9fcb545b0edd2313d144047c6e3b01f9b564f2dc49684831c73a2a4e`, identical to the original owner-local source. Git blob object: `67a8fc974369c4942e35d5ab8d6eaaca8e13138e`. Replacing only that source locator preserves the cited source bytes 和 the historical review's pre-compilation status. The original review 和 all Lean sources remain untouched by this acceptance review.
