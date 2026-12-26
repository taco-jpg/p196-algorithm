> **English reading copy.** This is a translated presentation of [the preserved source](entry_and_full_frontier_semantic_review.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Overflow entry and full frontier semantic review

**Static semantic review: PASS.** No accepted compiler/replay/audit checks were repeated. FullProfiledFrontier remains a draft for purposes of this review; dependency and execution acceptance are separate.

| Source | SHA256 |
| --- | --- |
| P196.Direct196Nongrowth.OverflowEntryPrefix | 6b397ea285193551b6611b4b0ce0e34d707d80ff5eb6f11fd167e8125f146149 |
| P196.Direct196Nongrowth.FullProfiledFrontier | 4cd48def7a9bfd0729280b83f943d33dddbfe75f5c15e7d626efe8d69f1747d0 |

## OverflowEntryPrefix

- The premises concern one full admissible symmetric source q of width L>=4, with its actual final carry equal to1.
- The output premises fix positions0,1,3 to1,0,0. The conclusion fixes the first four source coefficients to10,9,0,0 and the missing output coefficient at position2 to10.
- Every inlet is an actual carry q at its stated position. Zero-birth facts at positions1 and3 and the mirrored carry transition retain the same complete source.
- Reflected overlaps at small widths need no extra distinctness premise. Such overlaps may make the displayed assumptions inconsistent; no source existence at those widths is claimed.
- The wrong-gap contradiction uses a!=10 and the same literal output coefficient equality. No occurrence on the ordinary196 orbit or all-time exclusion follows.

## FullProfiledFrontier

- The guard cases cover exactly k=1,2,3,4 using positive length from NongrowthRun and the explicit k<=4 premise.
- The explicit k<=t premise resolves every natural-number subtraction. All cases start at ordinary t-k+1 and end at t+1 after exactly k nongrowth additions.
- The k=1 case uses canonical digits at t and the original no-overflow palindrome criterion. Cases2,3,4 consume the corresponding actual-orbit iff endpoints with the same e,L and exactly k literal carry-zero premises.
- The one-, two-, three-, and four-addition guards use the same source and its literal successors; inlet sums are calculated, not freely chosen.
- FullProfiledRun embeds the prior ProfiledRun unchanged, preserving its universal earlier-source high witnesses and final all-low condition.
- Latest growth at t-k, every later actual zero carry, and unchanged overflow A/B alternatives remain in the full frontier.
- This is draft source review. The four-addition dependency and the module own compiler/replay/audit status remain separate gates. No branch existence, branch impossibility, or conjecture verdict is asserted.

No source-semantic discrepancy was found. Neither reviewed source establishes an unconditional P196 verdict.
