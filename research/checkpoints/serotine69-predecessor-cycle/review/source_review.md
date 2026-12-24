# Independent review: NongrowthPredecessorCycle

**SOURCE/API REVIEW PASS; exact accepted dependency identity PASS.** The new Lean source remains uncompiled at this review boundary. This review executed neither Lean nor lean4checker, edited no proof source, 和 supplies no new theorem acceptance.

## Exact source 和 public statements

Source: [original NongrowthPredecessorCycle.lean.txt at immutable322538](https://github.com/taco-jpg/p196-algorithm/blob/322538655fd59903080f1a07d4a7155a6863450b/research/checkpoints/serotine18-nine-frame-nongrowth-predecessor-20261224/sources/NongrowthPredecessorCycle.lean.txt).

SHA256: `e4f3ff4a9fcb545b0edd2313d144047c6e3b01f9b564f2dc49684831c73a2a4e`; size:4835 bytes.

Namespace: `P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle`.

The five public endpoints remain `triple_paths`, `actual_triple`, `canonical_triple`, `third_inverse_not_small`, 和 `same_width`. All statements retain the universal natural parameter `j`.

## Source/API findings

The sole direct import is the existing `P196.Drafts.Agent3TwoHistory.ActualWords`. The proof reuses the original `Path`, `path_realizes`, `realizes_actual`, `ActualFiber`, `canonicalPreimages`, 和 `canonical_membership` interfaces. Their current source types match every application.

The three closed base paths finish in state3, whose two carry bits equal1. Their repeated four-column paths return to the respective initial states0,1,0, permitting the stated induction without an unmentioned boundary assumption. The three leading edges use input coefficients5,2,1. All displayed finite Local facts respect the original four conjuncts: coefficient bound, low carry, high carry, 和 emitted pair sum.

`actual_triple` establishes the forward coefficient-word history `mirror(uHalf) -> mirror(tHalf) -> mirror(rHalf) -> mirror(qHalf)`. The argument order of `ActualFiber` is target first, predecessor second. Its existing definition includes zero final carry 和 exact `Agent8.stepWord` equality. Adjacent transitions share the literal intermediate words; the proof does not select independent existential intermediate rows.

`canonical_triple` adds positive original predecessor heads1,2,5 through `canonical_membership`. `third_inverse_not_small` retains the literal17 in every `uTail`. `same_width` proves exactly `8*j+10` for all four mirrored words. The recursive length argument is linear arithmetic after the literal list definitions unfold. No likely API or tactic failure was found statically; only actual compilation can settle elaboration.

## Mathematical scope

This is an unbounded family of even mirrored coefficient histories at widths `8*j+10`. The word `Cycle` in the module name does not establish a temporal cycle. The source supplies no ordinary integer realization, actual196 membership, full1000 clock, palindrome assertion, or all-time invariant. It cannot by itself refute an integer-history statement with additional numerical or clock hypotheses.

## Accepted dependency provenance

The five-module transitive mathematical closure is ActualWords, WordBridge, PathCounts, InverseFibers, 和 PeriodObstructions. The independent manifest review rehashed every source, object, 和 trace from:

`/workspace/scratch/4b38b451f007/p196_nonfull_b/dependency_recovery/cache/lean`

All five sources match the original full report at commit `92af573a93dc23479019fd189ca711318fb086a1`. For every module, `SHA256(toolchain_text || olean_bytes || trace_bytes)` equals its original accepted replay key. The complete object total is3519176 bytes. The original report SHA256 is `8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d`; the machine-readable review records the exact actual report hash, manifest hash, file hashes, 和 keys.

An earlier inspection found the owner-local five `.olean` objects under `8614d5bda595/p196/lean/.lake/build/lib/lean`. Their object bytes are identical to the accepted objects, but their `.trace` bytes differ. Consequently none of those five local object/trace pairs matches the original92af replay key. The owner intake explicitly claims source identity only. This was a provenance gap, not a mathematical failure. Recovering the exact original triples from the separate cache resolves it without editing traces or replaying an accepted proof.

## Remaining verification boundary

Fresh strict compilation, official replay of the emitted object, 和 imported type/axiom audits for the five new endpoints remain with the authorized executor. Prior dependency acceptance is reused under exact provenance; this review does not claim canonical integration or P196 resolution.
