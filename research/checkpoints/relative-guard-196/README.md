# Input-only guard certificates for decimal 196

**P196 is open.** This research checkpoint proves equivalence of two finite checks for the same guard and learner, and gives a conditional reduction for an arbitrary independently proved guard. It supplies no passing learner. The sources stay outside the active build pending integration review.

## What changes for a search

Let `G` be a K-state DFA with a proof that it accepts the literal seed ([7], some 18) and is closed under the physical decimal update. Let `M` be an N-state learner. Require safety on their intersection. For closure, store one input state of G and two states of M, beside the transducer state. Each terminal tests G and M on the input center and tests M after the optional extra output letter. The independent closure proof for G supplies its output test. Dropping G from **both** sides or dropping it from the safety condition is unjustified.

For each transducer state this uses K·N² relation entries instead of the direct product's K²·N². When a guard proof is already available the 30-state filter from [PR 509](https://github.com/taco-jpg/p196-algorithm/pull/509) therefore reduces the dense closure relation by a factor of 30. A separate finite guard proof, if needed, uses K² entries per transducer state and can be reused across learners. No timing improvement or sparse reachable-state count is inferred. The safety rows still refer to all K·N product states. This is an interface for the [current-mask search](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171715835), with no assumed C++ decoding or quotient behavior.

## Exact mathematical scope

All theorem names are in `Fusion196.Relative`. The imported [terminal saturation](../../../lean/P196/FoldedDFAMonitor/TerminalSaturation/Least.lean), [Horn completeness](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean), [Boolean completeness](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean) and [actual seed soundness](../../../lean/P196/FoldedDFAMonitor/Actual196Certificate.lean) are unchanged.

- [RelativeMask](RelativeMask.lean.in) defines the guarded relation on learner cells. Every edge and forbidden cell uses one admissible physical input satisfying the whole guard. `completion_iff_separated` characterizes existence of a shared learner mask by disjointness of required and forbidden cells. `decimal_of_separated` needs an independent proof of guard stability and that disjointness. It works for nonregular predicates too. This statement leaves their implementation open.
- [RelativeProduct](RelativeProduct.lean.in) uses the product index g·N + a. `product_completion_iff` is an iff for the original Boolean checker on that precise product. The learner's final mask is independent of g. No converse for arbitrary product masks is asserted.
- [InputGuardHorn](InputGuardHorn.lean.in) proves `project_horn` by existentially forgetting the output guard state and `restore_horn` by intersecting the reduced rows with an independent guard witness. `preserves_iff_checked` handles the actual 0/1 starts, literal table edges, optional terminal letter and output center. It uses the all-width canonical closure equivalence.
- [InputCertificate](InputCertificate.lean.in) proves `reduced_iff_canonical` for a fixed mask, `reduced_completion_iff` for some shared mask and `checkBoth_sound` for the finite check that includes the guard rows. The target is `Lychrel196.Decimal196Conjecture` via the original `checkBooleanCertificate196_sound`.

Joining abstract edges at a cell can switch physical representatives. An abstract conflict defeats the relevant mask class, with no inference that a palindrome occurs on the actual orbit. The guard is tested on each edge's own input. A proof that one representative in that cell was reachable does not license a different input.

## Sparse positive rows

The follow-up retains exactly the same predicates and mask on [the first checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/4909c25e396a1b682b5201f633950669d8c60979). These three modules were also checked independently.

- [DirectSafety](DirectSafety.lean.in) proves `direct_eq_original` for every raw safety witness. For each state, monitor state and permitted input letter, use the unique actual successor. This removes the inner scan across all K·N potential target states. It keeps the four monitor states and all original terminal slots.
- [BucketHorn](BucketHorn.lean.in) stores asserted learner output states in a list for each transducer state, guard input and learner input. `buckets_eq_dense` and `dense_eq_buckets` prove both conversions for **each witness**. Missing start or step entries fail the corresponding test. Duplicates do not affect membership. The implementation uses linear list membership, so dense cases can be expensive.
- [SparseCertificate](SparseCertificate.lean.in) combines the reductions. `sparse_iff_canonical` and `sparse_completion_iff` retain the original fixed-mask and variable-mask conclusions. `checkSparse_sound` still requires independent guard closure and literal seed acceptance. It provides no successful instance.

The first checkpoint's unchanged main checks passed for catalog generation and verification, documentation language, preservation, references, and changed-only verification (zero active targets). The first historical audit lacked the pinned revisions in a shallow clone. With the historical Git objects supplied read-only it passed all 11,445 records. The [gate summary](evidence/first-checks.log) records both outcomes. The independent Lean receipts provide the verification of these off-build modules. Regenerated main catalogs are reserved for coordinated integration.

## Evidence and reproduction

Base `24312e308a8bac32b6d3105f1531c98e688690c3`. The active tree's [accepted source record](../../../docs/VERIFICATION.md) covers the imports. The fresh environment required the 29 imported objects to be built once with Lake. No accepted dependency was kernel-replayed here. Lean 4.19.0 (6caaee842e94) compiled all seven new modules. Official lean4checker v4.19.0 (`e11f65c651edd58d68ba260015d2bfde5102cd7f`) replayed each corresponding object. Fresh imports checked 48 endpoint types and axiom sets, all contained in propext, Classical.choice and Quot.sound. Original stdout, timings, compressed objects, source hashes and exact declarations are under [evidence](evidence/receipt.json). All three stages exited zero for every listed proof. Those runs are separate from any main-tree integration gates.

With the pinned Lean and checker, use the following from the repository root. The Lake command is unnecessary with matching prebuilt dependencies. Set CHECKER to the absolute path of the pinned checker. The replay script works in an isolated temporary directory and compares the imported declarations with the recorded axiom sets.

```sh
(cd lean && lake build P196.FoldedDFAMonitor.NativeEncodingCompleteness.CanonicalCertificate P196.FoldedDFAMonitor.TerminalSaturation.Least)
bash research/checkpoints/relative-guard-196/replay.sh
```
