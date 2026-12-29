# Input-only guard certificates for decimal 196

**P196 is open.** This research checkpoint proves equivalence of two finite checks for the same guard and learner, and gives a conditional reduction for an arbitrary independently proved guard. It supplies no passing learner. The sources stay outside the active build pending integration review.

## What changes for a search

Let `G` be a K-state DFA with a proof that it accepts the literal seed ([7], some 18) and is closed under the physical decimal update. Let `M` be an N-state learner. Require safety on their intersection. For closure, store one input state of G and two states of M, beside the transducer state. Each terminal tests G and M on the input center and tests M after the optional extra output letter. The independent closure proof for G supplies its output test. These assumptions alone do not allow dropping the input guard or the guard part of safety. The six-state application below proves extra coverage.

For each transducer state this uses K·N² relation entries instead of the direct product's K²·N². When a guard proof is already available the 30-state filter from [PR 509](https://github.com/taco-jpg/p196-algorithm/pull/509) therefore reduces the dense closure relation by a factor of 30. A separate finite guard proof, if needed, uses K² entries per transducer state and can be reused across learners. No timing improvement or sparse reachable-state count is inferred. The safety rows still refer to all K·N product states. This is an interface for the [current-mask search](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171715835), with no assumed C++ decoding or quotient behavior.

## Exact mathematical scope

Except for the three provider sources, all theorem names are in `Fusion196.Relative`. The imported [terminal saturation](../../../lean/P196/FoldedDFAMonitor/TerminalSaturation/Least.lean), [Horn completeness](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean), [Boolean completeness](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean) and [actual seed soundness](../../../lean/P196/FoldedDFAMonitor/Actual196Certificate.lean) are unchanged.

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

## One safety bit per intersection state

The [closed-language lemma](https://github.com/taco-jpg/p196-algorithm/blob/2ad0ace66bc236a9481a8fe637a59337a1771cf8/research/checkpoints/incoming-alias-196/LowSafety.lean) proves that the exceptional 0/11 case has a successor with every coefficient at most 4. A closed language avoiding all-low inputs therefore avoids both original bad patterns. This inference requires actual closure. We import `Fusion196.Incoming.closed_safe_iff_low` from the checked object without rebuilding it.

[LowPropagation](LowPropagation.lean.in) proves `closed_safe_iff_low_check`. The safety witness marks just the states accessible after a positive first pair in 1 through 9 and further letters in 0 through 9, or an overapproximation closed under those letters. At a marked state, exclude absent center and the doubled centers 0, 2, 4, 6 and 8. At the start, before reading any pair, exclude only 2, 4, 6 and 8. A return to the start after one or more pairs is subject to both checks. Completeness uses the accepted `monitor_product_terminal` on the start and low monitor modes.

[LowCertificate](LowCertificate.lean.in) derives the needed closure from the sparse buckets. `guarded_low_iff` preserves the same canonical product for a fixed mask and `low_completion_iff` handles some shared learner mask. `checkAllLow_sound` includes the independent guard rows and implies the literal decimal 196 conjecture. No guard closure or guard seed is silently inferred from learner acceptance.

For these two modules set LOW_PROVIDER to a separate directory containing the [checked LowSafety source and object](https://github.com/taco-jpg/p196-algorithm/tree/2ad0ace66bc236a9481a8fe637a59337a1771cf8/research/checkpoints/incoming-alias-196). The exact object can be restored using the command below in that directory. The replay script verifies its digest before use.

```sh
base64 -d LowSafety.olean.xz.b64 | xz -dc > LowSafety.olean
```

## Six-state guard with one safety bit per learner state

[LowProjection](LowProjection.lean.in) identifies when all low paths through a guard are accepted. Its invariant includes all possible low centers. A product low witness projects to a learner witness by existential quantification over covered guard states. Lifting the witness back works for an arbitrary guard. The projection requires coverage and does not apply automatically to a guard rejecting some short low words.

[Filter18Certificate](Filter18Certificate.lean.in) applies the lemma to the [six-state filter](https://github.com/taco-jpg/p196-algorithm/tree/b87abfefb06a12bb51e30252ce2343573190a677/research/checkpoints/seed18-image/guard). The filter admits every folded word with coefficients below 18 and thus both original forbidden patterns. Consequently `Safe (cross filter18 M) ↔ Safe M` without assuming closure. The check uses N safety bits and an input-only closure witness. For a fixed learner, `check18_iff` is equivalent to the canonical product certificate. For variable learner terminals, `check18_completion_iff` is equivalent to separation by guarded edges. The mask being varied is the learner mask shared across guard states.

[Filter18Width](Filter18Width.lean.in) uses the [physical row reduction](https://github.com/taco-jpg/p196-algorithm/tree/b7c0c752249cf02e62e820f7801dd00a0774acac/research/checkpoints/physical-width-196) without changing the center or optional extra output letter. The theorem `relative_edge_below` preserves the exact source and target learner cells. The theorem `check18_dense_iff` gives all three conditions for the same N-state learner.

* Preserve learner acceptance for each admissible input of width strictly below 552N² accepted by both filter and learner. Test its actual successor even when its width reaches the bound.
* Require learner safety through width 2N+1 inclusive, including the exceptional 0/11 pattern.
* Accept the original seed in the learner.

The first compile attempt for Filter18Certificate selected a P196 root without the width-support import. The [attempt log](evidence/attempts/Filter18Certificate1/compile.log) records the error. All subsequent runs use a single combined P196 provider root whose 29 original objects agree byte for byte, plus five checked main imports. The first queued Filter18Width job was interrupted before it started compilation. The exact same source passed after the restart.

For independent reproduction, put Seed18Ports, Seed18Orbit and Seed18Guard objects into SEED_PROVIDER. The [two supporting modules](https://github.com/taco-jpg/p196-algorithm/tree/b87abfefb06a12bb51e30252ce2343573190a677/research/checkpoints/seed18-image) and the guard are pinned to the same tree. Decode their base64 XZ files and decompress them to .olean. Put ShortTrace, PrefixTransport, PhysicalRows and ForbiddenRows from the [width evidence bundle](https://github.com/taco-jpg/p196-algorithm/blob/b7c0c752249cf02e62e820f7801dd00a0774acac/research/checkpoints/physical-width-196/evidence.tar.gz) into WIDTH_PROVIDER. Use absolute paths for these variables. The script checks the seven object identities before reuse.

## Sharper physical closure bound

[Filter18Sharp](Filter18Sharp.lean.in) proves that the same closure condition suffices at every width **strictly below 120N²+4**. The earlier 552N² estimate is a direct use of the dense theorem. The safety limit remains inclusive at 2N+1.

Along the prefixes of one physical row, mode 0 occurs initially. There is at most one visit to the two watch modes combined. Once the guard enters either absorbing mode it stays there, so only the terminal mode and the even-tracking mode need full sets of learner state pairs. After the initial index the overflow bit is fixed. In the tracking mode, overflow is one, the preceding input is even and the delayed digit has the same parity as the high carry. The checked transducer counts are 40 plus 20 states on an overflowing row and 4 plus 0 on a nonoverflowing row.

`filter18_short_row` retains both input cells and the learner output cell on a witness of width below 120N²+4 for a growing source and below 8N²+4 otherwise. This even applies to source rows rejected by the guard. The statement imposes no extra overflow condition on the shortened witness. `check18_sparse_iff` gives the fixed-mask criterion and `filter18_width_completion_iff` allows a shared learner mask. `filter18_width_sound` yields the original decimal 196 conjecture conditional on those finite checks. No candidate satisfying them has been exhibited. The [first diagnostics](evidence/attempts/Filter18Sharp1/compile.log) document the corrected integer conversion and the redundant arithmetic step.

## A checker indexed by 90 carry and guard pairs

[Filter18TagPlan](Filter18TagPlan.lean.in) proves a general rule for omitting unused entries. The support must include every start and propagate along every transducer edge unless the new guard state is dead. A dead state must remain dead and reject every center. Expansion assigns the universal relation to dead states and the empty relation to other omitted pairs. In the other direction, restriction reads just the tagged indices from a passing full witness.

[Filter18Ninety](Filter18Ninety.lean.in) constructs the exact support. There are two initial entries, eight entries among the four started states without overflow, and two entries for each of the forty started states with overflow. On the latter, one entry is the clear guard mode. The other is determined by the delayed digit parity and high carry. The proof checks propagation against `Table.edge_sound` and the literal transition.

* `Rows90 N` is a table indexed by Fin 90 and Fin N, each entry a list of learner output states. The unrestricted product had 46×6 possible carry and guard pairs. This is an upper bound on the required indices, with no minimality claim.
* `check90_iff_check18` preserves the exact learner and low bit vector. Only the auxiliary lists change. `check90_iff` and `check90_completion_iff` cover fixed and variable shared masks.
* `check90_physical_iff` gives the sharper physical criterion, and `check90_sound` retains the original conjecture as its conditional conclusion.

## The universal finite-state question

[Filter18Routes](Filter18Routes.lean.in) gives two equivalent forms of the proposed statement that no finite original DFA is simultaneously closed, safe and accepting the literal seed. The proof establishes **equivalences only**. Neither side of the universal question has been settled.

1. `no_finite_iff_check90` rules out any passing 90-index certificate exactly when the universal statement holds. An original N-state solution gives a passing N-state learner inside the filter. In the other direction a passing learner supplies an original DFA on 6N states. This is why the unrestricted quantifier over sizes matters.
2. `no_finite_iff_short_conflicts` requires a conflict for **every** N-state transition table. Start at the learner cell of ([7], some 18). Follow fewer than 11N guarded edges without repeating a cell. Each edge may choose an admissible representative of width below 120N²+4 that passes filter18. Its true physical successor determines the next cell. The last cell must admit a forbidden representative of width at most 2N+1.

Here each cell contains the learner state and the full optional center. Different incoming and outgoing representatives can share a cell. This is not evidence of a palindrome on the actual 196 trajectory. `conflict18_iff_no_mask` varies the learner finals with the transition graph fixed. The first source attempt had a binder syntax error, preserved in the [diagnostic](evidence/attempts/Filter18Routes1/compile.log).

## Conflicts at arbitrarily large widths

[Filter18Tail](Filter18Tail.lean.in) joins an exact, finite collection of early folded words to a guarded tail language via a product with a width counter. The early collection is closed up to a specified last word, with safety checked on every earlier word. For the tail only, a learner must separate the last word from bad cells on guard-admitted rows of at least the chosen width. The two parts may overlap in width.

[Filter18Cofinal](Filter18Cofinal.lean.in) calls an arc cofinal if its given two cells arise from guarded physical inputs of arbitrarily large width. The bad-cell test similarly requires arbitrarily large forbidden representatives. At a sufficiently large cutoff these tests coincide with asking for any one representative above the cutoff. The first proof of stabilization uses finiteness of the set of cells.

[Filter18Eventually](Filter18Eventually.lean.in) specializes this to the literal orbit. `Clear196 t` means that steps 1 through t inclusive have no palindrome. For every N-state learner M, `no_finite_iff_eventual` asks that from some time onward, for every t with `Clear196 t`, the cell of the actual folded word at time t has a simple conflict with fewer than 11N cofinal arcs and a cofinal bad cell at its end. The theorem proves this statement for all learners equivalent to the original all-size DFA impossibility. `late_actual_failure` also gives the corresponding necessary condition at **every** clear t with each width at least the actual width at t, assuming impossibility. Conversely, `solution_of_late_escape` derives existence of a passing original finite DFA from a single fixed learner escaping the cofinal conflicts at arbitrarily late clear times. No such learner has been supplied. Cofinality allows gaps in widths. The physical representatives of successive arcs can be different even at a shared cell.

The three [provider sources](providers) are derived from [PR 535](https://github.com/taco-jpg/p196-algorithm/tree/e78b125a0bd8e810766dc9f1ad650938cb63b1b3/research/checkpoints/physical-width-196/variable). The PrefixBank source is the provider's compiled revision with fixes to index_hit and bank_recognizes. The original [command and hash record](evidence/PrefixBank/original-compile.json) matches that source and object. Only its pending checker replay and imported audit were run here. FoldFields is unchanged. OrbitBank preserves the successor fact before destructuring it, following the [first diagnostic](evidence/attempts/OrbitBank1/compile.log). These supporting declarations retain their original namespaces. The [first Filter18Eventually diagnostic](evidence/attempts/Filter18Eventually1/compile.log) records two missing reflexivity proofs.

For those modules also set JOIN_PROVIDER to an absolute directory containing DistantAlias, GuardedRows and ExactJoin from [PR 513](https://github.com/taco-jpg/p196-algorithm/tree/932fb4fc90d646b990b7976878b008b74fd811e0/research/checkpoints/actual196-exact-cell-joins/objects). From that objects directory use the following command.

```sh
for name in DistantAlias GuardedRows ExactJoin; do
  base64 -d "$name.olean.gz.b64" | gzip -dc > "$JOIN_PROVIDER/$name.olean"
done
```

## A single sample and finite width intervals

[Filter18Repeat](Filter18Repeat.lean.in) extracts a repeated segment within the first covering-list length of steps and proves both insertion and deletion, with the same positive change of pair count in either direction. [Filter18Reindex](Filter18Reindex.lean.in) generalizes the physical transport argument in [PR 535](https://github.com/taco-jpg/p196-algorithm/tree/b7c0c752249cf02e62e820f7801dd00a0774acac/research/checkpoints/physical-width-196) to these nonsimple walks. Its proof preserves both input observations, the output learner cell after the optional extra letter, and each of the two exact forbidden patterns for a bad input. The [first diagnostic](evidence/attempts/Filter18Reindex1/compile.log) records the namespace and local-width fixes.

[Filter18Window](Filter18Window.lean.in) replaces the existential stabilization cutoff. Take B = 120N² + 4 for guarded arcs and B = 2N + 2 for bad cells. Each of the following is equivalent for a fixed arc or cell and any W ≥ B.

1. There are arbitrarily large representative widths.
2. There is a witness at some width ≥ W.
3. There is a witness of width L with W ≤ L < W + B.

[Filter18ActualThreshold](Filter18ActualThreshold.lean.in) samples the true trajectory only once per size, at t = 480N² + 2. The checked inequality t + 11 ≤ 4 × actualWidth(t) implies actualWidth(t) ≥ 120N² + 4 by integrality. `no_finite_iff_sample` proves that impossibility of any original finite solution is equivalent to the following requirement for **every** N and transition table. If steps 1 through t have no palindrome, a simple conflict from the actual t cell exists with fewer than 11N arcs. Each arc has a witness in [120N² + 4, 240N² + 8) and the last cell has a forbidden witness in [2N + 2, 4N + 4). Representatives can switch at a shared learner cell.

`original_of_one_escape` and `decimal_of_one_escape` give the positive direction from a **single** clear time of actual width at least 120N² + 4 with no such conflict. The recovered original DFA may be larger than the learner. Its existence is nonconstructive. No example or universal obstruction was found here.

## Every switch can preserve exact length

[Filter18Regular](Filter18Regular.lean.in) proves **no_finite_iff_synchronized** for the literal original statement. It is equivalent to the following assertion for every N-state table M. From the seed there is a route of fewer than H physical steps to a forbidden representative. At every step the chosen input must have the **same pair count, terminal state and center** as the previous output. It must be admissible and accepted by filter18. Its actual update produces the next word. The chosen last forbidden representative must likewise preserve count, state and center. A step can leave pair count unchanged or increase it by one. The route may change representatives at every switch. It supplies no conclusion about a palindrome on the real trajectory.

For this theorem take p = (60N² + 2)!, S = 120(pN)² + 4 and H = 8S + 11pN. This horizon is explicit and impractically large. Its purpose is to remove both length mismatches and a quantifier over unknown path lengths.

1. [Filter18Period](Filter18Period.lean.in) proves that a chosen repeated segment can be inserted any number of times. All possible segment lengths divide p. Output pair count changes by exactly the change in input pair count because the center fixes the width parity and a step changes width by at most one.
2. [Filter18Clock](Filter18Clock.lean.in) augments the learner with the count modulo p. Lifting uses the original N-state learner to find the repeat. This avoids a circular dependence on p. The lifted output retains the larger product cell including the residue and center.
3. [Filter18Sync](Filter18Sync.lean.in) takes a cofinal conflict on pN states and chooses each witness in [S, 2S). This is possible for forbidden witnesses as well. The resulting pair count is less than S. Starting with at least S pairs the actual count never shrinks. At each switch the modular equality therefore allows lifting to the exact current count. The synchronized conflict has fewer than 11pN physical steps from every sufficiently wide clear time, assuming original impossibility.
4. [Filter18Regular](Filter18Regular.lean.in) prepends the literal orbit up to time 8S. If the prefix already has a palindrome, take the true path to the earlier forbidden word. This removes the clear-prefix condition from the final seed equivalence. The [first](evidence/attempts/Filter18Period1/compile.log) and [second](evidence/attempts/Filter18Period2/compile.log) diagnostics record a reserved binder, case splits and a name correction.

An immediate consequence is **regularize_count**. A fixed finite transition table may use an arbitrary acceptance predicate P(count, cell), with no periodicity or regularity premise. If it accepts the seed, preserves acceptance on every admissible input and rejects both forbidden patterns, some original finite DFA is closed, safe and accepts the seed. This existence theorem preserves neither the size nor a chosen language. It rules out gaining a positive solution solely by unrestricted count-dependent masks. `decimal_of_sync_escape` gives a positive conditional conclusion if a single learner has no synchronized route before the explicit horizon. Neither this premise nor the universal obstruction has been established.

## Evidence and reproduction

Base `24312e308a8bac32b6d3105f1531c98e688690c3`. The active tree's [accepted source record](../../../docs/VERIFICATION.md) covers the imports. The fresh environment required the 29 imported objects to be built once with Lake. No accepted dependency was kernel-replayed here. All 30 modules were compiled with Lean 4.19.0 (6caaee842e94), including the original PrefixBank compile preserved above. Official lean4checker v4.19.0 (`e11f65c651edd58d68ba260015d2bfde5102cd7f`) replayed each corresponding object. Fresh imports checked 201 endpoint types and axiom sets, all contained in propext, Classical.choice and Quot.sound. Original stdout, timings, compressed objects, source hashes and exact declarations are under [evidence](evidence/receipt.json). All three stages exited zero for every listed proof. Those runs are separate from any main-tree integration gates.

With the pinned Lean and checker, use the following from the repository root. The Lake command is unnecessary with matching prebuilt dependencies. Set CHECKER to the absolute path of the pinned checker. The replay script works in an isolated temporary directory and compares the imported declarations with the recorded axiom sets.

```sh
(cd lean && lake build P196.FoldedDFAMonitor.NativeEncodingCompleteness.CanonicalCertificate P196.FoldedDFAMonitor.TerminalSaturation.Least P196.Agent105InverseBoundaries.Agent105WidthSupport9df76b P196.Agent105InverseBoundaries.Agent105CrossWidth9df76b P196.Drafts.Agent12FixedTarget.FixedTarget)
bash research/checkpoints/relative-guard-196/replay.sh
```
