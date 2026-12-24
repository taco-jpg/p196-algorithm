# Native22 scope 和 frontier status addendum

**2026-12-24. The frozen frontier ledger remains byte-identical.** This note clarifies the exact Native22 implication 和 records two later acceptance updates. Complete signatures, source hashes, evidence classifications, 和 retained paths are in [scope.json](scope.json) 和 [source_signatures.md](source_signatures.md).

## 1. Exact downstream result of a Native22 refutation

The strongest located accepted downstream consumer gives a **lower bound on the size of an invariant DFA**. It does not exclude an actual first-palindrome family.

In namespace `Agent104.DFASafety.DFAStatePadding`, the existing theorem is:

```lean
theorem twenty_three_of_no_dfa22
    (href : ∀ R : DFA 22, Closed R → Safe R →
      R.accepts ⟨[7], some 18⟩ → False)
    {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 23 ≤ N
```

Its source SHA256 is `b99bbcfaab0515b600f3dbd0dbac3ba2015810e9af94f920212672b2b5842753`, at [immutable source46709ada](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/DFAStatePadding.lean). The [formalization map](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/reports/research/Actual196DFAStatePadding/README.md) identifies the original accepted receipt at `5edea033ad98afa524aae8eb06ec28d995153e7c`: one selected module, one fresh replay, ten endpoint audits. This inspection read the source 和 acceptance documentation; it did not repeat those gates.

`Closed` quantifies over every original admissible full coefficient word 和 its actual `nextColumns`/`nextWidth` successor. `Safe` excludes the original `BadWord` predicate on every accepted admissible word. The seed is literally `⟨[7], some 18⟩`. Thus the theorem concerns full-language invariant DFAs, with state count preserved under the original definitions. [Definitions](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean).

### Remaining concrete CNF premises

The accepted generic bridge is `Agent104.DFASafety.NativeCNF.numeric_cnf_sat_of_checked_rules`:

```lean
theorem numeric_cnf_sat_of_checked_rules {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (f : Facts) (hf : FactsSound M f)
    (rs : List (Rule N)) (hcheck : rs.all (Rule.check f) = true)
    (cnf : Std.Sat.CNF Nat) (label : Nat → Atom N)
    (heq : cnf.relabel label = rs.map Rule.clause) :
    ∃ assignment : Nat → Bool, Std.Sat.CNF.Sat assignment cnf
```

[Exact source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseRules.lean), SHA256 `6f44b2758bf4327c47a3905a84ea984732d97b53ff251bfa93819be3fb62baad`; [accepted scope documentation](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/reports/research/NativeCNFClauseCompleteness/README.md).

For the original selected22 instance, this still requires the concrete finite facts, successful checks of the complete selected rule list, 和 equality of the **entire ordered relabelled CNF** with those rules. `FactsSound` separately requires every positive, negative, implication, required-prefix-label, 和 forbidden-prefix-label assertion. Membership checks, hashes, counts, or a partial clause projection do not discharge those assertions or the whole-list equality. The generic theorem has no implicit actual196 seed premise; the concrete seed/sample/anchor facts must be supplied from the original model.

Starting from `compactCore` additionally needs an accepted exact compact-to-original transfer. The archived [Checked.lean](https://github.com/taco-jpg/p196-algorithm/blob/e686b6a93c411bddbe807b4f51da0db75adf23de/lean/P196/FoldedDFAMonitor/Native22Refutation/Checked.lean) states `core_relabel_exact` 和 `selectedCore_unsat`, but its recovered packet explicitly records failed compilation with no acceptance. Its source hash is `463bb9a3de28bb958fe8dc7a26d889161482c6de89d06ab02b48b2434ea7738d`. The [packet documentation](https://github.com/taco-jpg/p196-algorithm/blob/e686b6a93c411bddbe807b4f51da0db75adf23de/reports/research/Actual196Native22Refutation/README.md) keeps the original-DFA-to-selected-CNF implication separate. No accepted complete compact transfer was located in this bounded inspection.

With those instance premises, `selectedCore` UNSAT excludes every original22-state closed/safe seed-accepting DFA; `twenty_three_of_no_dfa22` then supplies `23 ≤ N`. A completed finite refutation alone does not yet supply that model-to-CNF implication.

### The existing P196 consumer requires a positive witness

`Agent104.DFASafety.checkBooleanCertificate196_sound` concludes `Lychrel196.Decimal196Conjecture` from a concrete `B`, `raw`, 和 `rb` satisfying:

```lean
checkBooleanCertificate196 B raw rb = true
```

[Exact source](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/Actual196Certificate.lean), SHA256 `f0c93ce68b677345495c2f287c9c6a7a17734b665d1e88314362377d58b0b645`. The accepted `exists_boolean_certificate_iff` equates such a witness with a closed/safe seed-accepting DFA at the same state count; it asserts neither existence. [Canonical equivalence](https://github.com/taco-jpg/p196-algorithm/blob/46709adaf956489187c3854b4c4370ed0cc55297/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean).

UNSAT supplies no passing witness. No stronger accepted UNSAT-to-P196 or UNSAT-to-actual-first-hit consumer was located in the inspected `FoldedDFAMonitor` sources, Native22 sources, archived Checked packet, 和 their exact documentation. This is a bounded source finding, not a repository-wide nonexistence claim. Managers79 和84 retain their separate direct-history/physical-gap audits.

## 2. Donor20087 is now accepted

The pending-donor statement in frozen `frontier.json` is superseded. Researcher59’s unchanged `SavedRup20040_20103Local37` source now has the actual original successful receipt:

| Binding | Exact value |
|---|---|
| Source SHA256 | `b90164d8f265c04db94ef14e383333101bd30246681c302c198ab26ee08b257e` |
| Accepted object SHA256 | `3c2fd1b3ef1a595c820dbf8828cd0b75d6a74a53a5d444d27eac4f86d90e2cb5` |
| Receipt SHA256 | `cd4921af36a4a313d173dabaaaf52e1fa7e1a65e16630cb07e38f5fa58683f83` |
| Original execution | [Run51655661840](https://github.com/taco-jpg/p196-algorithm/actions/runs/51655661840), job159672276444, head `33bf53166abcba78a21510dbd82abb2f932c26e0` |
| Original artifact | [17796199487](https://github.com/taco-jpg/p196-algorithm/actions/runs/51655661840/artifacts/17796199487),50974948 bytes, SHA256 `61e2a6cfe419e45604f7fedb0ea90478fb2cd49068bcf24cda0f1a76757bc5b8` |

The recovered source/object bytes 和 all three original stage-log hashes match the receipt. Strict compile, official same-object replay, 和 imported audit each exited0;132 distinct endpoints were audited. `Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20087Direct.saved_local_unsat` is explicitly present with only `propext` 和 `Quot.sound`.

The exact receipt 和 stage logs are retained under this note’s `evidence/` directory. This was a read-only binding inspection: no new extraction,50MB archive rehash, proof replay, or historical dependency re-audit. The old independent acceptance-report bytes were not recovered; the actual original gate receipt, source, object, 和 stage logs were available.

**The836 later endpoints remain uncompiled.** Accepted20087 supplies their dependency; it does not accept the Local256, GlobalBindings515, or Global65 consumers.

## 3. Stationary rank completion supersedes the running status

**Owner-reported acceptance, Serotine1936:** researcher5 reports all200 continuation targets/207 endpoints passed, with56 prior pairs reused, at [562b5548](https://github.com/taco-jpg/p196-algorithm/commit/562b55481033c84a502b604869606ed896037f56), source `166cf83d7efb55562122d201d8449ee8d36156b7`, run51652895996/job159663063423. The reported `StationaryTripleCore` object is `b0c8067fc0bc8f2e3e4a246c57aa92f067b67be8b423456da2eb5b2bdb0dc084`; receipt prefix `3dcd3cac`; reported axioms only `propext` 和 `Quot.sound`. This note did not independently fetch that receipt.

`StationaryTripleCore.finite_path_in_saved_core` now places every position with `2≤t` 和 `t+6≤T` on the same coherent finite **original Step** path/phase in the saved159 core, without row-check or numeric-rank premises. `infinite_path_eventually_in_saved_core` covers every `t≥2` on the same infinite Step path. The frozen ledger’s “graph-edge conditions/final consumer still running” statement is therefore superseded by this qualified owner report.

This remains a result about the stationary relaxation. It asserts no persistent physical realization, actual196 first-hit exclusion, or P196 verdict.

## Execution 和 preservation

The two frozen ledger hashes remain `b8c8e94c…` 和 `ba101455…`. No frozen file, mathematical source, or controller was edited. The existing734 gate’s sole executor is researcher22 under event1955; the proposed separate hosted734 route was withdrawn before launch. This addendum requests no new gate or sharding.
