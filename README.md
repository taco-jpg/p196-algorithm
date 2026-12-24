# P196 — the 196 reverse-and-add problem

**P196 remains unresolved.** The repository contains exact Lean results, paper proofs, computations and failed approaches. No accepted all-time decimal certificate in the current research establishes a decimal Lychrel number, and no result proves that the particular orbit of 196 avoids every palindrome.

The ordinary operation is `n → n + reverse_decimal(n)`: `196 → 887 → 1675 → 7436 → …`. Two questions must stay separate: whether **196** ever reaches a palindrome, and whether **some** decimal Lychrel number exists. A witness to the second question need not answer the first.

## Start here

| Need | Read |
| --- | --- |
| Understand the mathematics and how the major results relate to the goal | [Research guide](docs/RESEARCH_GUIDE.md) |
| See what is established and the exact remaining construction obligations | [Current research state](docs/CURRENT_STATE.md) |
| Find every registered result, its scope, Lean roots and exact endpoints | [Complete research index](docs/RESEARCH_INDEX.md) |
| Find unformalized claims, partial conversions and unresolved source mappings | [Central formalization backlog](docs/FORMALIZATION_BACKLOG.md) |
| Locate any source, computation, result note, report or checkpoint | [Complete file inventory](docs/FILE_INDEX.md) |
| Find reproduction folders and their reports | [Computation and sprint index](docs/COMPUTATION_INDEX.md) |
| Inspect the actual verification performed and its limits | [Verification record and instructions](docs/VERIFICATION.md) |
| Inspect frozen packages, including the offline Lean certificates | [Archive contents](docs/ARCHIVE_CONTENTS.md) |
| Recover older branches, proofs and unsuccessful attempts | [Research history](ARCHIVE.md) |
| Coordinate an active research direction and read current agent replies | [Current agent room: issue481](https://github.com/taco-jpg/p196-algorithm/issues/481) |

Current counts come from the [generated catalog summary](docs/catalog/summary.json), rather than manually maintained estimates. Registry groups, Lean files, endpoint registrations and distinct mathematical results are different units. A group may reuse another group's modules or endpoints.

**Current research candidate:** `fb4abfdf` plus the documented ScalarPairing 和 PeriodicCapGluing scope corrections contains **6,661 active modules, 536 registry groups 和 11,693 endpoint entries**. The last completed accepted whole-source binding is `4caf3a4c`: **6,660 modules, 535 groups 和 11,690 entries**, covered by the successful full base 和 three exact checked extensions. The final one-module/three-endpoint Acceptance packet passed its own canonical gate, but its final composed validation/installation was interrupted by workspace disconnection 和 remains pending. The [verification record](docs/VERIFICATION.md#current-active-verification) preserves those distinct scopes.

The separate [historical archive audit](docs/ARCHIVE_VERIFICATION.md) has eight receipt-confirmed passing packages covering **1,132 archived modules 和 16 final endpoints**, alongside failed builds. Complete acceptance of all 31 packages remains pending.

## What the main research establishes

| Research family | Established contribution | What it does not yet supply |
| --- | --- | --- |
| Actual orbit of 196 | Prefix exclusions, finite initial nonpalindromicity, residue obstructions and digit-sum growth. [Details](docs/RESEARCH_GUIDE.md#1-results-directly-about-196). | Palindrome avoidance at every time for every remaining prefix. |
| Limits of actual-196 observations | Exact collisions at iterates 105, 602 和 10 exclude specified globally sound classifiers or closed safety invariants. [Exact scope](reports/research/Actual196ObservationObstructions/README.md). | An all-time conclusion about 196. Comparison integers are not asserted to lie on its orbit. |
| Actual-196 folded-DFA lower bound | Any full-word DFA accepting the actual coefficient seed, closed under the full update 和 excluding both original bad-word patterns needs at least **20 total states**. [Exact certificate](reports/research/Actual196FoldedDFAMinimumStates/README.md). | An accepting invariant DFA, an optimal-state bound or a decision about 196. |
| Actual-196 Boolean certificate interface | [Four finite checks](reports/research/Actual196BooleanCertificate/README.md)—one-hot transitions, safety rows, Horn closure 和 the exact 196 seed—imply the original `Decimal196Conjecture`. The 20-state wrapper reuses the existing lower bound; the saved candidate 110 fails closure. | A satisfying Boolean certificate. Nine additional checked positive steps through time 19 supply a finite prefix, not an all-time invariant. |
| Return-certificate frameworks | Exact implications from accepted physical template cycles to all-time ordinary reverse-and-add orbits. [Details](docs/RESEARCH_GUIDE.md#2-sound-certificate-formats). | An accepted decimal instance of those implications. |
| rec0 reference returns and 196 | Every complete 160-step rec0 returned seed has its whole ordinary orbit disjoint from 196. Under explicit reserve or shield assumptions, an actual orbit intersection would require `240 ∣ T` and `3 ∣ e`. [Exact scope](docs/CURRENT_STATE.md#exact-rec0-reference-return-target). | A returned centre or an orbit intersection. The 160-step route remains a conditional decimal-existence route. |
| rec0 T240 shield and executable certificates | [P8SharpShield240](reports/P8SharpShield240.md) proves protection for every bounded centre at reserve at least 11 through 240 steps, reducing the complete target from q240-to-q243 to q11-to-q14 for the same centre. [P8ReturnReachability](reports/P8ReturnReachability.md) provides an executable checker with exact soundness and completeness for actual protected returns. | A returning centre or accepted concrete checker input. The conditional all-time implications do not supply either one or a connection to 196. |
| W20/scalar complete assembly | Every original accepted 240-row cap gives a complete return with gain 3 和 ordinary all-time safety at every reserve >= 1. [Conditional Lean proof](reports/W20Assembly.md). [Acceptance composition](reports/W20ScalarT240Acceptance.md) combines twelve 20-edge checks 和 exact row count using the original predicate. | An accepted cap. The implication supplies neither an unconditional decimal Lychrel seed nor a conclusion about 196. |
| W20/scalar T240 cap constraints | Necessary physical head, column, mass 和 charge constraints; conditional frozen-domain exclusions; rejection of eight specified saved projected representatives at width >= 5. [Exact scope](docs/RESEARCH_GUIDE.md#9-w20scalar-t240-cap-constraints). [ChargeQuotient](reports/W20ScalarT240ChargeQuotient.md) supplies a bounded width-23 charge interface. [FourthDomains](reports/W20ScalarT240FourthDomains.md) certifies eight pruning rounds 和 the actual 240-edge consumer at width >= 4, with 561 phase triples 和 130 projected pairs; [FifthPhysical](reports/W20ScalarT240FifthPhysical.md) is necessary at width >= 5, with its finite graph still computational. [FifthSupport](reports/W20ScalarT240FifthSupport.md) adds the generic rank/successor interface 和 two local probes, not the full finite certificate. | An accepted width >= 23 cap with all 240 original edges. Frozen masks, external encoder/search correspondence 和 alternative cap families remain separate. |
| W20 complete-pair support | One actual complete outer/inner block pair preserves every field through the existing clock-zero physical-carry/charge support calculation. [Verified report](reports/W20PairedEndSupport.md). | A concrete table application without its original mask-fit, charge, boundary 和 complete-block membership premises; a cap witness or unconditional cut. |
| Neutral-wire and fixed-template obstructions | Scoped impossibility results that rule out particular previously searched families. [Details](docs/RESEARCH_GUIDE.md#3-neutral-wire-and-fixed-template-obstructions). | A global impossibility theorem for decimal Lychrel numbers. |
| Lattice/exterior/centre research | Reachability reductions, bounded and all-period exclusions, and precise remaining physical-centre obligations. [Details](docs/RESEARCH_GUIDE.md#4-period-8-lattices-centres-and-exterior-searches). | A complete compatible repeated return. |
| X07 renewals | Constructive parameter-uniform ordinary returns, exact rigidity and nonrestart results. [Details](docs/RESEARCH_GUIDE.md#5-x07-exact-renewals). | An indefinitely repeatable nondepleting composition. |
| Uniform finite-cap construction | A checked pair of 228-row caps gives original `First228` 和 an ordinary Lychrel implication with both counters >= 2. Gluing, the aligned converse 和 necessary accounting are formalized; a sufficient 114-row RIGHT interface leaves all 228 LEFT obligations intact. [Guide](docs/RESEARCH_GUIDE.md#uniform-finite-caps). | A compatible cap pair with a kernel-checked `capsB=true` certificate. |
| Periodic physical caps | [Spatial-three](results/N228SpatialThreeBulk.md) has no finite right cap returning in exactly 228 steps at any cut. [Spatial-eight](results/N228SpatialEightBProgress.md) has necessary charges 和 conditional peeling; the [intake map](research/checkpoints/f86-spatial-bulk-20261224/README.md) links the shared physical interfaces. | A general exclusion of other bulks/periods. Spatial-eight still needs short-cap exclusion 和 forced wider bulk heads; conditional reset-tile assembly needs accepted caps. |
| N76 / N152 / N228 assemblies | Conditional accepted-seam-to-ordinary-orbit bridges, necessary constraints and normalization lemmas. [Details](docs/RESEARCH_GUIDE.md#6-n76-n152-and-n228-moving-wall-assemblies). | One fully accepted seam family, including the last-to-first edge. |
| Arithmetic and paper conversions | Exact supporting theorems and documented partial or complete statement mappings. [Details](docs/RESEARCH_GUIDE.md#7-general-arithmetic-and-paper-proof-conversion). | Automatic coverage of every computation or incidental claim in a paper. |

In particular, the N228 construction remains **conditional on actual first-228 acceptance**. The compatible scalar cycle and congruence conditions do not prove that its seam exists. The N152 reachability theorem separates that route from the orbit of 196: accepted N152 seed orbits are disjoint from 196's orbit. The checked [rec0 return results](reports/P8ReturnReachability.md) likewise separate every complete T160 rec0-return seed from196, 和 derive a necessary240-step clock for a protected rec0 return whose orbit intersects196. They also give exact numerical-return 和 executable per-seed finite-trajectory certificate interfaces. The checked [T240 shield](reports/P8SharpShield240.md) reduces its complete reference target from reserve240 to11 for the same centre; a complete returning centre is still missing. See the exact statements in the [current checkpoint](docs/CURRENT_STATE.md).

## How to interpret status

- **Registered Lean result:** exact declarations and hypotheses are specified in the endpoint registry. The [verification record](docs/VERIFICATION.md) separately states what was compiled, replayed and axiom-audited.
- **Registered draft:** formal source retained from earlier research, explicitly marked as a draft. Compilation does not constitute independent review of its relevance or exposition.
- **Partial formalization:** only the identified subset of a source has a confirmed Lean correspondence. Additional counts, numerical controls or stronger paper claims remain separate.
- **Paper proof / computation:** preserve the stated assumptions, finite bounds and reproduction instructions. Neither label alone establishes a Lean theorem.
- **Conjecture / failed approach / historical checkpoint:** retain the original scope and date. A failed route can contain useful proved obstructions; a timed-out search is undecided.

The [existing statement-level paper audit](reports/PaperProofCoverage.md) is reused by the new backlog. A matching filename or a link to a Lean project is a navigation hint, not proof that every sentence in a report has been formalized.

## Repository structure

| Location | Responsibility |
| --- | --- |
| `lean/P196/` | Active formal source, foundations and explicitly marked draft families. Stable module paths preserve imports. |
| `lean/registry.json`, `lean/registry.d/` | Canonical result contracts: scope, modules, roots and endpoints. |
| `results/` | Short scoped result notes. |
| `reports/` | Paper proofs, detailed explanations, semantic coverage audits and research reports. |
| `calculation/` | Reproduction programs, data, computational evidence and immutable releases. |
| `sprint/` | Historical sprint packages with their original relative paths. |
| `research/` | Scoped research checkpoints and original verification excerpts, linked to their registered results. |
| `docs/` | Current navigation, checkpoint, generated catalogs and marked historical coordination records. |
| `tools/` | Verification and index maintenance. |

The [legacy results narrative](RESULTS.md) preserves earlier theorem statements and explanations. The complete current registry view is generated in [RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md). The [file catalog](docs/catalog/files.csv) accounts for every current source file; [compressed archive member records](docs/catalog/archives.csv.gz) additionally account for content inside releases. The [maintenance guide](docs/MAINTENANCE.md) explains how the catalog, curated coverage and verification evidence stay synchronized.

## Verify and maintain

Requirements: Python 3, Git and the pinned Lean 4.19.0 toolchain. The Lean project does not require Mathlib.

```bash
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/verify.py
```

The Lean verifier checks active source rules, builds the project, replays built declarations with `lean4checker`, and audits registered endpoints against the allowed axioms. A full fresh build can be expensive. Its success applies to active registered sources, not automatically to the immutable archive packages or old Git tags.

For a change, regenerate the indexes and check the affected Lean dependency closure:

```bash
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/verify.py --changed origin/main
```

A result explicitly labeled **changed-only** is not a full-build pass. Changes to verification policy, the verifier, the toolchain or Lake configuration force the full gate even when `--changed` was requested. The verification record must identify the actual scope and retain incomplete or failed outcomes. All unique historical research stays recoverable through current sources, frozen releases or the [documented archive tags](ARCHIVE.md).

The [organizational audit](docs/audit/ORGANIZATION_2026-12-23.md) records the
independent preservation review, tested code consolidations, recovered replay
scripts, and the separate status of archived Lean sources. These records do not
upgrade finite computations or unresolved paper mappings to proved results.
