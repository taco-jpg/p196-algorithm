# P196 — the 196 reverse-and-add problem

**P196 remains unresolved.** The repository contains exact Lean results, paper proofs, computations and failed approaches. No accepted all-time decimal certificate in the current research establishes a decimal Lychrel number, and no result proves that the particular orbit of 196 avoids every palindrome.

The ordinary operation is `n → n + reverse_decimal(n)`: `196 → 887 → 1675 → 7436 → …`. Two questions must stay separate: whether **196** ever reaches a palindrome, and whether **some** decimal Lychrel number exists. A witness to the second question need not answer the first.

**Verified source scope at `7b16b676`:** **6,862 active Lean modules**, **562 groups**, **12,248 endpoint registrations** 和 **11,651 distinct names** are covered by completed exact-source compilation, official kernel replay 和 endpoint-axiom evidence. The [completed binding](docs/audit/publication_current_binding.json) extends the independently audited 6,858-module union with four native vendor/clause sources. The [full active report](docs/audit/active_full_92af_verification.json) covers the preceding 6,784-module tree. Concrete finite CNF transfer, the separate numeric LEFT5 draft 和 historical archive compilation retain their documented limits. Later additions require separate reconciliation.

**Preserved research intake:** the [latest ledger](docs/audit/publication_current_sources.json) accounts for all 27 further upstream files through `7b16b676`; the [90-file structural-cap ledger](docs/audit/concurrent_publication_sources.json), [nine-file ledger](docs/audit/publication_tail_sources.json), [18-file ledger](docs/audit/latest_publication_sources.json) 和 earlier preservation records remain intact. The current catalog accounts for the integrated source tree.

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
| Check that every pre-organization file and content change is accounted for | [Preservation record](docs/PRESERVATION.md) |
| Inspect saved run manifests, checkpoint consistency and repaired reproduction paths | [Checkpoint audit](docs/CHECKPOINTS.md) |

Current counts come from the [generated catalog summary](docs/catalog/summary.json), rather than manually maintained estimates. Registry groups, Lean files, endpoint registrations and distinct mathematical results are different units. A group may reuse another group's modules or endpoints.

## What the main research establishes

| Research family | Established contribution | What it does not yet supply |
| --- | --- | --- |
| W20 complete-pair support | One actual outer/inner block pair preserves every field through the existing physical-carry/charge support calculation. [Verified report](reports/W20PairedEndSupport.md). | A cap or an unconditional cut without the stated table-membership 和 mask-fit premises. |
| W20/scalar complete assembly | Every original accepted 240-row cap yields a complete raw return with reserve gain 3 和 ordinary all-time safety at reserve 1. [Verified report](reports/W20Assembly.md). | An accepted cap, an unconditional decimal Lychrel seed, or a conclusion about 196. |
| Actual orbit of 196 | Prefix exclusions, finite initial nonpalindromicity, residue obstructions and digit-sum growth. [Details](docs/RESEARCH_GUIDE.md#1-results-directly-about-196). | Palindrome avoidance at every time for every remaining prefix. |
| Return-certificate frameworks | Exact implications from accepted physical template cycles to all-time ordinary reverse-and-add orbits. [Details](docs/RESEARCH_GUIDE.md#2-sound-certificate-formats). | An accepted decimal instance of those implications. |
| Neutral-wire and fixed-template obstructions | Scoped impossibility results that rule out particular previously searched families. [Details](docs/RESEARCH_GUIDE.md#3-neutral-wire-and-fixed-template-obstructions). | A global impossibility theorem for decimal Lychrel numbers. |
| Lattice/exterior/centre research | Reachability reductions, bounded and all-period exclusions, and precise remaining physical-centre obligations. [Details](docs/RESEARCH_GUIDE.md#4-period-8-lattices-centres-and-exterior-searches). | A complete compatible repeated return. |
| X07 renewals | Constructive parameter-uniform ordinary returns, exact rigidity and nonrestart results. [Details](docs/RESEARCH_GUIDE.md#5-x07-exact-renewals). | An indefinitely repeatable nondepleting composition. |
| N76 / N152 / N228 assemblies | Conditional accepted-seam-to-ordinary-orbit bridges, necessary constraints and normalization lemmas. [Details](docs/RESEARCH_GUIDE.md#6-n76-n152-and-n228-moving-wall-assemblies). | One fully accepted seam family, including the last-to-first edge. |
| Uniform finite caps | Exact cap gluing, converse, automatic-width 和 charge interfaces; an all-width exclusion for the uniform-zero family. [Current scope](docs/CURRENT_STATE.md#integrated-finite-cap-construction-和-actual-196-observations). | A compatible accepted nonzero cap pair; no decimal witness is supplied. |
| Actual-196 observation methods | Exact collisions refute specified classifiers; the original Closed/Safe folded-word invariant accepting the actual 196 seed requires at least 21 total DFA states. [Observation contribution](reports/research/Actual196ObservationObstructions/README.md); [state bound](reports/research/Actual196TwentyOneStateLowerBound/README.md). | A stronger complete orbit argument; the comparison integers are not asserted to be orbit members. |
| V3 refills and P8 insertion shields | Exact physical continuation, scoped return obstructions and parameter-uniform reductions. [V3](docs/RESEARCH_GUIDE.md#11-v3-junctions-actual-ports-and-refill); [P8](docs/RESEARCH_GUIDE.md#12-p8-insertion-and-sharp-shields). | An indefinitely renewable source domain or the required complete returning centre. |
| W20 full-row constraints 和 scalar gauge | Checked [alternating charge](reports/W20Charge.md), [mass balance](reports/W20ScalarT240Mass.md), 和 [unrestricted-width scalar-start equivalence](reports/W20ScalarGauge.md). | A complete accepted cap; fixed-width equivalence is not supplied by the width-increasing gauge. |
| W20/scalar T240 outer heads | Exact necessary head constraints for the original 240-edge physical cap, including a coupled exclusion of the phase-26 defect in each lap. [Physical proof map](reports/W20ScalarT240.md); [verified limits of the weaker three-column test](reports/W20OuterTriple.md). | A complete accepted cap, justified column removal, or a decimal return witness. |
| Arithmetic and paper conversions | Exact supporting theorems and documented partial or complete statement mappings. [Details](docs/RESEARCH_GUIDE.md#7-general-arithmetic-and-paper-proof-conversion). | Automatic coverage of every computation or incidental claim in a paper. |

In particular, the N228 construction remains **conditional on actual first-228 acceptance**. The compatible scalar cycle and congruence conditions do not prove that its seam exists. The N152 reachability theorem separates that route from the orbit of 196: accepted N152 seed orbits are disjoint from 196's orbit. The checked [rec0 return results](reports/P8ReturnReachability.md) likewise separate every complete T160 rec0-return seed from 196, 和 derive a necessary 240-step clock for a protected rec0 return whose orbit intersects 196. They also give exact numerical-return 和 executable per-seed finite-trajectory certificate interfaces. The checked [T240 shield](reports/P8SharpShield240.md) reduces its complete reference target from reserve 240 to 11 for the same centre; a complete returning centre is still missing. See the exact statements in the [current checkpoint](docs/CURRENT_STATE.md).

## How to interpret status

- **Registered Lean result:** exact declarations and hypotheses are specified in the endpoint registry. The [verification record](docs/VERIFICATION.md) separately states what was compiled, replayed and axiom-audited.
- **Registered draft:** formal source retained from earlier research, explicitly marked as a draft. Compilation does not constitute independent review of its relevance or exposition.
- **Partial formalization:** only the identified subset of a source has a confirmed Lean correspondence. Additional counts, numerical controls or stronger paper claims remain separate.
- **Paper proof / computation:** preserve the stated assumptions, finite bounds and reproduction instructions. Neither label alone establishes a Lean theorem.
- **Conjecture / failed approach / historical checkpoint:** retain the original scope and date. A failed route can contain useful proved obstructions; a timed-out search is undecided.

The existing [paper source inventory](reports/PaperProofCoverage.md), [legacy statement audit](reports/PaperProofLegacyAudit.md), [recent audit](reports/PaperProofRecentAudit.md), [automaton audit](reports/PaperProofAutomatonAudit.md), [adjacent-transfer coverage](reports/PaperAdjacentTransferCountsCoverage.md) and [interval-preimage coverage](reports/PaperIntervalPreimageCoverage.md) feed the same backlog, alongside the maintained [curated source reviews](docs/catalog/coverage_annotations.json). A matching filename or a link to a Lean project is a navigation hint, not proof that every sentence in a report has been formalized. The catalog preserves exact qualifications and unresolved statements alongside confirmed correspondences.

## Repository structure

| Location | Responsibility |
| --- | --- |
| `lean/P196/` | Active formal source, foundations and explicitly marked draft families. Stable module paths preserve imports. |
| `lean/registry.json`, `lean/registry.d/` | Canonical result contracts: scope, modules, roots and endpoints. |
| `results/` | Short scoped result notes. |
| `reports/` | Paper proofs, detailed explanations, semantic coverage audits and research reports. |
| `calculation/` | Reproduction programs, data, computational evidence and immutable releases. |
| `sprint/` | Historical sprint packages with their original relative paths. |
| `docs/` | Current navigation, checkpoint, generated catalogs and marked historical coordination records. |
| `tools/` | Verification and index maintenance. |

The [legacy results narrative](RESULTS.md) preserves earlier theorem statements and explanations. The complete current registry view is generated in [RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md). The [file catalog](docs/catalog/files.csv) accounts for every current source file; [compressed archive member records](docs/catalog/archives.csv.gz) additionally account for content inside releases. The [maintenance guide](docs/MAINTENANCE.md) explains how the catalog, curated coverage and verification evidence stay synchronized.

## Verify and maintain

Requirements: Python 3, Git and the pinned Lean 4.19.0 toolchain. The Lean project does not require Mathlib.

```bash
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py
```

The Lean verifier checks active source rules, builds the project, replays built declarations with `lean4checker`, and audits registered endpoints against the allowed axioms. A full fresh build can be expensive. Its success applies to active registered sources, not automatically to the immutable archive packages or old Git tags.

For a change, regenerate the indexes and check the affected Lean dependency closure:

```bash
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py --changed origin/main
```

A result explicitly labeled **changed-only** is not a full-build pass. Changes to verification policy, the verifier, the toolchain or Lake configuration force the full gate even when `--changed` was requested. The verification record must identify the actual scope and retain incomplete or failed outcomes. All unique historical research stays recoverable through current sources, frozen releases or the [documented archive tags](ARCHIVE.md).

The [organizational audit](docs/audit/ORGANIZATION_2026-12-23.md) records the
independent preservation review, tested code consolidations, recovered replay
scripts, and the separate status of archived Lean sources. These records do not
upgrade finite computations or unresolved paper mappings to proved results.
