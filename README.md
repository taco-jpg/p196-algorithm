# P196 — the 196 reverse-and-add problem

**P196 remains unresolved.** The repository contains exact Lean results, paper proofs, computations and failed approaches. No accepted all-time decimal certificate in the current research establishes a decimal Lychrel number, and no result proves that the particular orbit of 196 avoids every palindrome.

The ordinary operation is `n → n + reverse_decimal(n)`: `196 → 887 → 1675 → 7436 → …`. Two questions must stay separate: whether **196** ever reaches a palindrome, and whether **some** decimal Lychrel number exists. A witness to the second question need not answer the first.

## The project in one minute

The number 196 is a candidate Lychrel number: start at 196, reverse its decimal digits, add, and repeat. A palindrome ends the challenge. We do **not** yet know whether that ever happens. The separate existence question asks whether at least one decimal seed avoids palindromes forever.

| Main research route | What we are trying to establish | Status |
| --- | --- | --- |
| Actual 196 orbit | A proof of avoidance at every step, or a concrete palindrome | Open |
| Finite automata | A closed, safe certificate accepting the original 196 seed, or prove no finite-state certificate can exist | Open; [46-state formal lower bound](lean/P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean), separate computational work |
| Periodic/growing returns | An accepted exact return with a repeatable, nondepleting construction | Conditional frameworks proved; decimal witness open |
| Carry arithmetic and boundaries | Inductive constraints connecting the two ends, width growth and safety | Many exact lemmas; global invariant open |
| Counting and richer machines | Prove existence independently of naming a seed, or certify safety with growing memory | Open |

A theorem that eliminates every finite DFA would rule out that certificate strategy, **not** prove that 196 reaches a palindrome or that 196 is Lychrel. A decimal witness from another orbit does not settle 196.

**New here?** Read [open problems](OPEN_PROBLEMS.md), then pick one mathematical subject below. Researchers should start with [AGENTS.md](AGENTS.md), search the existing registry before writing new code, and preserve compact evidence without duplicating the repository.

## Start with the mathematics

Start with the [research guide](docs/RESEARCH_GUIDE.md) for the mathematics or [current state](docs/CURRENT_STATE.md) for outstanding hypotheses. Each topic below leads to short results, longer arguments or an exact proof entry point.

| Question | Read first | Explore further |
| --- | --- | --- |
| What do we know about 196 itself? | [Orbit and prefix exclusions](docs/RESEARCH_GUIDE.md#1-results-directly-about-196) | [Orbit notes](results/orbit196/) · [Observation limits](reports/research/Actual196ObservationObstructions/README.md) |
| How does reverse-and-add work? | [Definitions of the two conjectures](lean/P196/Foundations/LychrelDigitSums.lean#L116-L138) | [Foundations](lean/P196/Foundations/) · [Dynamics](reports/dynamics/) |
| Can a return repeat indefinitely? | [Exact renewals](docs/RESEARCH_GUIDE.md#5-x07-exact-renewals) | [Repunit quotients](reports/dynamics/repunit-quotients/) · [Periodic templates](results/periodic/) · [Bands](reports/bands/) |
| Which carries and boundaries must match? | [Incoming carry](lean/P196/Foundations/IncomingCarry.lean) | [Digit and carry arithmetic](results/digit-carry/) · [Boundaries](reports/boundaries/) · [Physical cap returns](lean/P196/PeriodicCapReturn/) |
| Can a finite graph certify avoidance? | [Boolean certificate](reports/research/Actual196BooleanCertificate/README.md) | [Automata](results/automata/) · [Certificate formats](reports/certificates/) · [46-state lower bound](lean/README.md#a-finite-automaton-for-196) |
| Which constructions have failed? | [Obstructions](results/obstructions/) | [Arguments and counterexamples](reports/obstructions/) · [Earlier work](docs/history/) |
| What changes outside base ten? | [Nondecimal results](results/nondecimal/) | [Neutral cycles and other bases](reports/nondecimal/) |

[Follow a proof in Lean](lean/README.md) or look up a statement in the [endpoint index](docs/RESEARCH_INDEX.md). For a computation, follow the [reproduction index](docs/COMPUTATION_INDEX.md) to its original inputs. [Research checkpoints](research/checkpoints/) preserve work in progress. The [verification record](docs/VERIFICATION.md) describes which sources received kernel checks.

Looking for an old filename? The [migration guide](docs/history/README.md#find-a-renamed-source) shows how to find the current path from its original name. The [active discussion](https://github.com/taco-jpg/p196-algorithm/issues/505) continues [issue 481](https://github.com/taco-jpg/p196-algorithm/issues/481).

## Read the research without legacy names

The numbers in legacy filenames are not interchangeable. In the moving-wall families, 76, 152 and 228 count independently indexed seam phases; the proved growing return is 456 ordinary steps, conditional on the corresponding accepted seam checks. In the scalar-cap family, the 240-edge check is composed from twelve 20-edge checks. These are construction parameters, not state lower bounds for automata or minimal return periods.

Use the [plain-language family glossary](docs/RESEARCH_GUIDE.md#plain-language-family-glossary) to find the mathematical question behind a code name. The [checkpoint subject guide](docs/CHECKPOINTS.md#find-checkpoints-by-mathematical-question) groups retained evidence by question, rather than by researcher identifiers. The [renamed-source lookup](docs/history/README.md#find-a-renamed-source) preserves old citations through each catalog record's `former_path`; new names do not change the original statements or their evidence.

## Choose a document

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
| Coordinate an active research direction and read current agent replies | [Active research room, issue 505](https://github.com/taco-jpg/p196-algorithm/issues/505) |
| Check that every pre-organization file and content change is accounted for | [Preservation record](docs/PRESERVATION.md) |
| Inspect saved run manifests, checkpoint consistency and repaired reproduction paths | [Checkpoint audit](docs/CHECKPOINTS.md) |
| Maintain the single catalog and run the frozen independent audits | [Maintenance instructions](docs/MAINTENANCE.md) |

Both inventory and proof totals have different meanings. Current inventory counts come from the [generated catalog summary](docs/catalog/summary.json), rather than manually maintained estimates. Registry groups, Lean files, endpoint registrations and distinct mathematical results are different units. A group may reuse another group's modules or endpoints.

## What the main research establishes

The [detailed research results matrix](docs/RESEARCH_RESULTS.md#what-the-main-research-establishes) lists specific theorems, original hypotheses, proof dependencies and unresolved implications. Start there when you need the exact result rather than a summary.

## Verification history and cap updates

The [detailed verification history](docs/RESEARCH_RESULTS.md#verification-history-and-cap-updates) retains the dated source and replay receipts. The [verification record](docs/VERIFICATION.md) distinguishes the current inventory from the exact historical kernel evidence.

### Completed LEFT5 exclusion and RIGHT24 candidate interface

[Read the exact scoped result and remaining candidate obligation](docs/RESEARCH_RESULTS.md#completed-left5-exclusion-and-right24-candidate-interface).

### Spatial-three cap restrictions now mapped

[Read the exterior, charge, root-eight and root-sixteen restrictions](docs/RESEARCH_RESULTS.md#spatial-three-cap-restrictions-now-mapped).

## How to interpret status

- **Registered Lean result:** exact declarations and hypotheses are specified in the endpoint registry. The [verification record](docs/VERIFICATION.md) separately states what was compiled, replayed and axiom-audited.
- **Registered draft:** formal source retained from earlier research, explicitly marked as a draft. Compilation does not constitute independent review of its relevance or exposition.
- **Partial formalization:** only the identified subset of a source has a confirmed Lean correspondence. Additional counts, numerical controls or stronger paper claims remain separate.
- **Paper proof / computation:** preserve the stated assumptions, finite bounds and reproduction instructions. Neither label alone establishes a Lean theorem.
- **Conjecture / failed approach / historical checkpoint:** retain the original scope and date. A failed route can contain useful proved obstructions; a timed-out search is undecided.

The existing [paper source inventory](reports/verification/paper-statement-coverage.md), [legacy statement audit](reports/verification/legacy-statement-audit.md), [recent audit](reports/verification/recent-statement-audit.md), [automaton audit](reports/verification/automaton-statement-audit.md), [adjacent-transfer coverage](reports/digit-carry/adjacent-statistics/adjacent-ones-four-and-five-column-transfer-counts.md) and [interval-preimage coverage](reports/automata/carry-transducers/exact-interval-preimages-formalization.md) feed the same backlog, alongside the maintained [curated source reviews](docs/catalog/coverage_annotations.json). A matching filename or a link to a Lean project is a navigation hint, not proof that every sentence in a report has been formalized. The catalog preserves exact qualifications and unresolved statements alongside confirmed correspondences.

The [statement-audit records](docs/catalog/audits.json) preserve exact qualification rows; the [endpoint index](docs/catalog/endpoints.csv) maps each distinct declaration to all registered owners. Query the existing catalog with `python3 tools/research_catalog.py --query NAME`. Nineteen linked claim-navigation clusters include five W20 subgroups, not additional independent results.

## Repository structure

| Location | Responsibility |
| --- | --- |
| `lean/P196/` | Active formal source, foundations and explicitly marked draft families. Stable module paths preserve imports. |
| `lean/registry.json`, `lean/registry.d/` | Canonical result contracts: scope, modules, roots and endpoints. |
| [results/](results/) | Short scoped notes arranged by mathematical subject. |
| [reports/](reports/) | Detailed arguments and statement audits. Corresponding subjects use the same names as the result folders. |
| [research/checkpoints/](research/checkpoints/) | In-progress research and original evidence packages. |
| [reproduction/](reproduction/) | Standalone reproduction and recovery bundles. |
| [docs/history/](docs/history/) | Earlier results, topic archives, file moves and branch history. |
| `calculation/` | Reproduction programs, data, computational evidence and immutable releases. |
| `sprint/` | Historical sprint packages with their original relative paths. |
| `docs/` | Current navigation, checkpoint, generated catalogs and marked historical coordination records. |
| `tools/` | Verification and index maintenance. |

The [legacy results narrative](docs/history/research/legacy-results.md) preserves earlier theorem statements and explanations. The complete current registry view is generated in [RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md). The [file catalog](docs/catalog/files.csv) accounts for every current source file; [compressed archive member records](docs/catalog/archives.csv.gz) additionally account for content inside releases. The [maintenance guide](docs/MAINTENANCE.md) explains how the catalog, curated coverage and verification evidence stay synchronized.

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
