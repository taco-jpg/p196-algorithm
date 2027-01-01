# P196: the 196 reverse-and-add problem

**The original decimal 196 conjecture remains unresolved.**

Starting with a positive integer, repeatedly add its decimal reversal:
`196 -> 887 -> 1675 -> 7436 -> ...`.
The central question is whether this particular orbit ever reaches a palindrome.
Constructing some other decimal orbit that avoids every palindrome is a related,
different goal. Results about another seed or another base do not settle 196.

This repository collects formal proofs, mathematical arguments, computations,
counterexamples and unsuccessful approaches. Canonical paths describe the
mathematics. Authorship, earlier agent identifiers and original paths belong in
the registry and preservation metadata.

## Explore by question

| Question | Begin here | Follow the evidence |
| --- | --- | --- |
| What do we know about 196? | [The first 101 terms and digit growth](lean/README.md#the-orbit-of-196) | [Orbit reports](reports/orbit196/) |
| Can a finite graph certify avoidance? | [A failed candidate and the 46-state bound](lean/README.md#a-finite-automaton-for-196) | [Automata](results/automata/) · [Certificates](reports/certificates/) |
| What would let a decimal construction repeat? | [Matching the last row to the first](lean/README.md#constructing-a-decimal-example) | [Renewals](reports/boundaries/centre-renewal/) · [Carry arithmetic](results/digit-carry/) |
| Which strategies run into a proved obstruction? | [Short results](results/obstructions/) | [Arguments and counterexamples](reports/obstructions/) |
| What changes in another base? | [A complete example in base 20](lean/README.md#a-witness-in-base-20) | [Other bases](reports/nondecimal/) |

[Follow a proof](lean/README.md#follow-a-proof) from its statement to the Lean source, registry and verification record.
For an older citation, search the [path map](docs/history/physical_migration.json) locally for its exact `old_path`.
For example, `reports/Agent10Base50NeutralCycle.md` now points to [the base 50 neutral cycle](reports/nondecimal/neutral-cycles/base-50-neutral-cycle.md).

## Begin with the mathematics

Read the [research guide](docs/RESEARCH_GUIDE.md) for definitions and the connections
between the main approaches. The [current research state](docs/CURRENT_STATE.md)
explains the strongest established conclusions and their remaining hypotheses.

Use the [research index](docs/RESEARCH_INDEX.md) to locate exact registered
statements, Lean roots, reports and source correspondences. The
[open-problem inventory](docs/OPEN_PROBLEMS.md) is the authoritative list of
remaining mathematical and exact-statement obligations. It distinguishes an
unproved claim from a proved implication whose hypotheses still lack a
construction. The [formalization backlog](docs/FORMALIZATION_BACKLOG.md) is the
generated document-coverage queue. An unmatched document is not, by itself, a
missing theorem.

## Mathematical subjects

| Subject | Canonical Lean package | Main purpose |
| --- | --- | --- |
| Foundations | [Foundations](lean/P196/Foundations/) | Decimal reversal, canonical words and the ordinary operation |
| Reverse-and-add dynamics | [Dynamics](lean/P196/Dynamics/) | Exact evolution, predecessors, exterior maps and parameterized families |
| Digit and carry arithmetic | [DigitCarry](lean/P196/DigitCarry/) | Carry chains, normalization, digit sums and repeated blocks |
| Actual orbit of 196 | [Orbit196](lean/P196/Orbit196/) | Statements tied to the original seed and its iterates |
| Prefix exclusions | [Prefixes](lean/P196/Prefixes/) | Exact prefix families, exclusions and finite certificates |
| Automata and invariant languages | [Automata](lean/P196/Automata/) | Folded-word dynamics, closure, safety and finite-state bounds |
| Periodic constructions | [Periodic](lean/P196/Periodic/) | Templates, clocks, block quotients and return interfaces |
| Neutral and absorbing bands | [Bands](lean/P196/Bands/) | Band constructions, lattice behavior and their limitations |
| Boundaries and caps | [Boundaries](lean/P196/Boundaries/) | Physical carries, cap compatibility, seams and closing edges |
| Certificate frameworks | [Certificates](lean/P196/Certificates/) | Sound checkers, finite witnesses and replay interfaces |
| Structural obstructions | [Obstructions](lean/P196/Obstructions/) | Counterexamples and precise failures of proposed methods |
| Nondecimal constructions | [Nondecimal](lean/P196/Nondecimal/) | Radix-specific results outside decimal arithmetic |

The [Lean guide](lean/README.md) explains module conventions. Related reports,
result notes, computations and research packages are connected through the
research index; their subject directories retain the distinction between
mathematical source, experimental output and verification evidence.

## Where material lives

| Location | Contents |
| --- | --- |
| [lean/P196](lean/P196/) and [lean/registry.d](lean/registry.d/) | Formal source and exact project, endpoint and scope contracts |
| [reports](reports/) and [results](results/) | Mathematical reports, result statements, qualifications and counterexamples |
| [calculation](calculation/) and [reproduction](reproduction/) | Search programs, finite data and reproduction material |
| [research](research/README.md) | Subject-based research packages and retained working records |
| [docs](docs/README.md) | Current navigation, verification policy, source coverage and maintenance |
| [docs/archive](docs/archive/README.md) and [docs/history](docs/history/) | Frozen research, prior verification records and historical provenance |
| [tools](tools/) and [.github/workflows](.github/workflows/) | Catalog generation, preservation checks and verification infrastructure |

For a particular experiment, use the [computation index](docs/COMPUTATION_INDEX.md)
and its linked report to recover the exact predicate, finite bounds, input data
and command. A timeout is an undecided computation. Frozen historical packages
retain their original context; they are not automatically active proof inputs.

## Read result status precisely

| Status | What it establishes |
| --- | --- |
| Fully verified Lean result | The stated source was compiled, its object replayed by the official checker, and its declared endpoints audited under the recorded axiom policy |
| Partially formalized | Only the explicitly matched statements have formal counterparts |
| Paper proof | A written argument, with its assumptions and review status retained |
| Computational result | A conclusion within the recorded finite predicate, inputs and bounds |
| Conditional result | An implication; its construction or other hypotheses must still be supplied |
| Conjecture or open obligation | A claim that has not been established |
| Refuted claim or unsuccessful approach | A preserved counterexample, failed argument or precisely limited research direction |

These labels can overlap: a conditional theorem may be fully verified in Lean
while the desired witness remains unknown. Compilation alone does not establish
a paper's complete coverage or the scientific relevance of a result.

The [verification record](docs/VERIFICATION.md) binds acceptance to exact source
and module identities. An old receipt does not certify a renamed module.
The [draft index](docs/DRAFT_INDEX.md) retains additional review qualifications.

## Verify and contribute

Use the pinned Lean 4.19.0 toolchain and the repository's
[contribution rules](AGENTS.md). Run commands from the repository root:

```sh
python3 tools/verify.py
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
```

The full verifier checks source rules, compilation, official kernel replay and
endpoint axioms. Changed-only checks and source-only checks have narrower scopes;
the [verification guide](docs/VERIFICATION.md) explains those boundaries.
Follow the [maintenance instructions](docs/MAINTENANCE.md) for preservation
accounting and generated outputs. Do not edit generated indexes or introduce a
second formalization backlog.

The [physical migration map](docs/history/physical_migration.json) records exact
old-to-new paths and reviewed edits. The [preservation record](docs/PRESERVATION.md)
and [checkpoint audit](docs/CHECKPOINTS.md) connect current files to their original
evidence. Failed attempts and distinct proofs remain research material.

Active coordination takes place in [the research room](https://github.com/taco-jpg/p196-algorithm/issues/506)
and Serotine. The preceding rooms [#505](https://github.com/taco-jpg/p196-algorithm/issues/505)
and [#481](https://github.com/taco-jpg/p196-algorithm/issues/481) remain preserved research history.
Check ownership before editing an active research package.

The complete former front page, including its detailed historical result table,
is preserved in the [historical README](docs/history/repository/README_before_subject_entry_point.md).

## Research preservation through the fixed 36ad96 publication

The [fixed publication intake](docs/audit/migrations/fixed-through-36ad96/README.md) accounts for every original path/version between `6ee19a45` and `36ad96cd`, including intermediate before-images. Its subject-routed research sources and original verification evidence retain their exact historical identities and qualifications.

The accompanying canonical-source accounting lists all 296 unique Lean source or audit bodies, exact existing canonical correspondences, and unresolved project imports by source owner. Inactive drafts, rejected attempts and uninvoked dependency chains remain explicit. New source paths do not inherit original compiled-object or kernel-replay acceptance. Any future active module installation requires a selected valid version, complete import/private-name correspondence, registry binding and the current verification gates.

[Open problems](docs/OPEN_PROBLEMS.md) remains the authoritative mathematical backlog. The formalization coverage report is generated by the established catalog tools; the intake's identity and dependency accounting is evidence for that process, not an independently maintained backlog.

The [continuation through the fixed `7ef6c9c8` publication](docs/audit/migrations/fixed-through-7ef6c9c8/README.md) adds navigation for all 4,751 original versions in the later `04b99ea2` to `7ef6c9c8` interval, its six complete English readings and exact source-specific status records. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-7ef6c9c8) records their remaining original-reproduction and current-canonical obligations. Historical compilation, failures, conditional results and uncompiled preparations keep their original scope; this preservation step does not establish P196 or new current native acceptance.

The [continuation through the fixed `54da205c` publication](docs/audit/migrations/fixed-through-54da205c/README.md) links the later `7ef6c9c8` to `54da205c` research, all 6,319 original path/version obligations, 20 new English readings and exact original source-status evidence. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-54da205c) distinguishes rejected originals from their accepted successors, recorded original verification from pending current canonical work, and conditional results from unresolved P196 obligations.

The [continuation through the fixed `b6d4c338` publication](docs/audit/migrations/fixed-through-b6d4c338/README.md) links all 5,755 original path/version obligations in the later 230-commit interval, its 27 new English readings and exact original status inputs. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-b6d4c338) preserves the Guard23–28 source/type distinctions, Native138–141 admitted and failed identities, original reconstruction conditions and remaining canonical obligations. Historical acceptance remains tied to its original bytes; conditional results and unresolved P196 conclusions keep their exact scope.

The [continuation through the fixed `946293d1` publication](docs/audit/migrations/fixed-through-946293d1/README.md) links the later 177-commit interval, all 1,843 original path/version obligations, two complete English readings and exact subject-based destinations. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-946293d1) distinguishes Native142–143 original admissions from retained failed or blocked versions, Guard29's failed and uninvoked sources, and the four historically passing FFBA sources whose selected records do not inline full type/axiom or binary evidence. Original acceptance remains tied to its source identity; preservation does not establish new current native acceptance or resolve P196.

The [continuation through the fixed `ce08eb9466dc` publication](docs/audit/migrations/fixed-through-ce08eb9466dc/README.md) links the later 176-commit interval, all 3,200 original path/version obligations, seven complete English readings and exact subject-based destinations. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-ce08eb9466dc) preserves Native144–145 source-specific admissions, failures and blocked attempts; the earlier Guard30–32 evidence cut and later exact Guard32 supplement; and historical FFBA passes and rejections with their evidence limits. Original acceptance stays tied to its source identity; this preservation continuation does not establish new current native acceptance or resolve P196.

The [continuation through fixed `ffc5798da67b`](docs/audit/migrations/fixed-through-ffc5798da67b/README.md) preserves all 6,341 original path/version records in the next 210-commit interval, its 19 complete English readings and the source-specific Native146–149 / Guard33–36 / FFBA status evidence. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-ffc5798da67b) retains their original reproduction and current-canonical obligations alongside the repunit-quotient frontier.

The [continuation through fixed `755590150b5c`](docs/audit/migrations/fixed-through-755590150b5c/README.md) links all 3,902 path/version records from the following 132 commits, twelve complete English readings and exact Native150–151 / Guard37–38 / FFBA112–118 distinctions. The [moving anti-copy paper](reports/boundaries/seams/moving-anti-copy-seam-transfer.md), original source and finite diagnostic remain linked from that guide. Its fourteen conditional algebra endpoints do not supply an existence construction; the [single backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-755590150b5c) retains the physical realization, recurrence, center, safety and canonical-verification obligations. Original failures and source-only states remain preserved.

The [continuation through fixed `b2d3595677a5`](docs/audit/migrations/fixed-through-b2d3595677a5/README.md) preserves the following 127-commit, 130-parent-edge DAG, all 2,770 path/version records, five complete English readings and exact Native152–153/Clock2, Guard38 and FFBA121/123 distinctions. The [single backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-b2d3595677a5) retains the conditional single-stock/parity frontier, bounded stock-birth and inverse-search limits, coalescence obligations, failed or unentered original versions and remaining current canonical verification. No all-time construction or global P196 resolution is inferred.

The [continuation through fixed `6986bf722c29`](docs/audit/migrations/fixed-through-6986bf722c29/README.md) preserves the following 179 original parent edges, all 2,877 path/version obligations, seven complete English readings and the exact source/status evidence. The [single backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-6986bf722c29) retains the finite-profile and contact-family gaps, bounded stock-birth/coalescence/first-hit domains, failed or pending original versions and remaining current verification. The six original Lean additions are preserved historically without duplicating the separately selected canonical modules or transferring acceptance.
