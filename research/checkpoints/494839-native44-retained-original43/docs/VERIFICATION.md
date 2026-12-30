# Verification evidence

## Active Lean source: verified at the audited revision

The active registered Lean source at commit
`83dc1c40f76e8377d287d416f95efc83adcfbbb8` has a successful full verification
receipt. The evidence is an existing scheduled CI run on **exactly the same Lean
source**, not a claim that every module was freshly rebuilt during the repository
organization session.

| Checked universe | Count |
| --- | ---: |
| Active Lean modules under `lean/P196/` | 6,387 |
| Registry project groups | 469 |
| Registered theorem endpoint entries audited | 10,671 |
| Distinct registered declaration names | 10,074 |
| Explicitly marked draft registry groups | 139 |
| Modules freshly kernel-replayed in the cited full run | 6 |
| Unchanged modules with previously accepted replay-ledger keys | 6,381 |

The [scheduled full run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827)
ran on 23 December 2026 at
`ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc`. Its
[verification job](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827/job/158795041951)
finished successfully. The log records repository rules passing, the complete Lake
build passing, kernel replay coverage of all 6,387 modules, all 10,671 registered
endpoints audited, and `ALL CHECKS PASSED` without a changed-only suffix.

This is the full scheduled workflow path. A green push job by itself is insufficient
evidence for a full rebuild: push jobs normally run only the changed closure.

## Why this receipt covers the audited revision

The [comparison from the full-run revision to the audited revision](https://github.com/taco-jpg/p196-algorithm/compare/ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc...83dc1c40f76e8377d287d416f95efc83adcfbbb8)
contains 12 commits and 58 changed paths. None changes `lean/`, `tools/`, or
`.github/`. The corresponding Git subtree object IDs are identical at both
revisions:

| Directory | Identical Git tree object |
| --- | --- |
| `lean/` | `e9d0015ef49c5b65206dd16d1008d5da22687efe` |
| `tools/` | `051564fb18a3011a980ac61e2856bec6345b57fa` |
| `.github/` | `21f05f6c9c07a94fdf25abb46c1409db55241045` |

The `lean/` tree includes the sources, registry, Lake configuration and pinned
toolchain. The identical `tools/` tree includes the verifier. This establishes
source identity rather than relying on similar filenames, unchanged file counts,
or an unsupported label in a report.

These subtree IDs compare the two pinned historical revisions above. The
organizational changes add `lean/README.md`, so the final `lean/` directory tree
has a different object ID even though the compilable proof files are unchanged.
The publication check therefore preserves and compares the actual proof inputs:
`lean/P196/`, `lean/registry.json`, `lean/registry.d/`, `lean/lakefile.toml`,
`lean/lake-manifest.json`, and `lean/lean-toolchain`. Documentation and catalog additions
are not treated as changes to theorem source. The local receipt records this
scope explicitly; it does not claim that the final whole-directory tree is
unchanged. The additional verification-tool improvements described below are
tested separately; the historical CI receipt does not claim to have executed
those later tool revisions.

The [push check at the audited revision](https://github.com/taco-jpg/p196-algorithm/actions/runs/51493454617)
also passed, but correctly reports zero changed Lean modules and zero endpoints
requiring a new audit. It supplements the earlier full receipt; it is not described
as a new full verification.

The original organizational receipt, source identities, exact log excerpts, and
scope limitations remain in [verification_evidence.json](verification_evidence.json).
Its statements about an unchanged verifier describe that earlier organizational
revision. The [detailed CI receipt](audit/lean_ci_verification.json) and the
[per-file mathematical input manifest](audit/lean_input_manifest.json) distinguish
that historical verifier from the added tooling. All 6,558 mathematical input files
are checked individually against the verified baseline; the unchanged source
claim does not depend on a count or a whole-directory tree containing new guides.

## Published organization commit: check completed

The organizational commit
[`6fb6ffa8b378fecffd07f5c43040991d804e7cc3`](https://github.com/taco-jpg/p196-algorithm/commit/6fb6ffa8b378fecffd07f5c43040991d804e7cc3)
was published successfully. Its
[push workflow](https://github.com/taco-jpg/p196-algorithm/actions/runs/51500180539)
and [verification job](https://github.com/taco-jpg/p196-algorithm/actions/runs/51500180539/job/159156613463)
both completed successfully. The continuation audit read the actual job log and
compared all the proof-input paths above, plus `tools/verify.py`, between
`83dc1c4` and `6fb6ffa`; none changed. Later verifier and shared lexical-helper
changes are covered by separate tooling tests and require their own full CI gate.

| Check in that publication run | Observed outcome |
| --- | --- |
| Generated research catalog | 11 indexes, 13,401 paths, 469 registered groups, 6,387 active Lean modules and 41,954 archive members; passed |
| Local Markdown references | 1,748 Markdown files and 5,895 local links; zero errors |
| U44 alert-checker regression suite | Passed |
| Active Lean source rules | 6,387 files and 469 projects; passed |
| Changed-source build and endpoint audit | Empty closure: zero changed modules and zero endpoints; passed as **changed-only** |

The reference checker reported 173 external links without checking them over the
network. These figures describe that pinned run, not future repository contents.
The full Lean evidence remains the earlier scheduled run described above. The
interrupted local attempt remains recorded as interrupted; successful publication
does not rewrite its outcome.

## What the verifier establishes

[tools/verify.py](../tools/verify.py) checks registration, missing or byte-identical
Lean sources, forbidden proof shortcuts, compilation, kernel replay with
`lean4checker`, and the axioms of every selected registered endpoint. The permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The replay ledger is content keyed: the pinned toolchain, the compiled `.olean`,
and the Lake trace contribute to a module's key. An unchanged previously accepted
key can be reused. Accordingly, the cited full run freshly replayed six modules
and reused 6,381 accepted keys. It did not rerun those 6,381 kernel replays from
scratch. The endpoint axiom audit covered all 10,671 endpoints in that full run.

Compilation and axiom checking do not constitute independent mathematical review
of a paper's interpretation of a theorem. A conditional theorem remains
conditional. A verified obstruction can rule out one mechanism without resolving
P196. See [CURRENT_STATE.md](CURRENT_STATE.md) for the research conclusions.
The 139 draft groups are explicitly unreviewed even though their sources pass the
same verification gates. Endpoint entries can repeat a declaration name, and
isolated draft modules can reuse namespaces; neither 10,671 entries nor 10,074
distinct names is a count of independently reviewed mathematical results.

## Reproduce the active checks

Requirements are Python 3 and the toolchain pinned in
[lean/lean-toolchain](../lean/lean-toolchain), currently Lean 4.19.0. The verifier
obtains `lean4checker` from the matching official tag when a checker has not already
been supplied. From the repository root:

```sh
python3 tools/verify.py
```

To save a report with separate rule, build, replay and endpoint outcomes:

```sh
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

To confirm only that the current proof inputs still match the recorded successful
CI run, use `python3 tools/check_lean_evidence.py`. This compares every recorded
input's bytes, rejects new or missing inputs, and explicitly reports that Lean was
not run. A separate source-policy check is available as
`python3 tools/verify.py --rules-only --report-json /tmp/p196-source-rules.json`.
That mode does not compile, replay or audit endpoints and is labeled accordingly.
A later registry metadata correction can change byte identity without changing a
Lean declaration. Such differences must be retained explicitly and checked by the
normal current CI gate; the historical manifest remains pinned. Source-identity
comparison is a diagnostic, not a condition that prevents verifying a newer revision.

For a machine with limited RAM, explicitly control parallelism:

```sh
LEAN_NUM_THREADS=1 KERNEL_REPLAY_JOBS=1 python3 tools/verify.py
```

`KERNEL_REPLAY_BATCH_SIZE=1` starts a fresh checker process for each module,
releasing its imported environments before the next certificate. The default is
25 modules per process. `KERNEL_REPLAY_CHUNK_SIZE` remains a compatibility alias;
if both names are set, their positive integer values must agree. Invalid or
conflicting values fail before compilation and are recorded in the JSON report.

For a documentation-only change that leaves proof source, registry, verification
inputs and policy intact, compare with the unchanged upstream base:

```sh
python3 tools/verify.py --changed origin/main
```

This still checks repository-wide source rules. It builds changed modules and
their importers and audits affected registry entries. With no proof-input or
registry change, the build and endpoint closure are empty. Such a result must remain
labeled **changed-only**. A fresh full build was started during the organizational
audit, then stopped after the exact-source successful full CI receipt was found;
that interrupted attempt is not used as verification evidence.

The earlier local publication attempt completed the repository-wide rules check
(`6387 Lean files, 469 projects, OK`), then was interrupted during a period of
severe shared-host load before a complete changed-only result was available.
It is recorded as **interrupted**, not passed, in the JSON receipt. The subsequent
GitHub push workflow passed at `6fb6ffa`, as recorded above, and has been assessed
separately from this local attempt. The successful full CI receipt above covers
the unchanged proof inputs at that published revision.

The later tooling audit also completed every active source rule, then stopped its
fresh full build after workspace storage was exhausted. Its
[local report](audit/lean_verification.json) remains **incomplete**. It is not a
second full-build receipt. The successful CI result and byte identity provide
the active mathematical evidence; local interruption is recorded separately.

## Verification-tool improvements and their checks

The integrated verifier preserves the full build, kernel replay and exact endpoint
axiom gates. It adds atomic JSON reports, explicit source-only mode, progress
messages and faster comment/string scanning with the same source-policy rules.
Reports keep incomplete or failed stages visible instead of implying a full pass.

[Regression evidence](audit/verifier_regression.json) records actual Lean 4.19.0
fixtures for a valid proof, missing endpoint, forbidden axiom, compilation failure
and the source-only mode for the tool revisions identified in that historical receipt.
The merged verifier retains those checks and rejects known source-rule failures
before starting compilation. Source-identity rejection cases and lexical boundary
tests are separate software checks. These fixtures validate the changed tooling;
they do not establish a new P196 research result or substitute for a full run on
changed mathematical inputs.

A later Lean, registry, toolchain, or verifier change requires appropriate new
verification; this document is a pinned receipt, not a perpetual assertion about
future commits.

## Changes that require a full verification

The continuation audit found that the original `--changed` selector could skip
unchanged importers of a deleted or renamed module. It could also report an empty
successful check when only the toolchain, Lake configuration, dependency manifest,
verifier, its shared lexical helper, or registry-wide axiom policy changed. The selector now retains both
sides of renames and all deletions when following importers, and falls back to the
full check when a verification input or policy changes. An unreadable baseline
registry also requires the full check. Known source-rule failures stop before an
expensive build starts.

[test_verify_selection.py](../tools/test_verify_selection.py) runs regression
cases in isolated miniature Git repositories. They cover documentation-only
changes, transitive imports, removed and renamed modules, changed registry
fragments, changed verification inputs, axiom-policy changes, and early rejection
of forbidden source. The recording Lake fixture intentionally fails at the build
boundary; this suite checks **verification scope**, not mathematical compilation.

```sh
python3 tools/test_verify_selection.py
```

To inspect only registration, duplicate content and forbidden source constructs
in a prepared project, use `python3 tools/verify.py --rules-only`. This always scans
the entire active source set and stops before compilation, kernel replay or an
endpoint audit. Its success line is `SOURCE RULES PASSED`, never the full-gate
`ALL CHECKS PASSED`. A rules-only result is not evidence that a Lean file compiles.

Historical registry fragments are now read in one Git batch, and parsed sources
are reused for the import graph. These changes remove per-result Git subprocesses
and repeated source scans from a documentation-only check. The
historical full-build receipt predates this selector fix; a new full CI gate is
required for the changed verifier.

## Historical archives are a separate universe

The full active verifier does not build `.lean` files inside ZIP archives or old
Git tags. In particular, [calculation/math_v7.zip](../calculation/math_v7.zip)
contains 34,867 historical Lean source members. Its own README identifies them as
archive-only, outside main's registry and CI build. Its historical width-eight runs
report approximately 8.8–9.0 GB peak memory, above the repository's 8 GB per-file
contribution budget. They must not be silently included in the 6,387-module active
verification claim.

Those historical sources and claims are preserved for provenance and separate
review. Their presence in an archive is neither a current successful build receipt
nor evidence that the sources are mathematically false. The archive's historical
axiom-grep command is not a substitute for the repository's complete endpoint and
kernel checks. Archive extraction must account for the leading `math_v7/` path
component before creating a separate build workspace.

The additional archive audit checked all 34,867 archived modules and the complete
16-module active dependency closure. The
[source-only archive report](audit/archived_source_rules.json) records no forbidden
constructs, exact duplicates, missing final roots or unresolved `P196` imports.
It explicitly records compilation, kernel replay and endpoint audits as **not
run**. Those source checks are useful evidence of an intact bundle, not a current
proof-verification receipt.

The [isolated archive guide](audit/ARCHIVED_LEAN.md) and
[archive runner](../tools/verify_archive.py) provide correct extraction, dependency
closure, all-module registration and the normal exact axiom audit. Reproduce the
in-memory source audit with:

```sh
python3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-rules.json
```

The [current archive guide](ARCHIVE_VERIFICATION.md) documents the canonical
runner and the separate [archive workflow](../.github/workflows/verify-archives.yml).
The workflow verifies every archived source plus its exact active dependency
closure; the active workflow verifies the complete active project separately.
The earlier expanded-project source preflight remains pinned historical evidence.
A full historical archive rebuild remains unverified until an actual successful
full-gate receipt is available; no memory-heavy module is silently counted as built.

See [ARCHIVE.md](../ARCHIVE.md) for the history boundaries and archive navigation.
