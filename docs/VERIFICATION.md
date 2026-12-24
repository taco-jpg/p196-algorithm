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
| Registered theorem endpoints audited | 10,671 |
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
organizational change adds `lean/README.md`, so its final `lean/` directory tree
has a different object ID even though the compilable proof files are unchanged.
The publication check therefore preserves and compares the actual proof inputs:
`lean/P196/`, `lean/registry.json`, `lean/registry.d/`, `lean/lakefile.toml`,
`lean/lean-toolchain`, and `tools/verify.py`. Documentation and catalog additions
are not treated as changes to theorem source. The local receipt records this
scope explicitly; it does not claim that the final whole-directory tree is
unchanged.

The [push check at the audited revision](https://github.com/taco-jpg/p196-algorithm/actions/runs/51493454617)
also passed, but correctly reports zero changed Lean modules and zero endpoints
requiring a new audit. It supplements the earlier full receipt; it is not described
as a new full verification.

The machine-readable receipt, source identities, exact log excerpts, and scope
limitations are in [verification_evidence.json](verification_evidence.json).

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

## Reproduce the active checks

Requirements are Python 3 and the toolchain pinned in
[lean/lean-toolchain](../lean/lean-toolchain), currently Lean 4.19.0. The verifier
obtains `lean4checker` from the matching official tag when a checker has not already
been supplied. From the repository root:

```sh
python3 tools/verify.py
```

For a machine with limited RAM, explicitly control parallelism:

```sh
LEAN_NUM_THREADS=1 KERNEL_REPLAY_JOBS=1 python3 tools/verify.py
```

For an organizational change that leaves active Lean source and registry intact:

```sh
python3 tools/verify.py --changed 83dc1c40f76e8377d287d416f95efc83adcfbbb8
```

This still checks repository-wide source rules. It builds changed modules and
their importers and audits affected registry entries. With no Lean or registry
change, the build and endpoint closure are empty. Such a result must remain
labeled **changed-only**. A fresh full build was started during the organizational
audit, then stopped after the exact-source successful full CI receipt was found;
that interrupted attempt is not used as verification evidence.

The local publication attempt completed the repository-wide rules check
(`6387 Lean files, 469 projects, OK`), then was interrupted during a period of
severe shared-host load before a complete changed-only result was available.
It is recorded as **interrupted**, not passed, in the JSON receipt. The normal
GitHub push workflow checks the organizational commit after publication; its run
must be assessed separately from this local attempt. The successful full CI
receipt above continues to cover the unchanged actual proof inputs.

A later Lean, registry, toolchain, or verifier change requires appropriate new
verification; this document is a pinned receipt, not a perpetual assertion about
future commits.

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

See [ARCHIVE.md](../ARCHIVE.md) for the history boundaries and archive navigation.
