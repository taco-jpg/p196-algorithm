# Archive139 provenance repair CI02

This is inert preparation for a distinct archival maintenance attempt. It is based on the failed CI01 candidate `48fb61b2de085955837399b9a48c680f20281686`; the prospective publication still has sole expected parent `3e0c7263518870ccc0c21c3b7e2b8156b75a9623`.

The CI01 run completed catalog generation and catalog checking. The references gate then reported 31 unresolved literal provenance paths and zero navigation errors. Gates four through seven were not attempted. The complete saved outcome and failure log remain authoritative; no earlier gate result is represented as a new result.

## Exact data repair

The original 438 archival files and all 37 payload parts are unchanged. This successor adds 31 exact source-specific rows to `docs/REFERENCE_DISPOSITIONS.json`, preserving the 74 prior rows and every byte outside the single insertion. Each row binds its source document hash, literal historical reference, present retained artifact, artifact hash, and explanation.

One additional inactive support file preserves the complete historical CI5 root release at `research/checkpoints/d64b-post-root130-through139-repair01/CI5/root_ci_release.json`. Its complete body is the already saved blob `ccd942bab2647f75c4149f745eef75fbc3d62b8c`. Historical authorization fields inside this file do not authorize this archive attempt. The runner reads only the separate current `root_archive_release.json` in its reviewed controls directory.

The original-tree preservation baseline excludes the dispositions file. The preservation ledger, original-tree manifest, reference checker, reference support helper, verifier, toolchain, active Lean sources, registries, and existing workflows remain unchanged. The new dispositions use the existing exact per-source historical-path mapping mechanism.

## Prospective execution

The new workflow uses the exact CI02 branch only. Its maintenance checkout includes the candidate, failed parent, and publication base. The runner verifies that ancestry and creates a clean detached worktree at the publication base. It stages only the 438 archival additions, the one exact support addition, the one exact canonical data modification, and outputs discovered from the unchanged catalog tool.

The seven maintenance commands, their order, and their 1,800-second per-command wall limits are unchanged. Each command is invoked once in this changed-data context. The first nonzero result stops the sequence and preserves its complete log and raw result. No compiler, proof evaluator, original evidence request, dependency rebuild, commit creation, or ref mutation is authorized by these controls.

The separate publication job has contents-write permission only for bounded immutable Git blob preservation. It retains all raw evidence, decoded generated catalog files, and both reviewed data files. The existing limits of 160 blobs, 2,000,000 bytes per blob, and 1,500,000-byte chunks remain unchanged. Authenticated redirects are rejected; no automatic retry or ref operation is present.

A fresh Root release must bind the exact input, programs, two reviewed data rows, previous outcome, and publication limits. An absent release or any identity or scope mismatch stops before a maintenance command. This preparation is not a successful gate result or main publication. P196 remains unresolved.

## Historical checkout correction for CI03

The immutable CI02 attempt passed catalog write, catalog check, and reference
validation, then stopped at checkpoint audit: 19 digest mismatches and 24 missing
records. All 43 are historical Git reads in the unchanged auditor. The preceding
Archive130 gate passed the same 35 historical-Git and 8 historical-archive checks.

CI03 uses the exact CI02 candidate as its sole parent and retains the detached
publication base unchanged. Its maintenance checkout uses fetch-depth 0. Before
any maintenance gate, the runner requires a non-shallow repository and the 14
pinned commits and 34 distinct historical blob selectors covering all 43 rows.
These guards only establish availability. The unchanged auditor still verifies
all expected digests, sizes, and historical ZIP members. No checker exception,
historical source rewrite, or additional disposition mapping is introduced.

The 438 archived files, all 37 payload parts, the 105 disposition rows, and the
single inert historical CI5 release body remain exact. The seven gate commands,
timeouts, stopping rule, scope checks, and bounded Git-blob publisher remain in
force. This is an unexecuted recovery context; it does not relabel either prior
failure or claim a future maintenance pass.
