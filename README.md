# Synthetic migration fixture runner

This temporary CI tree contains 104 exact fixture files and a bounded runner for 169 owned Python cases: 52 metadata append cases, 30 metadata wrapper cases, 12 upload-boundary cases, 43 remaining-ledger cases, and 32 final-wrapper cases.

The workflow has read-only repository contents permission and does not persist checkout credentials. It executes only fixture entry points. It does not run a production ledger append, native Lean verification, original artifact acquisition, or publication. All original production authority and same-job data requirements remain unchanged.

The fixture manifest authenticates complete bytes, SHA-256, and Git blob identity before execution and after execution. The runner preserves every stage log, exact case-domain check, failure, and machine-readable outcome. A passing synthetic result does not prove that a production input was admitted or that the repository's final gates passed.

This is a temporary CI tree. The canonical physical migration remains on organization/physical-reorganization-validation at 35dae5494f2e8b73eb60b138a85401870f9afd7a, preserved by checkpoint 31 at 3d279cff31d54ccb7b3188c1f0771a180f7a7a80. No replacement of the canonical repository tree is implied.

The shared tool runtime reset during read-only fixture preparation. The previously published checkpoint and source packages were re-read by exact immutable identities. No failed read is treated as complete source evidence.

Independent source review identified a parent-directory bootstrap dependency in wrapper case 23. The exact selected bootstrap.py is included and authenticated. The earlier 103-file tree was rejected before activation and remains preserved as source history.
