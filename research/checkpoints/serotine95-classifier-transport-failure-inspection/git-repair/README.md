# Bounded inspector Git preflight repair

The saved run 51818290324 failed before any artifact acquisition. It exposed only READ_ONLY_GIT_FAILED. Its exact failing command 和 cause remain unresolved.

The original checkout log records Git 2.56.1 和 an exact-workspace safe.directory entry. The helper intentionally discards global/system config. This repair restores only that exact workspace trust in command scope, after checking GITHUB_WORKSPACE equals the script-derived ROOT. It does not enable wildcard trust or persistent Git config writes.

Sanitized records now identify each permitted Git verb 和 return code, with a fixed diagnostic classification 和 stderr byte count. They contain no command arguments, raw stderr/stdout, paths, environment values, credentials, headers, or URLs. The same records remain in INSPECTION_STATE. The original failure cannot be retrospectively classified from this source change.

All 17 other definition bodies, the complete preflight body, artifact acquisition/validation bodies, workflow template, resource limits, original-source identity, fixed small artifact, 和 ancestry guards remain byte-identical. Three source patches reconstruct both directions. The source snapshot is 282201a33e91b38e3f3b22462e671c487f4d574c.

This packet is inactive. REQUEST is UNFROZEN with null activation parent 和 root review. The historical ROOT_CONTROL_REVIEW is not current approval. Root must review this exact helper, supply a genuine current review, 和 create the original exact-two-path activation.

The inaccessible connector materialization counts as one prior small-wrapper acquisition. The failed isolated inspector acquired zero. A future root-authorized reader may acquire only artifact 17859651595 (11085 bytes) once. This repair authorizes no request for original native artifact 17855270025, no proof command, no Git mutation, 和 no automatic recovery.

63 V8 static checks passed. Python syntax, isolated Git behavior, 和 actual inspection remain unexecuted here; unchanged workflow py_compile is mandatory. The saved original failure is 4ce554912894cd59ad28ef55af179e3804f7ed3a/research/checkpoints/serotine95-classifier-transport-failure-inspection/failures/run-51818290324/ORIGINAL_FAILURE.json.

Primary API references:

- https://git-scm.com/docs/git-config/2.56.1 (safe.directory, protected command scope, global/system configuration overrides)
- https://github.com/actions/checkout/blob/v4/README.md (set-safe-directory)
