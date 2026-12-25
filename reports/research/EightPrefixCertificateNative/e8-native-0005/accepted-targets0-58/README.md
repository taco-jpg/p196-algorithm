# Native5 accepted-prefix snapshot: targets 0 through 58

**Snapshot result:** 59 selected retained-range targets passed strict Lean build, official replay of the unchanged object, plus imported-endpoint audit. The original batch was still running when this snapshot was taken. Original target 59 was building; no outcome for it is asserted here.

The new selected leaves cover **retained indices [64, 3840)**. Together with the original native4 retained leaf [0, 64), the preserved leaf coverage is [0, 3840). The final retained interval ends at 4156, so the remaining [3840, 4156) leaves plus the separately checked typed assembly are still required for the full inverse.

**This is an accepted-prefix snapshot, not a terminal batch packet or a completed accepted intake.** The source calibration targets are not selected or assumed accepted. Complete source-range certification, higher-depth obligations, concrete HeadRigid 7, plus P196 remain unresolved at this snapshot.

## Original proof provenance

- Native source commit: c153291826596a789e898857bd65e7c9c6b800a0.
- Native source tree: fa21c836f72378cec6f75f2b865c5fce25fd74be.
- Source-plan SHA256: b7b1657c765a64043931fd15ca4845fe99bd886b242b45168e423b48d5faf388.
- Native-context SHA256: 65787e592f13fab0e337954a27f6608d9aafc9ceb4c1262c6c6321d0198c6370.
- Original running-master SHA256: 62b2d5fbecde26511db57cc2d7f4f1fc2cdc098ba2b3cfaba1db5ee1a97f0210.
- Original input: the exact previously accepted 169-pair intake. Adding the 59 individually passed targets gives 228 pairs arithmetically; this snapshot performs no new intake validation.

The original master remains unchanged in [execution_at_snapshot.json](execution_at_snapshot.json), including its running statuses. The native proof commit is distinct from this publication commit.

## Preserved evidence

[accepted_targets0-58.zip](accepted_targets0-58.zip) contains 605 members: selected original sources/objects, complete three-stage receipts/logs, endpoint audit sources, original controller/utility/intake snapshots, exact input-intake metadata, source freeze, plus snapshot manifests. Every selected source/object/log was checked against its original completed receipt; closed selected files were reread after ZIP construction.

The ZIP is 1,247,041 bytes, SHA256:

8b3aeccdffdea2889dd1b2e8bdbbf41e54b4408da00b0e5ebd6e6b4d8126a3ea

[SNAPSHOT.json](SNAPSHOT.json) lists every selected range, source/object/receipt hash, endpoint, allowed axioms, actual exit, plus timing. [FILES.json](FILES.json) binds original member bytes. [publication.json](publication.json) binds the archive itself. The exact source freeze is also accessible through [native_source.bundle](native_source.bundle), [native_context.json](native_context.json), plus [source_pins.json](source_pins.json).

The bundle is 209,700 bytes, SHA256 0cee58d0604f5756b122ae0dd8df44d27d7c73cfe1e71951b721ce42957599a4, Git blob 46dd9c4b8a6e06a1eaf6576ad87bd5d33b34595f. It retains the real public-base prerequisite rather than substituting publication identity.

[snapshot_builder.py](snapshot_builder.py) adapts the preserved [snapshot_reference.py](snapshot_reference.py) for native5, the 169-pair input, the actual passed retained prefix, plus exact master/source-freeze bindings. It never changes gate statuses or runs Lean, a checker, an intake, or a finite predicate.
