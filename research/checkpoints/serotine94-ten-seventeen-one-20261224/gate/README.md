# R94 core audit recovery and two-module canonical continuation

## Status and finite scope

This is a prepared execution packet. It has not been launched or executed. New ancestry results remain unverified source until the actual canonical verifier and imported explicit-type audit succeed.

The core module was already compiled and freshly replayed by the official checker in run 51665302844. Its canonical four-endpoint axiom audit passed. Only the additional explicit-type audit failed before elaboration because its input file was outside Lean's default root. This continuation first completes that audit using the identical audit text and an explicit root directory. It never recompiles or replays the accepted core.

Only these two new project modules are active targets:

| Module | Exact source blob | UTF-8 bytes | SHA256 |
| --- | --- | ---: | --- |
| P196.Direct196Nongrowth.TenSeventeenOneAncestralInverse | c7a2ae62a39f87b9f5980d3e97cb4be8cc9baaef | 12676 | 4f92a3721da842ea15863eb90033b9e451c8768cc13917efb9fac4a1c62e065e |
| P196.Direct196Nongrowth.TenSeventeenOneAncestralExtension | c2ed2412d48c04f883da614fce5fafb5dd7bb099 | 8082 | fc64fb2a78c3d9551b7573273179db796901d654db057b5c98b127dc5c6706a2 |

Registry project: Direct196TenSeventeenOneAncestralLayers. Its roots and modules contain exactly these two entries. Its endpoints contain exactly:

1. Direct196TenSeventeenOne.AncestralInverse.incoming_fourteen
2. Direct196TenSeventeenOne.AncestralInverse.incoming_seven
3. Direct196TenSeventeenOne.AncestralInverse.incoming_three
4. Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_nongrowth
5. Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_overflow
6. Direct196TenSeventeenOne.AncestralExtension.incoming_twelve_survivors

All other source drafts, variants, history, clock, coupling, and future refinements remain outside this gate. P196 remains unresolved.

## Actual accepted core evidence

The original source candidate is c060330e06fb07e178496c1a34f53d828f12f366, run 51665302844, job 159704170622. Actual evidence is permanently published at commit bd283fb86571a2f697378c3b2975526687a85eb9:

research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-51665302844-1/

The exact evidence carrier is actual-evidence.tar.gz, Git blob c5c7496d60a502fa6a80dda8657712acfb4dd607, 6632081 bytes, SHA256 fa57b456cae84f8dba04f31a28d4ed63f5e67f014ab071a8062c37eecfc7c806.

The actual canonical report is verification.json, blob 426bf86c15fe1fbd638228b2b91b0ff69c24dfa2, 802031 bytes, SHA256 2ce7abda3bbdff1498f77e7d5a215495f762e699f8074b4ff991fefab30a21b4. Its changed comparison base was 20deb2832d44e1b60cbcd7b2d1f1fcb84b1c1a8d. The report has one selected build module, one fresh official replay, zero reused replay entries, zero incomplete replays, and all four endpoint axiom reports. The allowed axioms are propext, Classical.choice, and Quot.sound.

The core source blob is 7a32f00da8774e77539fa0ea7e6ee086116e1f2c, 10186 bytes, SHA256 5c5ad5d13ce5fe0f354380eb80c6b1ca73ebbd8b0492a31a27e8e6d2c9bb74b6. Its object is 1164576 bytes, SHA256 98a627a81e9a65dc770f3bfb88708c9c90b1ec41ca9aad5496eab6ccb9c4ccfc. Its trace is 1424 bytes, SHA256 3d3a52405da9b086782597f2140e797007f935607ee01821ba3c8635407d648f. The actual accepted key is bfff48dc45a3c15898135ab531df376f8d287a7c091e82cc948bdbcb7422a33c.

The old supplemental audit source remains byte-for-byte blob 3a19e1dcd837509074ae9aae6fe597773c87fd21, 2419 bytes, SHA256 7b0991dfef8cf943d8c072e5cf106df21c0a20401dfba2d67c32784ddb2276ab. Its four typed examples and three imported-definition examples are unchanged. Only the executable command's root handling is repaired. The actual old failure JSON and log are retained as original evidence.

## Exact dependency intake

The same c5c7496d carrier supplies the three unchanged accepted project dependencies:

| Module | Actual accepted replay key |
| --- | --- |
| P196.Foundations.LychrelDigitSums | 24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7 |
| P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction | f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9 |
| P196.Direct196Nongrowth.TenSeventeenOneInverse | bfff48dc45a3c15898135ab531df376f8d287a7c091e82cc948bdbcb7422a33c |

Each module has exactly eight pinned files: source, olean, trace, ilean, ilean hash, olean hash, generated C, and C hash. Source bytes must already match the checked-out tracked source; intake writes only the seven exact cache companions. All 24 files and the three accepted keys are checked repeatedly and again during final collection.

Seventeen original receipt members are pinned by exact archive member, byte count, and SHA256. They retain the original Prefix recovery receipts, the actual core canonical report/run/log/ledger, the original failed supplemental audit, and original core checker/runtime identities. The authentic old ledger is evidence only; it is never installed into .lake/kernel-replay-ok.json. No ledger is fabricated.

The original global accepted report, blob fe957dc781a172e73ced728f21e2f10a62d5a337, remains an independent Foundation/Prefix acceptance input. Its 4009636 bytes have SHA256 8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d.

## Ordered execution and acceptance

The comparison base for the NEW two-module canonical run is exactly bd283fb86571a2f697378c3b2975526687a85eb9. This base already contains the accepted core, so the core must not appear among changed modules. Preflight rejects any Lean-tree difference except the two exact new source files and their new registry shard. It also rejects changes to tools/verify.py, tools/lean_source.py, the toolchain, Lake configuration, main registry, and ordinary verification workflow.

The controller restores exact dependency companions, validates their original receipts, installs the pinned official Lean release, and builds the official checker at e11f65c651edd58d68ba260015d2bfde5102cd7f. Toolchain or verifier policy files are not edited.

The first mathematical command is a strict freshness guard:

    lake --no-build build P196.Foundations.LychrelDigitSums P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction P196.Direct196Nongrowth.TenSeventeenOneInverse

Any nonzero return blocks all later mathematics. Lake 4.19's no-build mode fails before a stale target's build closure executes. No accepted dependency recompilation is requested as a recovery action.

The original core explicit-type audit then runs with --root set to the real evidence directory. It imports the restored accepted core object and retains the exact original audit bytes. Each expected theorem must have exactly one actual allowed-axiom report. All accepted dependency bytes remain unchanged. A new core-audit-completion.json binds this audit to the original actual core compile/replay report and object key. That receipt is separate from new ancestry acceptance, so it remains usable even if a later new theorem fails.

Only after this successful recovery does the controller call:

    python3 tools/verify.py --changed bd283fb86571a2f697378c3b2975526687a85eb9 --report-json "$RUNNER_TEMP/r94-evidence/verification.json"

Success requires changed mode, the exact source commit and comparison base, exactly the two sorted requested build modules, only the new registry project, no full-check fallback, all four canonical phases passed, two new same-object official replays, zero unchanged replay entries, zero incomplete replays, and all six actual endpoint axiom reports. Both resulting object/trace keys must equal the canonical report's exact accepted keys.

The six-endpoint imported explicit-type audit then runs against those accepted objects using the same explicit-root treatment. Its source spells out all six exact public propositions. Both new keys, all dependency bytes, and the checker identity must remain unchanged. Only then is new ancestry acceptance.json written. No source-only claim is treated as established mathematics.

All native proof stages retain one-CPU affinity, one Lean thread, a 1200-second per-stage wall/CPU bound, 8 GiB address space, 64 MiB stack, and disabled core dumps. Imported audits use -j1, warningAsError=true, autoImplicit=false, and Elab.async=false. The workflow allows enough total time for the separate core audit, canonical run, and new audit without changing those per-stage limits.

## Evidence and failure handling

The controller preserves actual source, object, trace, cache companion, log, report, audit, and receipt files after success or failure. It omits only a redundant copy of the official checker executable and records the actual binary size/hash, pinned checker source, identity receipt, and build-log location. Mathematical files are not omitted. A changed accepted input invalidates both new ancestry acceptance and any new core audit completion.

The already tested persistence code publishes an exact archive and directly readable records on the same finite branch:

research/serotine94-ten-seventeen-one-verify-20261224

Every publication requires the current branch tip to equal the executing GITHUB_SHA. Only an evidence directory for that actual run is written, using a normal descendant commit and force=false. A changed tip causes publication to stop without any ref update. No main ref is touched. Evidence-only changes are outside workflow path filters and the evidence commit includes [skip ci].

Transport bounds remain 8 MiB per Git blob, exact 4 MiB parts for larger files, a complete 95 MB archive ceiling, and at most 4096 bytes of HTTP error response body. Authentication headers and credentials are never logged. Exact part descriptors preserve complete-file byte counts and hashes. Archive transport does not rerun any theorem.

PUBLICATION.json reports new ancestry acceptance and core supplemental audit completion separately. Failed or incomplete mathematical stages remain failed in the final workflow conclusion. Successful transport alone is not mathematical acceptance.

The first failed run 51663214478 remains recorded in ancestor checkpoint 9c69264e1b9aa6f67dba90468f246e26965cafd6. Its original artifact 17800045547, ZIP SHA256 5f64e2092d07ce3c1b52765efe8c362bcc0bf10262dfd8450afb6a6fd9caf64e, was not preserved as Git ZIP bytes; the full raw job log and failure metadata were separately preserved. This continuation does not rewrite or relabel that failure.

## Integration and review boundary

Prepared source, controls, manifest, and workflow must be reviewed together. Parent researcher94 alone creates the candidate commit and updates the existing finite branch. This packet does not create another research identity, launch a workflow, or mutate a ref. The accepted core evidence and all old receipts are actual immutable inputs; pending results remain pending until real execution.

