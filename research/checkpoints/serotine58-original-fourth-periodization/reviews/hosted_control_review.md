# Hosted five-target control review

**STATIC_CONTROL_REVIEW_PASSED; HELD; NO_NATIVE_VERIFICATION.**

Reviewer: root58/research_intake. Scope: the five fixed targets 和28 endpoints authorized in Serotine1251, reusing128 accepted project source/object pairs. Mathematical acceptance remains `SOURCE_ONLY` until actual strict compilation, official same-object replay, 和 imported endpoint audits succeed. This reviewer performed source inspection 和 small read-only metadata/hash checks; Lean/checker executions:0.

## Reviewed packet identities

Packet: `/tmp/p196-r58-la2tsyro/hosted`.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `runner.py` | 42113 | `278815cdb3cb1ff5e156cea06b0931a7c2e2a03858d1155fd144f181d6f0c7c3` |
| `pins.json` | 98615 | `2374d5e07d4810bdbe75946c98dbfa1956803cfad7aa039098632fe1a592e8c7` |
| `runtime_reuse.py` | 7884 | `ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368` |
| `lean_source.py` | 2359 | `95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764` |
| `workflow.yml.txt` | 1531 | `51604aa2ebb810abc1ed4a0e79fdd4e4fe4e2e7537875897f61cc85fd0c21c7e` |
| `archive_parts.json` | 8482 | `f8d63287b1f121fe9f50a3fd1d82119c6f960f835b51fa9ec90eb99f09b80d35` |
| `PUBLICATION_FILES.json` | 22510 | `a26f2fec565a9d8e69cd4bd104b4b3c14d1f75b13d471571ea426cf9179dda11` |

Schema: `p196-r58-returned-twelve-five-target-hosted-v2`. Current `preparation_hold: true`; current `release_reference` empty. Root58 owns the later release/trigger delta described below.

The preceding runner `98a8be77...` remains a historical snapshot at `/tmp/p196-r58-la2tsyro/hosted_history/five_targets_v2_98a8be77`. Its missing exceptional-path child cleanup prevents treating it as launch-ready. The reviewed replacement preserves the proof sources, runtime helper, limits, 和 workflow bytes; the change concerns `run_native` cleanup 和 resulting metadata hashes.

## Frozen mathematical source scope

Module prefix: `P196.UniformSixRelaxationProbe.`. Endpoint namespace prefix omits `P196.`.

| Order | Module suffix | Endpoints | Source SHA256 |
| ---: | --- | ---: | --- |
| 1 | `PeriodicSegment` | 10 | `f1e3bc7bebc94162b1247e300e7e6a44033ba303a5fd6985316abc59c3ca6369` |
| 2 | `SourceReplacementPeriodization` | 2 | `4150ccf845c0a18f524002bf1884fde1fb60d98c13b5b4660e5f6de6a20fae48` |
| 3 | `ReturnedTwelveCoherentFourth` | 8 | `9232f0b5eb0ba796b788562e8db62751d44b2c9a10badbe5f0bda0cf6592348b` |
| 4 | `CoherentFifthStream` | 3 | `7fe7ecb4c5f68d0968ea366be67a9ac464bebddbe9e33de8b09eb3c3b7d80d66` |
| 5 | `ReturnedTwelveCoherentFifth` | 5 | `95498366c06f0a81a688df13390fce87bc677173f606eb676b406e035cabfbe7` |

Target1 imports `Init.Omega`; target2 imports target1; targets3 和4 import accepted `CoherentFourthStream`; target5 imports targets4 和3. Static inspection found zero missing predecessor imports 和 zero target-prefix collisions with new or accepted modules. The existing128-module closure suffices. `OriginalFourthPeriodTwelve` SHA `603829ab...` remains explicitly excluded because its additional import chain is pending.

The eight original-literal endpoints remain `literal_twelve`, `rowCertificate_all`, `closing_edge`, `closing_odd_guard`, `same_port_period_twelve`, `coherent_every_horizon`, `bulk_eq_sixValue`, 和 `coherent_every_horizon_sixValue`, under `UniformSixRelaxationProbe.ReturnedTwelveCoherentFourth`.

## Concrete defects resolved before this review conclusion

1. **Failure before object capture.** The prior runner copied compiler output after successful `run_native`. The replacement captures source before compilation, captures successful compiler output, 和 preserves actual emitted bytes in each target's `finally`. Changed final bytes receive a separate `unaccepted_final_*` destination. `partial_object_preserved` requires an existing object without full acceptance.

2. **Duplicate accepted prefixes after failure.** The prior dedup guard admitted a new attempt after any failed run. The replacement holds on any prior workflow run, including failures; attempt numbers other than1 also fail before native work. Separate target receipts 和 object/source artifacts preserve completed prefixes for reviewed reuse.

3. **Comment tokens rejected frozen sources.** The raw scanner matched “axiom output” in `SourceReplacementPeriodization` 和 “not native_decide” in `ReturnedTwelveCoherentFifth`. The pinned lexical helper strips nested comments/strings before executable-code checks. Proof-source bytes remain unchanged. Compilation/replay/imported audit remain the substantive verification gates.

4. **Job timeout below allowed stage budget.** The old90-minute job could expire inside the allowed five-target sequence. The current workflow permits360 minutes; the runner applies a340-minute total budget 和 reserves a complete further1200-second stage plus120 seconds before starting it. Stage limits remain8GiB,1200 CPU/wall seconds, one CPU affinity, 和 single-thread settings.

5. **Chunked remote payload.** Publication contains35 ordered binary pieces, not the local assembled archive. `reconstruct_archive` now runs before preflight 和 checks exact names, part sizes, part SHA256/Git identities, combined size/SHA256, regular files, 和 absence of extra pieces. An existing incorrect archive is rejected.

6. **Exceptional monitoring could leave native work running.** Researcher62/root identified this additional defect in runner98a. The reviewed2788 replacement encloses Popen/monitoring/heartbeat receipt operations in cleanup. Its inner `finally` attempts SIGKILL on the owned `setsid` process group 和 unconditionally waits/reaps the leader. Interrupted wait receives a final kill/reap attempt. Control, cleanup, log-finalization, 和 receipt-save errors force failure even if the native exit code is0. A successful return requires code0, a reaped child, no timeout, 和 empty control/cleanup-error lists. The outer target `finally` still preserves emitted bytes; the loop then stops. This delta was inspected without executing a native probe.

## Target discovery 和 actual acceptance sequence

The official checker source was read at clean commit `e11f65c651edd58d68ba260015d2bfde5102cd7f` in `/workspace/scratch/aaec22e94ece/lean4checker`. `Main.lean` SHA256: `7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4`.

That source enumerates `.olean` files, chooses module names by namespace prefix, 和 calls `replayFromImports` without `--fresh`. The exact distribution's `Lean/Util/Path.lean` confirms first-matching-package-root resolution 和 `LEAN_SYSROOT` support; its SHA256 `3f966381e64955d24eba508ccbfe7d931aaba0ce990948f8b447eb47b38a4c98` matches the pinned runtime manifest. The manifest contains zero `lib/lean/P196` entries.

The runner keeps accepted objects 和 new sources/objects in one real directory tree. Compiler `--root`, `LEAN_PATH`, 和 compile/checker working directory agree. The first target starts with128 objects; every completed target adds exactly one, giving133 after full success. Earlier accepted target objects are rehashed before/after later targets. Prefix checks plus the inspected fixed module list ensure each checker call selects its intended new module; imported old modules are reused without a new replay.

Each target must complete, in order:

1. Exact compiler with `-j1 -DwarningAsError=true`, explicit source/root/output paths.
2. Exact official checker on that module; the compiled object's before/after hash must agree.
3. An independent import-only file containing the target import 和 the exact fully qualified endpoint audits; it uses no `-o`, 和 unexpected audit objects are rejected.

The parser requires exactly one axiom result per expected endpoint 和 zero unrecognized output. Allowed actual axioms: `propext`, `Classical.choice`, `Quot.sound`. Imported results must equal compile-time endpoint results. Source/object/runtime identities are checked again before target acceptance. A first failure aborts later targets; global acceptance requires the exact complete five-module list. Attempt counters do not substitute for target acceptance.

## Accepted imports 和 unchanged runtime

Archive:18,120,827 bytes; SHA256 `f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8`;256 regular members comprising128 sources 和128 objects;56,605,470 uncompressed bytes. The runner validates original source/object pins, exact import closure, member identities, 和 the accepted `CoherentFourthStream` receipt. Old dependency compilation/replay counts remain0.

Accepted root source: `5e3cd923079a59a0fa8455671d5abb9c4d4b68bf22765d761782fb90775bd9a7`; object: `224a23236601255ecccbef96f95f3c04f97f643e9006ecb85adbb5b574b4e4f2`; original receipt: `58593166e4aa628aa05b5f72d0a6ea700b61665393cb68055d4ed4a5cb4ccee5`.

Historical raw-receipt archival gaps for `SecondTail`, `Countermodel`, `LeftTail`, 和 `Relation` remain explicitly recorded in `original_author_pair_recovery.json`. This gate neither invents replacements nor claims fresh acceptance for those dependencies.

Runtime artifact17787232837: run51633570641/attempt1, workflow commit `64b33f91b1209f786f9252980b3fabf8b201c6f8`, ZIP SHA256 `2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0`. The unchanged helper checks API identity, downloaded ZIP digest, export manifest, official distribution archive,4617 runtime file/link records, compiler/checker bytes, 和 checker-source bundle.

Compiler SHA256: `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`.

Checker SHA256: `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

Checker source-bundle SHA256: `c8f3a9b8277c5fca1ee17acb40dab7163be7f8d802b83f6767875989a2189a9e`.

Verifier modification:0. Synthetic mathematical acceptance receipts:0.

## Actual preparation evidence inspected

`/tmp/p196-r58-la2tsyro/hosted_five_preflight_evidence02/receipt.json` records the reviewed2788 runner/2374 pins, `SOURCE_AND_DEPENDENCY_IDENTITY_ONLY_NO_NATIVE`,128 dependency pairs,28 requested endpoints, 和 zero native processes/compilations/replays/imported audits.

Earlier preflight01 和 hold01 receipts match the historical98a runner/bfd2 pins; hold01 records `HELD_NO_NATIVE` with organizer28 release/publication as its reason. The cleanup delta leaves that hold logic unchanged. These records establish preparation/hold behavior, not Lean theorem acceptance. The reviewer inspected them without repeating the preparations.

The workflow's `if: always()` artifact step preserves frozen metadata, runtime provenance, logs, per-target receipts, 和 actual emitted sources/objects. Each native step records command/environment, exit status, elapsed/CPU data, timeout, control/cleanup outcome, 和 log hash. Completed target receipts are saved before advancing to the next target.

## Root58's narrowly scoped activation delta

The reviewed template currently contains `workflow_dispatch` alone. The available connector lacks dispatch POST; root58 owns this additional trigger after the recorded census release:

```yaml
on:
  workflow_dispatch:
  push:
    branches:
      - research/serotine58-returned-twelve-verify-20261224
    paths:
      - .github/workflows/serotine58-returned-twelve-hosted.yml
      - research/checkpoints/serotine58-returned-twelve/hosted/**
```

This automatic push trigger requires the single temporary verification branch 和 the specified packet/workflow paths. It adds no `main`, tag, pull-request, or unrestricted push trigger. GitHub's [official workflow syntax](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#onpushpull_requestpull_request_targetpathspaths-ignore) requires both branch 和 path filters to match. Its [workflow-runs API](https://docs.github.com/en/rest/actions/workflow-runs#list-workflow-runs-for-a-workflow) permits the existing dedup query by workflow filename with Actions read permission.

The installed `.github/workflows/serotine58-returned-twelve-hosted.yml` must match packet `workflow.yml.txt`; that template's `prepared_files` hash 和 the workflow/pins entries in `PUBLICATION_FILES.json` must reflect the delta. The runner/proof sources need no change for activation. The held packet retains `preparation_hold: true` until the actual recorded census release; native launch requires the concrete issue URL in `release_reference`.

**Conclusion:** the reviewed2788 control packet passes static review; actual native verification 和 release/activation publication remain unperformed by this reviewer. The source-only horizon15 consumer, physical width cap, ordinary decimal reverse-add return, 和 P196 resolution remain outside this gate's acceptance claims.
