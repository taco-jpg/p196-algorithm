# Original Trace36 acceptance intake

**PASS: original offline native acceptance verified.** This review covers one original theorem, its thirteen premises, its imported full-type audit, its exact generated object, 和 nine reused import pairs. The whole GitHub workflow remains failed because a later metadata-publication step reported incomplete canonical metadata. Active-source integration is false; P196 remains unresolved.

## Immutable provenance

- Repository: `taco-jpg/p196-algorithm`.
- Original source/audit checkpoint: `a0d3f24c1dc9fee01bd75a0d6f55de1b56c478e9`.
- Executed source candidate: `62fea42a11bd587f3a4785596cad53393dfbf147`.
- Permanent native evidence: `9ff68c4a7ed18deb37c0ba407cdeb96e25a7227e`.
- Run `51671452619`, attempt `1`, job `159724586483`, artifact `17801958833`.
- Permanent prefix: `research/checkpoints/serotine92-outer11-consumers/evidence/run-51671452619-1`.
- Original artifact ZIP: `Trace36_Original_Run_51671452619.zip`, 8,958,124 bytes, SHA-256 `857a18ac9f434fac20da6c037aa564fbc59ce3766dd8b8e12db8c3ecc89c6eb1`.

## Exact original statement

Endpoint: `P196.Actual196NongrowthAdjacency.OuterElevenSupport.trace36_fourth_contradiction`.

For explicit `U : Nat → Nat` 和 `L : Nat`, the conclusion is `False` under these ordered premises:

| # | Original premise |
|---|---|
| 1 | `Admissible L U` |
| 2 | `4 ≤ L` |
| 3 | `carry U L = 0` |
| 4 | `carry (T U L) L = 0` |
| 5 | `carry (R U L) L = 0` |
| 6 | `Q U L 0 = 11` |
| 7 | `U 1 = 7` |
| 8 | `U 2 = 16` |
| 9 | `T U L 1 = 15` |
| 10 | `T U L 2 = 13` |
| 11 | `carry U (L - 3) = 1` |
| 12 | `carry (R U L) (L - 3) = 1` |
| 13 | `U 3 ≤ 9` |

The audited statement differs only by unused proof binder names gaining underscores. It retains width `4 ≤ L`, the same literal successive `T`, `R`, 和 `Q` rows at the original `L`, three final zero-carry premises, both high-carry conditions, 和 `U 3 ≤ 9`. At width four the reflected index may be zero; no disjointness or stronger width assumption was introduced.

## Exact bytes

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| Source | 2743 | `eb9a7e87253c374e9f4a1a59e7f2f2cb3918d7ae8c98a45957cdae14ae3cb4ca` |
| Imported audit | 805 | `c10ad9250bde12601ee8087b8f2e810fa789127c63da17c571eef0efdc084428` |
| Compiled object | 386216 | `2cc596527d8f36211870c01a17dc659d69ccf1a3ada0b6bc163c0c82a91fb022` |

## Genuine native stages

| Stage | Exit | Seconds | Receipt SHA-256 | Raw log SHA-256 |
|---|---:|---:|---|---|
| strict_compile | 0 | 0.966579 | `a370a4366fa93711d25cd0537af6aae198e278a2d2f5afc22389e72d82fd7149` | `ca23ad8b878cc6b90d27e370d5cb9034ae497f5f9fe96a90210bcecf523afaee` |
| same_object_official_replay | 0 | 0.666059 | `38dfe69459de0737c908e8abb4b8c835eb696ff23d512918aa23b144b4c133a8` | `dcf6048027ab8a6fbed9e873d3381cefe79e13d09b61515a21455bacc1884078` |
| imported_full_type_axiom_audit | 0 | 0.214439 | `9c0d56720a38aa56d7244f39247da6ad7a41e5610fa32a766c64ddbc134f9615` | `ca23ad8b878cc6b90d27e370d5cb9034ae497f5f9fe96a90210bcecf523afaee` |

All three archived receipts match the actual GitHub job-output JSON records. Their start receipts, command arguments, raw log hashes, working directory, Lean search path, thread count, timeouts, 和 execution order agree. Strict compilation 和 the imported audit retain `-DwarningAsError=true -j1`. The official checker replays the exact module from the same object search path. The original controller rehashes the new object after replay 和 after the imported audit; the archived final object matches both native acceptance records.

The imported audit reports exactly one endpoint with `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, custom axiom, omitted premise, changed source, or replaced object was found.

## Runtime 和 accepted dependencies

The recorded compiler is Lean 4.19.0, commit `6caaee842e94`, Release. This runner did not record a compiler-binary SHA-256; the review does not invent that binding. The fresh official checker is source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, executable SHA-256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`, with clean tracked-tree checks before/after its build 和 after theorem verification.

All nine accepted source/object pairs were rehashed directly from the original artifact. All 45 restored files matched intake pins; the six canonical keys were recomputed from the recorded toolchain, object, 和 trace bytes. Restore, checker-build, 和 final-verification poststates agree. The old kernel acceptance ledger is byte-identical. No accepted dependency was compiled or replayed.

| Reused module | Object SHA-256 |
|---|---|
| `P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix` | `d932e3f324b535b252c2786331569144d9e97c12723195ac6d0c05d254836f71` |
| `P196.Foundations.LychrelDigitSums` | `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4` |
| `P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction` | `d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92` |
| `P196.Actual196NongrowthAdjacency.OuterElevenSupport` | `5ef45cccd1477510c75a5c1cd031e2b81438f885145c3cf75d7bbb314b6f6dae` |
| `P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport` | `9b6a15fda89cdb9e9cc4d673354087eb726a8507bde08a7c9a29d730fb6a839c` |
| `P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn` | `9e870b64c95e11ed47b476fa97d833b6e3612b8376081c812ef6896e03e113a7` |
| `P196.Direct196Nongrowth.OuterOneSupportScalar` | `d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b` |
| `P196.Direct196Nongrowth.OuterOneSupportWitness` | `94210810d50d9c631c000cb4146e67d3a622f6b658011f1d01307300c6670db4` |
| `P196.Direct196Nongrowth.OuterOneSupport` | `8531ce0a65c054957643da735060fec6f2650e47c6e76e5f51b300591d806afa` |

## Workflow qualification

Native step 9 succeeded. Step 12 ended with `SystemExit('Native evidence committed; canonical metadata remains incomplete')`. The GitHub job 和 run correctly retain `failure`; native acceptance remains `offline-direct-native`, with `active_source_integration=false` 和 `canonical_active_acceptance=false`. The permanent evidence commit exists. This conditional contradiction theorem does not resolve the original P196 conjecture.

The final artifact SHA manifest has 280 entries; the permanent evidence manifest has 241. All 241 shared bindings are identical. The 39 additions are later publication receipts, including the preserved failure; no original native evidence changed.

## Direct raw paths

All paths below are within `/tmp/p196_r77_trace36_acceptance_review/`:

- `raw/actual_job_159724586483.log`: full authentic job text.
- `raw/artifact/native-build-OuterElevenTrace36.json` 和 `.log`.
- `raw/artifact/native-replay-OuterElevenTrace36.json` 和 `.log`.
- `raw/artifact/native-audit-ImportedAuditTrace36.lean.json` 和 `.log`.
- `raw/artifact/acceptance.json`: primary native acceptance, Git blob `ffae82c7461d8f405f9d3d8920e41a055afc0286`.
- `raw/artifact/poststate-verify.json`: final nine-import/checker state.
- `raw/artifact/actual-files/lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/OuterElevenTrace36.olean`: exact object.
- `source_type_review.json`: independent thirteen-premise correspondence review.
- `independent_trace36_acceptance_review.json`: complete 437-check review, stage records, exact bindings, 和 scoped qualifications.
- `verify_intake.py`: read-only byte/receipt checker; it does not execute Lean or the published controller.

No compiler/checker call, source/control edit, remote write, ref activation, or reconstruction of lost original directories was performed by this reviewer.
