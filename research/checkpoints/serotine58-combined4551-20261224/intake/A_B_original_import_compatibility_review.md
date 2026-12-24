# Original A/B import compatibility

**Result: the required original source/object identities are compatible.** The frozen combined consumer imports **162 modules: 159 canonical modules 和 3 isolated B modules**. All 143 canonical rows in the original B3 acceptance match A160 exactly for source bytes, object bytes, original trace bytes, imports 和 accepted kernel key. No required source, object or acceptance binding is missing.

The combined source remains **UNCOMPILED**, with 3 pending endpoints. This review performed zero Lean compilations, zero checker replays 和 zero imported endpoint audits. It changed no protected verifier, native ledger, trace, proof source or Git ref. Original authors retain source ownership.

## Frozen source 和 inputs

The consumer is `calculation/direct196_odd_overflow_5c8c/drafts/FirstHitCombinedFrontier.lean` at commit `4551c5c72900371d797ffdad9cb0ab93e728e19d`, 4229 bytes, SHA256 `bb11dbf5917c0a126337443be213525aebd3d2453ba25cc100ead0e39b07e7f0`. Its literal imports are `P196.Direct196Overflow.FirstHitUniformFrontier` 和 `P196Research13.BNonfullMinimumWidth`. The owner request is issue 481, comment 8044735581.

A Uniform2 uses source commit `614f8647ae17176217b39e77d8bf352e30c2a010`, preservation commit `f21b5d0739061168bcee04233f05854442a89c44`, run `51655072609`, artifact `17797405469`. Its original ZIP is 26881878 bytes, SHA256 `f4b65f1bb46e87aae1b1f6cf597ce946bbbaefa435b60ad6fe77095836caaa33`, at:

`/tmp/r58_ab_original_intake/A160_51655072609_original.zip`

A's imported root has source SHA256 `ffca48c1d9270e9a1629cb80b976096d98a6c4cb33376f265613257bc1a8560a` 和 object SHA256 `56990934d1a788397ca87eb3607016badb8d1ca1b31dd0b95c8c15fcd6ec2c09` (280080 bytes). Exact members are `lean/P196/Direct196Overflow/FirstHitUniformFrontier.lean` 和 the corresponding `.olean`.

## B3 intake resolved

| Module | Original commit | Source SHA256 | Object SHA256 | Object bytes |
|---|---|---|---|---:|
| `P196Research13.BNonfullSuffixNumeric` | `9fd63da545496b5a86e8ca431b36e85a1ff6ce3f` | `5e9aff1e0abe0f1def3b068ceed0133d89b19d8e9a7a95a4878205565a4690a3` | `10ef879d6ff2ff913e5f49fe9cf52d3c7f79f79a66cb7c639b301742de491c7b` | 884600 |
| `P196Research13.BNonfullSuffix` | `ca29ff88c921732a13a473e01b530604ca8ace67` | `667338ac716a5303f8f5116231548c660cc9aeb270d079bc68f94a8284d6c887` | `3540359fd2d04801aeac999defdfa4bc9d39489b0f01ab3a683fc18310d9e2a3` | 252248 |
| `P196Research13.BNonfullMinimumWidth` | `0c069159b3f999de4248f81c6a87fbb25b277167` | `f25fa407da48103ab1a97f0543082c73f0c626fca0a870f55f9380601f30126f` | `0cd9c75c149a272aa523cdfcf6d6db61adc6fc1e9636d730573167aa7c140956` | 1203392 |

The B3 object is directly accessible at:

`/tmp/r58_ab_original_intake/original_B_evidence/BNonfullMinimumWidth/lean/P196Research13/BNonfullMinimumWidth.olean`

Its original receipt is `/tmp/r58_ab_original_intake/original_B_evidence/BNonfullMinimumWidth/verification/receipt.json`: 153324 bytes, SHA256 `5313491e5ad9501e33ef82a898b27a5bede9b296aa95ab563bcce9ed9c55d636`. It binds original run `51649740926`, source `336567d5bc2b41b1e0b95be20cd4320870e3ec4a`, successful strict compile, official same-object replay 和 imported four-endpoint audit. All three stages exited 0; the same object hash appears after every stage.

The original imported B3 audit covers `three_step_minimum_impossible`, `actual_minimum_width_impossible`, `actual_nonfull_width_strict` 和 `actual_first_hit_overflow_stricter_coverage`. Its actual axiom maps use only `propext`, `Classical.choice` 和 `Quot.sound`. Numeric's `profile_no_suffix` 和 Suffix's `good_no_suffix_terminal` original audit maps use only `propext` 和 `Quot.sound`.

All 3 custom source/object pairs, original successful stage exits, raw log hashes 和 imported audit sources match their actual archive bytes. Historical packages also contain older drafts 和 failed attempts; those are not substituted for the accepted pairs. No custom module receives a canonical ledger entry or a synthetic trace through this intake.

## Complete original acceptance coverage

All 480 source/object/trace files in A160 match its manifest. The exact frozen import traversal reaches 159 canonical modules; `P196.Direct196Overflow.FirstHitSharpAllTimes` is available but unreachable. Adding the 3 custom modules gives 162. The manifest includes the complete dependency order 和 exact literal imports.

The original A160 ledger SHA256 is `a2e488d0e1ceb65808ddf7ad6ed25a87716503f0a4496fa72ff0b611c8395c26`. It binds exact keys for 91 of A160's modules. The other 69 names are absent from that ledger; their exact keys 和 source hashes match the original Gate12 success report, SHA256 `1626ebe3911ec0ef2a2b30b351a4b8dc36375372e73b77d3c05214ffec7af840`, run `51576611785`, source `3be5df40d01b1b7a2583097fac19ecb983d4adf2`. That report records 81 requested replays, 81 accepted keys 和 no incomplete replay. It was reused from an existing local cache; no new replay or download was needed.

The preserved original report is `/tmp/r58_ab_original_intake/original_metadata/Gate12_original_verification.json`. The A160 manifest labels 147 objects as unselected cache objects; Uniform2 is not claimed to have freshly replayed all 160. The full binding uses the original ledger 和 Gate12 report above.

The historical Suffix receipt mentions a then-pending replay of `BTwoOverflowObstruction`. The common closure now independently supplies the same source `2df008ba…` 和 object `e422568c…`, with exact original key `0aca6dd7d34cca1e0700e4941b84bae74991d3b9fd2e8f6e9b4e2a991a90f1c0` in ledger `a2e488d0…`. The old receipt is preserved unchanged.

## Standalone importer contract

The accepted Original15 controller at `e3e2d26a614222bb510bf600036c6e1b9884af94`, path `research/ci/serotine58_original15/controller.py`, SHA256 `b88bf320872fd82ceea0c16d04fc4de7041602a633e6d1c135c9283d6b998140`, copies standalone accepted `.olean` files, checks source/object identities 和 unchanged accepted inputs, 和 compiles only explicit new targets. Utility SHA256 is `3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9`. No Lake trace or native-ledger synthesis is involved.

Its concrete scope gap is the dependency filter `d.startswith('P196.')`, which excludes `P196Research13`. A combined importer must explicitly validate the 3 custom modules 和 their transitive imports before claiming closure. This review identifies the gap without changing the controller or drafting a new native gate.

## Deliverables 和 scope

Complete manifest:

`/tmp/r58_ab_original_intake/A_B_original_import_compatibility_manifest.json`

420827 bytes, SHA256 `1e8e13efec513fd182c408f66af9c43ca50262f105e4d801e18ad9dd1632ab92`.

It records all 162 source/object identities, original receipt locators, trace identities where present, imports, custom original stage records, axiom maps, package hashes 和 exact archive members. The data-only script is `/tmp/r58_ab_original_intake/build_compatibility_manifest.py`; it has no native Lean/checker execution route.

The initial comparison recovered one A160 archive because no matching complete local cache existed. Subsequent workspace resets required restoring the identical original artifact bytes; no proof was rerun. The compatibility manifest was reconstructed byte-for-byte, retaining its original 420827-byte length 和 SHA256 1e8e13efec513fd182c408f66af9c43ca50262f105e4d801e18ad9dd1632ab92. It is now immutable Git blob 133382db0645ea8d3d1d996ec2206c7be002695e. The 3 small B packages retain their original Git blobs. The exact Gate12 report was first read from a matching cache 和 later restored from its original 292210-byte artifact. No large B dependency archive or runtime archive was downloaded.

This removes the missing B3 object-intake obstacle. The frozen combined consumer still requires its own strict compile, same-object official replay 和 imported 3-endpoint audit. P196 remains unresolved.
