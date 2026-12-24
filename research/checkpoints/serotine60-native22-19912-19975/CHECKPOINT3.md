# Checkpoint3: source delta over complete checkpoint2

Status at this checkpoint: **all12 new mathematical source modules remain UNCOMPILED**. Shared native022 remains **unclaimed**. No new compiler invocation, kernel replay, imported endpoint audit, solver run, native lease claim, or Git ref action occurred in this packaging task. P196 remains unresolved.

This archive is a delta over the complete source checkpoint at commit prefix `2a874327`. Extract the complete `source-checkpoint-v2.tar.gz` first, then overlay `checkpoint3-delta.tar.gz` into the same root. This document supersedes checkpoint2 README statements about the initial-binding source 和 the controller's review status. The complete base contains the other11 unchanged new mathematical sources; they are deliberately omitted from this delta.

Base archive SHA256: `d61c3eb2df1f858eead68ed4eba846ed268f62f34fa57beb7bcd142009f31597`.
Base manifest SHA256: `d2c24cab17c5e5a6ba934bd75b6113741a6c26dd233e980c11f35311ebd658d4`.

## Exact changed mathematical source

`SavedInitialBindings19912_19975.lean` now reuses89 already accepted block-lookup equalities from `SavedRup19528_19591CoreHints`. Its605 literal definitions 和605 public endpoint types remain unchanged; the other516 proof bodies remain unchanged. The89 new wrappers themselves remain uncompiled. No pending peer22 theorem is promoted to acceptance.

Current initial source:185039 bytes, SHA256 `87b19204d70226966c8bf151ca4c0f73db40c2e55aa7a569ced77fea6a9e47a4`.
Source-delta review receipt: `81690b485c84b6cbae39aeb475fef334656cc340e051d72060e4ecf86167b5c9`.
Current generator: `d30d03c64b911b92bbcfeb9bff3c6507356885ef85c6c90093b77d04c669169a`.
Current source manifest: `e4beb18847d391654572a2f99f83094dd74a5ab329db1579f2aeabdf0cdd7179`.
Accepted dependency addition: `438b22e6c59a667f3a4b234128f270af00887127a5f8cbaa01b805d928cdc554`.

The previous initial source, generator, 和 source manifest are retained byte-for-byte under `history/accepted_lookup_reuse_before/`. The original frozen dependency manifest remains unchanged at `d4fb507669982bf90dcfd7b843d817e39038bc916e08b0e8aec16241c7296dbd` in the complete base. The additional import-root field in the dependency delta records retained provenance; it does not override the real-directory execution-overlay policy.

## Frozen first-target controller

Target: `P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19963`, source `b57f03c010f2079c3bc511f83b4eff62bbfc1b2b4739ac085691ea821ecd6fe8`.
Controller: `e1195d4156b5cfb117451a51d795c366a4c5625ba94e1f72eeeb2d3668ae1f10`.
Frozen plan: `d537504f1dc860b1d9a7f30cca8cb20e5955ccfe25cd150a13bdcb8a5b47c2ba`.
Dry preparation receipt: `40701f066efa8de23e5c4b788ee461f868a3542a84c2c09209b5f7ce10547c54`.

The strict controller requires explicit execution, the actual external task/fence, 和 exact plan digest. It requests2GiB/1200 seconds per stage, one native child, same-object official replay, 和 typed imported checks/axiom audits for the two exact endpoints. All338 transitive imports are pinned. Successful unchanged stages are reused without new execution.21 pure Python controller checks 和 independent static review passed; none is a Lean acceptance gate.

The execution overlay, owned outputs, locks, 和 retained stage artifacts reside on the same filesystem under `/workspace/scratch/daec73a8d73c/p196-r60-native`; the source/controller/plans remain under `/tmp/p196-r60-bindings`. Real namespace directories 和 individual regular-file hardlinks avoid split-package shadowing 和 symlink discovery failures. The first dry preparation's cross-filesystem EXDEV failure, actual controller snapshot, 和 review history are preserved. No inherited object bytes are copied. External accepted runtime/dependency objects are referenced by exact hashes, not embedded in this source delta.

## Unchanged other11 sources

The packaging check compared every entry below with both its complete-base manifest 和 the actual base-archive member. Current bytes agree. These sources remain UNCOMPILED; byte identity grants no mathematical acceptance.

| Source | Bytes | SHA256 |
|---|---:|---|
| `SavedGlobalBindings19912_19975.lean` | 761092 | `8e6aab3bceae4ac13142f58c57bdb3fe4e610b52857ea3d168b7412a5e9feae9` |
| `SavedRupDirect19950.lean` | 14018 | `7aa5cdb0a7a6618c7514444de42ec3ba685517f3469906a1e35f15f3233e2688` |
| `SavedRupDirect19963.lean` | 13974 | `b57f03c010f2079c3bc511f83b4eff62bbfc1b2b4739ac085691ea821ecd6fe8` |
| `SavedRupTransports19912_19919.lean` | 68493 | `fd898dbed202c88eed33223517d1028230772ab8f9d520fa396fe1eaaf460616` |
| `SavedRupTransports19920_19927.lean` | 62575 | `d11e11af8e87f4dc183e5003054e7978903e9ef28f9431e5c41c4ce4c214f812` |
| `SavedRupTransports19928_19935.lean` | 62293 | `7fb31d8a18665046bfa52ccd517d0565c363461f1c23e22c01c811817a81f82b` |
| `SavedRupTransports19936_19943.lean` | 62783 | `c39783912c55903a78b50bda4ee650c11bbbdbaabbf571c7647cb5b8d6a28db9` |
| `SavedRupTransports19944_19951.lean` | 61220 | `c0bc85edaf67ccb81b991c92c2f24ace003d8a620c9893ad7154e60f6a1e1ea4` |
| `SavedRupTransports19952_19959.lean` | 79851 | `a2ac5d97f746e468cf5abe2dfbf45bc067938c40ee620f79fca6d0900a6ac0dc` |
| `SavedRupTransports19960_19967.lean` | 56832 | `e515b3e196502444a943a9210c4a41490d59ebdee21253a8a36fcd6ba54f580f` |
| `SavedRupTransports19968_19975.lean` | 66375 | `ab5099176e47f4d4388d0bd387e8b8333e9230c2bfb9e75e87d9dcb6def4e973` |

The complete base plus this delta contains12 new mathematical source modules totaling1494545 bytes. The new imported audit file is a verification control, not an additional proved mathematical module.

## Exact delta file list

The archive contains only the explicit files below. Hosted candidates, Python caches, private credentials/sessions, native objects, new core-consumer source/generator/reviews, 和 in-progress work are excluded. The current `SavedCoreConsequences19912_19975.lean` work is deliberately outside this checkpoint.

- `CHECKPOINT3.md`
- `controls/VERIFY_TARGET.md`
- `controls/generate_global_bindings.py`
- `controls/history/verify_target.pre_overlay_device_fix.py.snapshot`
- `controls/plans/SavedRupDirect19963.plan.AxiomAudit.lean`
- `controls/plans/SavedRupDirect19963.plan.imports.json`
- `controls/plans/SavedRupDirect19963.plan.json`
- `controls/plans/SavedRupDirect19963.plan.json.sha256`
- `controls/provenance/verify_bundle.e102.original.py`
- `controls/review_verify_target.py`
- `controls/verify_target.py`
- `history/accepted_lookup_reuse_before/controls/generate_global_bindings.py`
- `history/accepted_lookup_reuse_before/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedInitialBindings19912_19975.lean`
- `history/accepted_lookup_reuse_before/preservation_manifest.json`
- `history/accepted_lookup_reuse_before/reviews/global_bindings_source_manifest.json`
- `lean/P196/FoldedDFAMonitor/Native22Refutation/SavedInitialBindings19912_19975.lean`
- `reviews/accepted_lookup_reuse_delta_receipt.json`
- `reviews/build_accepted_lookup_dependency_delta.py`
- `reviews/dependency_reuse_corehints21_delta.json`
- `reviews/global_bindings_source_manifest.json`
- `reviews/initial_lookup_reuse_map.json`
- `reviews/reconcile_initial_lookup_reuse.py`
- `reviews/review_accepted_lookup_reuse.py`
- `reviews/verifier_control_review.json`
- `reviews/verifier_control_review_attempt_0001.json`
- `reviews/verifier_preparation.json`
- `reviews/verifier_preparation_attempt_0001.json`

## Readback verification

The external `publication/checkpoint3-delta.manifest.json` binds every member path, byte count, SHA256, baseline relationship, 和 the final archive digest. Every archive member is reread, required to be a regular file with a safe relative path, 和 compared with its captured source bytes. All selected current files are checked again after packaging; every complete-base archive member is also verified against its prior manifest. This is source preservation evidence, not mathematical verification.
