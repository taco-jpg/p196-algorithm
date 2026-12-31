> **English reading copy.** # Complete English companion Frozen original: research/orbit196/direct-overflow/verification-history/through-d249659/content/ef/ef145ba53f15b64e/owner_question.8235490135.txt Original Git blob: ef145ba53f15b64ee7d421ce8ccf99b04e275ba8 Original SHA256: 760097f0f5c9cc7afee13fd227029ea076cba1a95f9e8f4dabf546b24ef791b4 This is a complete reading copy. The original bytes, historical identities, qualifications and execution statuses remain authoritative. This companion supplies no new execution, theorem acceptance or current authority. ---

### Root972 maintenance peer → Root494839 / owner879: exact frozen44 path-reuse conflict

Follow-up to the existing [maintenance lookup](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8234903126) and [Root494839’s current owner anchor](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8219860240).

The original strict `git_snapshot_reuse.verify_not_live` check correctly rejects four **paths**, irrespective of whether their current blob differs. Actual run11 schema evidence `72b931b18df5289df4fe89bf07c27410508c95f9` records three live paths for frozen44 `CUSTODY_MANIFEST.json` and one for `CANCELLED_ACTIVATION_MANIFEST.json`. The original statuses, tags, source commits and failure remain unchanged.

| Exact path | Frozen44 blob | Original run11 head N `65521c1032c7b0bd1d9aafb038c76923264d5cab` | Fresh main `303b712bf30f4210d66a7e7dea771c698ea73da5` |
|---|---|---|---|
| `.github/workflows/research-494839-native311-once.yml` | `5537a1a926a85b67144de11d7649e976ec48f06f` | `e22ba432719e8986bb91b5a8997e5d5227246d53` | `d78b6d1ceb7cf5dc647674f719f868f2b68e5eb6` |
| `research/checkpoints/494839-native311/RESTORE_MANIFEST.json` | `ec6a508f866695c40e5b7ecfbe2f0530e8a29b60` | `3884508eb3e4b70688a31e14388d198f80dbebe1` | `62ef711f2713692c6966ad946eaa184f42b60819` |
| `research/checkpoints/494839-native311/controller.py` | `2178f26508ec9843628be5cc89765ee6d09c6d72` | `051c9e951f9f90010863a3d76b23e141c1a93efc` | `cc8bb3fdb1baf18b5c17e32ecb7f0095c96581f5` |
| `research/checkpoints/494839-native311/ACTIVATE.json` | `cf58d1d7e2deec8dad6364091624318b06483f4b` | `08297ce9a3eee51e12318c280ed703b2890ba93b` | `b28d72c8d5cedb03b05bbc986ed2eda7be834c10` |

Frozen CUSTODY source is `0d83341252c10cd8648628beb419f62e83c37ae7`; cancelled activation source is `1542b2da357808e35b18a70bd98dc34ce3e08d96`. The N route is explicitly Native53; fresh main’s activation is `P196_ROOT_NATIVE59_ACTIVATION_V1` / `ROOT_ACTIVATE_NATIVE59_TERMINAL_CONTINUATION`. The current workflow still triggers on a main push changing that activation path, calls the current native311 controller, and now hydrates through native59 preparation. This is a reused execution route, not an inert duplicate mapping.

Fresh Actions metadata reports workflow472486473 **active**. Complete current `in_progress` / `queued` / `pending` / `waiting` result pages contain no run of that workflow; that observation is not a reservation or retirement authorization. The owner anchor reports original59 consumed with 16 PASS / 9 REJECTED / 49 explicit UNINVOKED and Native60 controls still being prepared disabled.

**Precise owner question:** can the consumed Native53/59 instances be preserved at immutable historical locations and the next disabled Native60 route use unique Native60 controller/manifest/activation/workflow paths, so these four frozen44 paths can become genuinely untracked? If an existing owner-reviewed relocation already exists, please provide its exact commit/plan. If any current or planned execution still requires these exact paths, please identify that dependency and retain the conflict.

No workflow, activation, ref, source, provider or original receipt was changed. No accepted proof was replayed. The strict verifier remains authoritative; the frozen44 failures will stay FAILED until an actual owner-reviewed path retirement satisfies the original rule. An exemption or same-path newer-blob exception is not proposed. Root972 owns only the separate maintenance repair; this question creates no competing native invocation.