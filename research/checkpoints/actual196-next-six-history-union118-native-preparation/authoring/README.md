# Native118 current author reproduction

The executable source is `62b716de0cb2a34fd2953bf919f39865e78bc366`; its actual DATA parent is `cbffd3e31c920e7c721b459ea2092bb7042e3566`. The documentary source binding is `444fb4a8998d6af03cd2ab6707e8ccb97894157e`. This packet records author checks and does not replace either current independent control review.

## Reproduce from existing Git objects

Run the exported wrapper in an existing repository containing the pinned commits and trees:

```sh
node research/checkpoints/actual196-next-six-history-union118-native-preparation/authoring/reproduce.mjs /path/to/existing/repository
```

The wrapper uses argument-array, read-only `git cat-file` and `git ls-tree` calls. Lazy fetches and replacement objects are disabled. It does not fetch missing objects. Missing inputs are errors; obtain the authorized ordinary source objects separately before reproduction. It writes the result to standard output and makes no repository mutation.

The actual returned check function is also exported as `checkNative118(manifest, completeBodies, hashText)` from `check_current.mjs`. The function was executed in the available JavaScript orchestration runtime. The Node/Git wrapper was source-inspected; it was not executed in the failed local executor.

## Complete input boundary

The manifest has **91 immutable references**: **86 complete ordinary source or metadata bodies** and **five Git metadata records**. Their exact serialized input total is **8,077,610 bytes**. The two recursive tree listings contain names, modes, lengths and Git identities only. Their serialization pins identify the normalized JSON and do not assert that this JSON is a stored Git blob.

No opaque object, saved log, original terminal, archive body or original-parser input is included. Ordinary received stage receipts and accepted records are already-retained JSON metadata. Reading them does not invoke the original parser or acquire an original channel. The author makes no accepted Lean replay, native invocation, receiver invocation or ref update.

## Result and attribution

The current author result is **644 current controller/data/binding checks + 209 source/API checks + 170 received-metadata checks = 1,023 passed, zero failed**. The prior component results remain separately attributed; the complete current runner executes the same exported component functions on its actual complete current inputs.

The check covers the exact 50 reversible controller frames, 44 restoration line frames, six workflow frames, two cache-adapter frames and two source-contract frames. It also binds all 53 input pins, 56 review roles, 604 current physical leaves, all 401 cache mappings and 75 origin records, all 117 inherited provider rows, and the single received W11 addition. The 23 unchanged controller blocks and five unchanged native methods include the exact 5,290-byte stage.

The six new targets retain nine full endpoint types and 18 prospective native stages. W11 is the accepted provider 118 and is excluded from every new target stage. The prospective union remains 124 modules. Source status stays inactive pending both current controls and Root-owned activation.

The two current checker-only corrections and the earlier received-metadata fixture correction are disclosed in `CHECKER_CORRECTIONS.json`. They did not change the candidate or any original authority.
