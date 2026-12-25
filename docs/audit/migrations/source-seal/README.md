# Read-only full-current source seal: checkout repair

This controller obtains an original source seal for candidate
d10729996a6029dd1923e1dff46e296ead11b665, tree
a1c03f15463c5270875a1f341435c8176f9eafc0. The seal records the complete
tracked inventory and the actual mathematical, native, module, registry and
endpoint census. It does not establish a native or mathematical result.

## Execution contract

The worker checks out the controller and candidate into separate fresh
directories. Its controller must have the single approved parent
145396124fa8b7e2d13843564c2523e72dd2b15e. The only controller changes are
five modifications: the existing source-seal workflow, producer, request,
this page and final-full-gate/workflow.yml.in. All fourteen other parent
files remain byte- and mode-identical, including the FixedCarryHead workflow
and six other package files. The template adds only step-local
GIT_NO_LAZY_FETCH: "0" to the immutable control_checkout action. Its global
GIT_NO_LAZY_FETCH: "1", all verification steps and the reviewed diagnostic
observer remain unchanged.

The helper and request are authenticated before execution. The authentication
step parses and compiles only the exact producer source and the hash-bound
P196_OBSERVE_PY heredoc extracted from the reviewed workflow. It does not
execute the observer or write bytecode. The original syntax receipt records
both full source identities and actual success or failure. A failed syntax
check blocks the candidate/seal steps. The helper then binds that receipt,
checks the controller's actual tracked bytes and modes, verifies all seven
package identities, and verifies the candidate's exact clean commit and tree.
It invokes only the reviewed final_full_gate.py seal subcommand:

    python3 -B final_full_gate.py seal --root <isolated-candidate> \
      --commit d10729996a6029dd1923e1dff46e296ead11b665 \
      --tree a1c03f15463c5270875a1f341435c8176f9eafc0 \
      --output <owned-evidence>/final-binding.json --cache-epoch initial

The actual executable and complete argv are retained in the original command
receipt. The pinned gate performs the complete tracked-file rehash and actual
selector evaluation. The producer checks the resulting maps, fingerprints
and counts, and rechecks both clean checkout boundaries and source identities.

The seal subprocess has a 600-second timeout and a ten-second cleanup bound.
The direct child remains unreaped while its PID, start ticks, parent, session
and group are checked and group TERM/KILL are sent. This keeps the group ID
reserved even after early leader exit. After reaping, only group-absence probes
are allowed; incomplete or interrupted cleanup blocks producer success. The
helper has an 840-second alarm;
the workflow adds an 870-second outer timeout and a ten-second kill grace,
within a 15-minute step. All explicit step caps total 28 minutes under the
30-minute job. No cache is restored and no Lean/compiler/checker command is
invoked. Driver subprocesses have a minimal noncredential environment and Git
network transports are disabled. Repository files, refs and canonical source
are not written by the producer.

## Existing branch and native trigger separation

The proposed push uses the existing branch
maintenance/subject-migration-changed-native-20261225. The inherited
FixedCarryHead workflow c1ff37e7cbc18da39ae837021eb2ca382b3e22de triggers
only when .github/workflows/subject-migration.yml or
docs/audit/migrations/changed-native/** changes. This successor modifies only
the existing source-seal workflow/source paths and the final-full-gate template.
Its exact direct-parent delta does not satisfy that native workflow's path
filter. It uses the unchanged separate source-seal concurrency.

Root must verify the actual branch head, sole parent and exact five-path
modification delta before activation. This statement does not retire branches, cancel
existing jobs or make claims about unrelated default-branch lifecycle hooks.

## Original evidence and stdout transport

The unchanged original seal, command start/completion receipts, raw stdout and
stderr, exact request, syntax-preflight receipt and producer receipt are retained in the owned evidence
directory and uploaded as one ordinary artifact. Failure preserves partial
original outputs and a distinct failure receipt; it never fabricates a seal.

On complete validation, the helper emits exactly one bounded transfer using
these literal markers at the start of each payload line:

- P196_SOURCE_SEAL_BEGIN_V1
- P196_SOURCE_SEAL_FILE_V1
- P196_SOURCE_SEAL_CHUNK_V1
- P196_SOURCE_SEAL_FILE_END_V1
- P196_SOURCE_SEAL_END_V1

There are eight ordered files: seal, command_started, command, stdout, stderr,
producer, request and syntax_preflight. The first seven role ordinals remain
unchanged. Empty originals have zero chunks and still have explicit
whole-file metadata and a FILE_END record. Every chunk carries its file
ordinal, zero-based part, global sequence, raw byte offset and length, raw
SHA256, base64 ASCII SHA256 and exact base64 data. Whole-file metadata preserves
byte count, SHA256, Git blob identity and actual filesystem mode. The common
transfer identity binds actual provider fields and all file descriptors.

A seal is bounded at 16 MiB. Total framed raw bytes are bounded at 20 MiB,
chunks at 4,096, each raw chunk at 6,144 bytes, each ASCII line at 10,000 bytes,
and the complete framed stream at 28 MiB, plus one small result line. All
bodies are complete strict UTF-8, prechecked before emission, and reread for
stability. Only a complete matching END record and the genuine successful
producer step establish successful transport. The producer receipt itself
truthfully says transport was not yet emitted when that original was written.

A receiver must authenticate the actual complete terminal job log and provider
identity, remove only its actual timestamp prefix, and require literal markers
at the resulting line start. Echoed source, duplicate starts, missing/reordered
chunks, invalid base64, count/hash/mode mismatches, incomplete END records or a
failed producer cannot be promoted to a successful transfer. The reconstructed
seal bytes are original runtime output; the prepared source packet is not a
substitute.

## Preparation and integration status

This successor is source preparation only. The original 64b99/e946,
68cc/ddab and d107/ddab preparations remain preserved. Original source-seal
run 51853095537 produced the unchanged seal bcbb4f0d80d709c5551904c85619cd2627de6f37
for the old template. The subsequent full-native run 51857147181, attempt 1,
job 160323365111, controller 16b3d42429794b23f20f766d153fba996ca27a68,
failed during immutable control checkout before any Lean command.

The copied original failure log is c641005a59770cb22bbd9c3a5a389929fde3cf9d,
23,647 bytes, SHA256 7ba9c1409a991ce0c3b791c2bde9e1751374714fb4997d70ea17f388406985cc.
It records actions/checkout fetching with --filter=blob:none while inherited
GIT_NO_LAZY_FETCH=1 prevents the required promisor blob from being fetched;
Git reports missing cec43354de385aa873bc744800895bfb38bfdf73 and exit 128.
The precise repair permits hydration only within that immutable checkout action.
The existing complete-controller identity guard runs afterward with global
lazy fetching disabled, as do all subsequent verification commands.

The mathematical d107 candidate and a1c03 tree remain exact. The repaired
package must receive a distinct newly executed source seal; the original bcbb
seal must never be edited or relabelled for the new template. This successor
uses full-current-source-seal-d107-checkout-repair for its fresh evidence and
artifact name. No syntax check, seal, native verification, controller creation
or activation has run for this successor during source authoring. Root alone
reviews the exact five-path delta, creates the actual controller and activates
one source-seal execution. The actual organizer retains canonical composition
and any later evidence installation. Runtime provider identities and the new
seal remain unbound until their genuine execution and custody.

The actual source seal is separate from later full native execution and final
documentation-language checks. English presentation overlays outside the
native selector do not modify raw registry proof inputs. Any actual change
to raw native inputs requires a new genuine source binding.
