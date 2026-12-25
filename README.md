# Isolated forward-census adapter tests

This controller runs the exact reviewed Python adapter suite in a fresh, owned
directory below `RUNNER_TEMP`. It does not restore a migration workspace, run
Lean, apply a component, change a Git ref, read an original artifact, or publish
a mathematical result.

## Exact source bundle

The committed `source_bundle.json` contains exactly four UTF-8 files, all with
Git mode `100644`:

| Isolated source path | Original Git blob |
| --- | --- |
| `research/prefixes/forward-invariant-census/src/install_generated_certificate.py` | `5bfddd27970b94d42ed62722b58ec6b208bb20bf` |
| `research/prefixes/forward-invariant-census/src/compare_forward_sources.py` | `838f7cb47c900b8a8d884a42a9f24b30d6304e61` |
| `tools/physical_migration.py` | `a4087535605e2566318d0efec5c68f14705d8e4e` |
| `tools/test_forward_census_adapters.py` | `394bb684309bfa2b01fb9fb4f9e238c9a86a6df3` |

The finalized expected count is **18 test methods**. This is a
source-bound expectation, not a claim that they have run.

The whole bundle is pinned to Git `bf93a09897fe5443aa526eb183e8ad83c0f98b05`,
75530 bytes, SHA256
`f7b49f9d0688318a8bae4862ccd78c8c5c7e7749e2642204ea2d39f975c9d025`. Before materialization, the driver checks the whole bundle
and each complete file's byte length, SHA256 and typed Git blob identity. It
checks the exact four materialized files and their modes again after the test
invocation.

The adapter source lineage is the reviewed V3 packet
`444e601d1a5a130b13fc05985b04992b4a59e423`. Original generator and proof archive
bodies are not included or invoked.

## Execution boundary

The only trigger is a push to
`maintenance/subject-migration-checkpoint-transport-20261225`.
The workflow has `contents: read` permission and uses checkout with
`persist-credentials: false`.

The actual checkout must have `HEAD == GITHUB_SHA`, the expected
push/ref/repository context, a clean working tree before and after, and exactly
these four tracked control files:

- `.github/workflows/adapter-tests.yml`
- `scripts/run_adapter_tests.py`
- `source_bundle.json`
- `README.md`

Every one must have mode `100644`. In particular, the previous
`.github/workflows/checkpoint-transport.yml` and its original-artifact producer
must be absent from this controller's tree. The old commit remains historical;
inheriting its executable tree is not permitted. Root alone creates and
activates the reviewed successor with sole parent
`2a2918b7c3bd087448d1ddf010ea33aa2adda2cb`.

The command executed from the isolated four-file source root is:

```text
python3 -I -B -m unittest discover -s tools -p test_forward_census_adapters.py -v
```

The fixed runner target is Ubuntu 24.04 with Python 3.12. The driver checks the
actual Python major/minor version and records it. No package installation is
performed. Fixtures use local Git and the pinned Python adapters. The child receives a
small explicit environment without credentials, GitHub/action tokens,
inherited proxy or Git overrides, `HOME`, `CODEX_HOME` or `PYTHONPATH`. Temporary
fixtures stay under the owned work tree. The driver performs no network
operation or Git fetch. This is a source-bound isolation contract, not a claim
of an operating-system network sandbox.

The child timeout is 180 seconds. A separate process group receives TERM and,
when needed, KILL, with bounded cleanup. A surviving descendant is a failure.
The driver work alarm is 270 seconds; the workflow's outer limit is 300 seconds
plus a 10-second kill grace, inside a 6-minute step and 15-minute job. The sum
of explicit step ceilings is 12 minutes.

Child regular-file size is capped at 4 MiB, including each stdout/stderr file.
Core dumps are disabled. These limits also apply to local fixture files; the
reviewed suite uses small synthetic text fixtures. Output reaching a stream
cap is not accepted as a successful complete run.

A pass requires the actual positive count to equal the finalized expectation,
a zero child return code, one complete `Ran N tests` summary and an unqualified
final `OK`. Skips, expected-failure qualifications, zero-test success, timeouts,
surviving child groups and any source/checkout mismatch fail the driver. A
workflow pass additionally requires owned evidence and successful artifact
upload with a nonempty provider artifact identity.

## Original evidence and complete log transfer

The driver owns the fresh directories:

- `$RUNNER_TEMP/forward-census-adapter-work-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT`
- `$RUNNER_TEMP/forward-census-adapter-evidence-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT`

Existing directories are never reused or overwritten. Work and evidence must
not overlap the control checkout. The work tree is retained locally for the
job lifetime; it is not included in the upload.

The evidence directory contains only `owner.json`, `stdout.txt`, `stderr.txt`
and, when finalization is reached, `result.json`, all mode `0600` in a
mode-`0700` directory. Always-run custody checks validate ancestry, file types,
modes, bounds and execution ownership before upload. Partial owned evidence
remains uploadable after failure. No custody directory is created by the
always-run checker.

The complete stdout, stderr and exact saved JSON result are emitted using
lines beginning exactly with `P196_ADAPTER_TEST_FILE_V1 `. Each line is one
ASCII JSON object containing:

- the fixed schema, file index/count and one of the three allowlisted names;
- complete byte length, SHA256, typed Git blob identity and mode;
- deterministic part index/count, byte offset and chunk length;
- a canonical base64 chunk of at most 6,144 raw bytes.

The ordered files are stdout, stderr, then result. Even an empty stream has one
empty chunk. Lines are at most 12,000 ASCII bytes, and all file frames together
are capped at 16 MiB. The final `P196_ADAPTER_TEST_RESULT_V1 ` line binds all
three complete file identities to the actual execution context and driver
status. The job's final `P196_ADAPTER_TEST_JOB_V1 ` line reports
test/custody/upload outcomes and the observed artifact ID/digest.

A receiver must authenticate the original complete job log and actual
controller/run context, accept marker lines only after the provider timestamp
prefix, require contiguous unique file/part ordinals, verify canonical base64
and complete hashes, and require the matching successful terminal and job
outcome. Echoed source-code lines, incomplete frames or a failure terminal do
not establish success. The log transfer does not replace the original artifact
or turn a failed run into a pass.

If failure occurs before safe evidence ownership is established, the terminal
explicitly says `FAILED_BEFORE_OWNED_EVIDENCE`. A hard process or runner loss can
prevent complete framing or the final result; the always-run export preserves
only the original owned files that actually exist. No missing receipt is
reconstructed.

## Preparation status

This source packet was authored statically without executing Python, tests,
fixtures, workflows or native verification. Independent source review and
actual execution remain separate. Actual run, job, test outcome and artifact
identities remain unknown until root activates the reviewed controller once
and obtains original runtime evidence. The test result cannot grant
component, native, mathematical or main-publication acceptance.
