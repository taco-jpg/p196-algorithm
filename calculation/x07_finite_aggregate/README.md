# X07 finite aggregate receipt gate

This is a source prototype. Its Python integrity tests have passed; no aggregate
Lean proof has been accepted by this prototype, and no finite leaf is inferred
accepted from a source file, a partial numeric check, or a completed job alone.

## Exact proof boundary

The reviewed finite source is `73399d4df9baa37f933f2bf4f3289ab1ee5103aa`,
run `51574127050`, attempt 1. The unchanged finite driver is pinned at
SHA256 `72cff5e388937ff22f6137855f284fe46b3e151bef7702f06357b65187119bfb`;
its corrected source plan is pinned at
`3a6a8fd8d4dcf6fba650d9785daa11b225c520b3eaf69a647f5f88edde76b053`.

The importer requires all 61 leaf artifacts, all sixteen copies of Data/Checks
receipts, and all eight preparation artifacts. It validates the whole cohort;
only the 63 unique source-bound modules are installed. Common objects from
different shards must agree byte for byte. Both original dependency snapshots
of every receipt must match the exact restored sources and objects.

The accepted-base example pins source
`8478730def58b284783bf19ec343d9ca0984b998`, run `51573772158`,
artifact `17763805166`, and its exact ZIP and original verification-report
digests. This accepted103 base does not yet establish the new +2107 consumer's
CoupledInitialSlack/CoupledSecondRankCaps dependencies. The manifest records
that limitation. An exact later accepted base must supply those objects;
the gate blocks on missing or mismatched dependencies and does not broadly
rebuild them. The exported native replay ledger is never used or installed.

## What is checked

GitHub's authenticated run/artifact metadata is queried again during intake,
so a modified local inventory cannot substitute another artifact. ZIP SHA256,
byte count, safe extraction, and the complete extracted file set are checked.
The extracted package is bound directly to its original ZIP, not merely to
self-reported hashes inside a mutable receipt.

Each module must carry the exact source commit, source hash, public endpoint
list, original preparation receipt hash, unchanged protected inputs, pinned
official checker revision and invocation, and all three successful phase
records. The phase records must equal their original process records, have
zero exit status and no timeout, retain the resource bounds, and bind all
stdout/stderr/resource logs. Compile/replay/audit commands are checked.
The audit source is reconstructed exactly, and the original axiom parser
requires exactly the expected endpoints and only the existing allowed axioms.

Sources and objects are checked before installation, after installation, before
and after each new aggregate proof, and at final acceptance. Historical imported
receipts remain unmodified and explicitly historical. There is no synthesized
`kernel-replay-ok.json` and no new leaf replay claim.

## Fresh work performed by this gate

The selected aggregate modules are FrontTriplePotential, FrontTripleReturn,
CoupledRankCertificate, and the root-owned CoupledCertifiedReturn consumer. Only these
four modules are sent to the original, unmodified `Gate.verify` implementation:
direct Lean compilation, a new official lean4checker process, and an exact
endpoint axiom audit. The foundation's plan-location setting is configured
to hash the aggregate manifest; its source code is not edited.

The final consumer uses the exact namespace
`X07AdaptiveZeros.front_triple_concrete_budget`, together with
`CoupledRank.base_checks` and `CoupledRank.local_checks`. Its three source-only
endpoints discharge the finite hypotheses of the existing conditional +2107
result. They retain the actual mathematical assumptions `20≤r`, `1≤m`,
`2≤s`, and the specified ordinary-orbit equality. This does not resolve P196.

The three assembly sources are preserved under the excluded checkpoint root
`research/checkpoints/x07-finite-aggregate-5c8c/lean/`; the root-owned consumer
retains its original `x07-coupled-certified-return-5c8c` checkpoint location. The registration lists
their exact fourteen endpoints and source hashes. They are not silently
activated in the verified tree.

## Execution artifacts and scope

`manifest.example.json` is an explicit, reviewable example, with exact known
finite/base pins and the pending base limitation. Its aggregate registry hash
must match the final integrated source tree. The actual checked-out aggregate
commit is supplied externally as `--source-commit` (normally GitHub's
`github.sha`), avoiding a self-referential commit pin in a file.

`workflow.template.yml` is intentionally outside .github/workflows. It is not
activated by this checkpoint. It preserves preparation/intake and each fresh
aggregate module independently, including failures. The final summary only
passes after all historical and fresh checks succeed. A failed or incomplete
phase cannot be promoted by the summary.

The discover action only downloads and pins artifacts after the finite run
completes successfully. Prepare validates all historical evidence and restores
the exact dependency objects. Verify operates on one configured aggregate slot.
Finish rechecks the historical evidence and every fresh receipt. Logs and
receipts distinguish these stages; download success is not mathematical
acceptance.

## Tests

`python3 -B -m unittest discover -s calculation/x07_finite_aggregate -p test_intake.py -v`

The tests use explicitly synthetic metadata/object fixtures; they do not claim
a Lean theorem. They exercise cross-run/source substitutions, missing or failed
phases, stale/nonfresh processes, no-op or wrong-module commands, relaxed limits,
checker replacement, forbidden axioms/sorry output, source/object/log tampering,
wrong audit endpoints, dependency snapshot changes, mismatched shard copies,
modified evidence, duplicate JSON keys, ZIP traversal/duplicates/symlinks,
extraction substitution, missing ZIP digests, and incomplete artifact cohorts.
A test also asserts that the new gate inherits the identical original
`Gate.verify` method rather than a reimplementation.

The completed review fixes also retain all inherited Git-blob and absent-file
checks, and make discovery resumable by validating existing extractions against
their pinned ZIPs. Incomplete copies in the downloader-owned cache are restored
from the same immutable archive. A real Local2 receipt from run51574127050 was
checked with its genuine shard2 preparation artifact: all original phase/log,
source, object, checker, and exact endpoint checks passed. That partial fixture
did not install or validate a complete restored dependency closure and makes no
new mathematical acceptance claim.
