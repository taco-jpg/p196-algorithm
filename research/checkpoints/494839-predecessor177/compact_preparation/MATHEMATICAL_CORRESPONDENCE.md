# Compact continuation of the stopped FREE65 edge extraction

## Exact progress boundary

The original invocation remains `ORIGINAL_BYTES_RETAINED_NOT_ADOPTED` with
`AGGREGATE_OUTPUT_LIMIT`. Its ten physical originals total 268,307,636 bytes.
Their lossless custody is closed by handoff
`e8a51ca3fbd973ebb9fc0570f91c6986825a572f`, original index
`7038c884fd8b1cde7f743163291b3621da7adba6`, and physical index
`b470d5e37dde5b6f0b3f9d4050f44dcde3594a6b`.

The authenticated streams contain 141,284 complete source records, exactly
282,568 branch records, and 9,990 external-provider references. Every source
has both carry values. There are no partial lines, malformed lines or
incomplete source pairs. Their recorded requests leave exactly 18,245 states
without a written source obligation. The last recorded source is phase55,
old row59, extras `[2,7,7]`. No original final result is claimed.

The continuation first authenticates all three streams and checks this exact
boundary. It rejects a partial line or incomplete pair before performing any
new scalar substitution. This is deliberately a contract for these fixed
original bytes, not a general automatic retry mechanism.

## What is reused and what can be new

`retain_previous_records` reads only stored records and the original flat
edge table. It validates keys, prefix identities, recorded edge locators,
both-bit coverage, disposition totals and requested-state set differences.
It does not call `fixed_two_edges` or `decimal_exit`. Completed source keys
are skipped before the only scalar-substitution call in the continuation.
The old branch records remain in their original files and are referenced
by immutable pins; they are not reconstructed or rewritten.

The 18,245 pending requests are processed in increasing phase order. A new
request can arise only from a newly written branch whose target already has
a completed negative label in the immutable original memo inputs. The
original ONE/TWO/THIRD/FREE65/LATE65 classifications stay read-only. No
positive or unknown state is assigned a negative value. Existing literal
late-forest membership is reused; shorter negative labels remain explicit
provider obligations.

The exact complete `decimal_exit` and `fixed_two_edges` bodies are unchanged
from the independently reviewed original worker. Thus the only new
mathematical evaluation after a future activation is the previously
authorized two fixed scalar substitutions for a source whose original
branch obligations were not written. This is not a feasibility search,
recurrence rerun, incoming enumeration or classifier.

## Compact representation

The new node and branch streams contain numeric state keys and provider IDs.
One deduplicated `PROVIDERS.jsonl` table gives exact input/field/level/entry
locators and tested-bit coordinates, or exact literal-forest row locators.
The original input pins bind every referenced full memo row. Repeated full
prefixes, masks, provider descriptions and status strings are no longer
copied into every new branch.

`SOURCE_CONTRACT.json` gives the complete column order and disposition map.
`NEW_LEVELS.jsonl` contains one record per phase. It deduplicates physical
prefix literals, preserves retained source line/byte locators, and lists
new state keys separately. It does not deduplicate distinct state indices
or replace their original provenance.

The original 268 MB streams are read incrementally, not copied into a
second in-memory JSON document. Their already completed gzip/base64 custody
is reused unchanged. New output remains under the same 256 MiB aggregate
cap. The worker leaves 256 KiB reserved for failure and host receipts; the
host retains its existing 128 KiB reserve and aggregate observation.

## Finite Lean obligation and actual-row scope

For phases25–52, the intended finite obligation is
`ActualGuardedTripleForests.guardedTripleForestStepClaim` with gate `true`
and the unchanged shortest-prefix target guard. Destination forests may
include independently established ONE/TWO/THIRD providers. Those
memberships must be supplied separately; memo truth values are not proofs.

For phases53–64, the intended finite obligation is `forestStepClaim` with
`Terminal53Stronger79.terminalGuard`. Existing
`Terminal53Stronger79LateDelta.forests`, `steps` and `empty65` are reused
through the reviewed late forest transport. No phase55/56/57 profile is
introduced by this extraction. The two already-bound LATE65 rows retain
their separate source peer and do not prove any FREE65 state excluded.

Every saved edge absence remains
`SAVED_EDGE_ABSENT_FULL_FINITE_IMPLICATION_REQUIRED`. A subsequent Lean
certificate must quantify both carry bits and the complete accepted
`partialEdgeB` plus actual target guard. Neither absence from a graph nor
a completed negative memo label may be used as an impossibility premise.

## Resources, activation and failure

The worker remains limited to110 seconds, the outer child to120 seconds,
address space to2 GiB, and aggregate output to256 MiB. Per-invocation new
source/request/branch caps remain250,000/250,000/500,000. The retained
141,284 sources and282,568 branches are explicitly separate counters and
perform no new substitutions.

The single-input cap is explicitly changed from64 MiB to256 MiB solely
to admit the authenticated195,047,323-byte prior branch stream. The total
input cap remains512 MiB; all19 input files total319,750,597 bytes.
The original14 mathematical inputs are unchanged.

The continuation has distinct preparation, host and output directories.
Its bindings remain `ready=false`. No activation file is supplied. The
existing independent source/control-review gate and exclusive host/output
latches precede the one child launch. There is no retry loop. Failure
retains partial original bytes and never adopts a complete graph. No
worker, runner, scalar function, query, Lean compiler or native controller
has been invoked during source assembly and AST-only validation.
