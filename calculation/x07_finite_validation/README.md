# Focused X07 finite-certificate validation

This checkpoint activates **61 unchanged certificate leaves**, plus two shared
modules, for isolated validation. It does not assert that the complete triple
budget or the coupled rank certificate has been accepted. Every selected leaf
must compile, pass a new process of the official Lean4Checker, and pass the exact
public endpoint axiom audit. Aggregate acceptance is a separate later action.

## Frozen inputs and scope

- Parent checkpoint: `3640a158484b70b036a2a96d0bc72dd84ed22755`.
- Six triple leaves: `FrontTripleCertificate.Chunk0` through
  `Chunk5`, with 57 ordinary-kernel Boolean rows each.
- Eighteen coupled base leaves: `CoupledRankCertificate.Base1` through
  `Base18`, with 19 rows each.
- Thirty-seven coupled local leaves: `Local0` through `Local36`,
  with 48 rows each except the last leaf's 33 rows. Together these cover the
  1,761 retained state indices exactly once.
- Leaf bytes and Git blobs come from checkpoint
  `c07bfe5904a2bd78300011c1c4c0f4319e5e0cc4`.
- Shared `CoupledRankData` is the repaired source from
  `032d1f09b5b4377fff8282e19825ddb602dbb58b`, SHA256
  `b1343a33e01412869635c65126a5c3aa1bbd04d220a7bea0ac7bbf8aacae178c`.
- Shared `CoupledRankChecks` remains SHA256
  `23e50b7024875b124e2471859dde8ba158ea777e25f1d98b9fbe518fb96e829e`.
- There are 73 leaf endpoints and six shared endpoints, 79 distinct endpoints
  in total. A shared module is independently compiled and replayed once in each
  shard. Repeated common receipts are not additional mathematical results.
- The toolchain, Lake configuration, allowed-axiom policy, official verifier,
  official source scanner, and existing 88-module X07 registry are unchanged.

The machine-readable [plan](plan.json) contains every module, exact public
endpoint, source SHA256, original Git blob, checkpoint origin, row count, and
shard assignment. The added registry fragment gives the official source rules
complete module coverage; registration itself supplies no proof acceptance.

## Eight bounded shards

The plan uses deterministic longest-processing-time greedy assignment, with
at most eight leaves per shard. Costs are empirical compile estimates:
165 seconds per complete triple chunk, 6.84 seconds per base row, and
5.63 seconds per local row. Replay, audit, and setup time are additional.

| Shard | Leaves | Estimated compile seconds | Assigned leaf suffixes |
| --- | ---: | ---: | --- |
| 0 | 8 | 1741.08 | Local0, Local8, Local16, Local24, Local32, Base2, Base10, Base18 |
| 1 | 7 | 1611.12 | Local1, Local9, Local17, Local25, Local33, Base3, Base11 |
| 2 | 7 | 1611.12 | Local2, Local10, Local18, Local26, Local34, Base4, Base12 |
| 3 | 7 | 1611.12 | Local3, Local11, Local19, Local27, Local35, Base5, Base13 |
| 4 | 8 | 1656.63 | Local4, Local12, Local20, Local28, Local36, Base1, Base6, Base14 |
| 5 | 8 | 1670.88 | Local5, Local13, Local21, Local29, Chunk0, Chunk3, Base7, Base15 |
| 6 | 8 | 1670.88 | Local6, Local14, Local22, Local30, Chunk1, Chunk4, Base8, Base16 |
| 7 | 8 | 1670.88 | Local7, Local15, Local23, Local31, Chunk2, Chunk5, Base9, Base17 |

Each matrix job has a 100-minute wall bound and one Lean thread. Every compiler,
checker, and audit invocation receives an 8 GiB address-space limit, a
1,200-second CPU limit, and a 1,200-second wall limit. A timed-out or interrupted
phase is incomplete or failed; it is never treated as evidence that a finite
predicate is false. A failed leaf does not prevent independent later leaves from
running. The shard fails at the end unless both shared modules and every assigned
leaf have passed. A job timeout can leave later leaves unattempted, while already
uploaded leaf artifacts remain available.

## Verification sequence

The workflow runs repository-maintenance regression tests, the focused driver's
integrity regression tests, and the unchanged official source rules. It regenerates
the research catalog with the existing catalog generator, checks it and local
references, and exports the generated patch. It never hand-edits generated indexes
or starts the whole-project kernel gate.

Each proof job checks all source pins, the exact allowed-axiom policy, and the
compiler version. It downloads only dependency artifact
`x07-dependency-closure-51561686264-1` from accepted84 run
`51561686264`, attempt 1. The manifest and official report must match their
source commit, toolchain, verifier, scanner, and file hashes. Recovery checks the
complete required source import closure before copying any usable object.
Unselected dependency cache objects retain that provenance explicitly.
Recovery does not manufacture fresh acceptance or a replay-ledger entry.
A missing or mismatched dependency is recorded and blocks only consumers that
need it; no broad fallback rebuild of accepted source is performed.

The official Lean4Checker source is cloned from the unchanged verifier's upstream
repository at tag `v4.19.0`, exact commit
`e11f65c651edd58d68ba260015d2bfde5102cd7f`. Its source checkout must be clean.
Its compiled executable is smoke-tested and hashed. Each selected module then
uses this sequence from the project's `lean` directory:

```text
lake env lean -j1 -D Elab.async=false -o EXACT_OBJECT_PATH MODULE_SOURCE
lake env OFFICIAL_LEAN4CHECKER_EXECUTABLE MODULE
lake env lean -j1 -D Elab.async=false EXACT_AUDIT_SOURCE
```

There is no unsupported checker flag, custom kernel, replay-cache shortcut, or
ledger write. Stale selected objects and traces are removed before compilation.
Every replay uses a separate process. Source and dependency snapshots are hashed
before and after verification. The audit imports that module and prints exactly
the endpoints in the plan. Parsing uses the same axiom-output regular expression
as the unchanged official verifier. Missing, unexpected, or conflicting endpoint
output is rejected. The only allowed axioms remain
`propext`, `Classical.choice`, and `Quot.sound`.

## Durable evidence

The workflow uploads preparation evidence and a separate artifact immediately
after each completed shared module and each leaf slot. A failed verification is
also uploaded before continuing. Every selected-module artifact contains:

- the exact source and available compiled object;
- a durable phase-start record and phase completion record;
- compiler, fresh-checker, and audit stdout/stderr;
- exact commands, resource limits, exit status, elapsed time, and GNU time output;
- before/after dependency source/object hashes;
- requested and observed endpoint axioms;
- exact source origin, input hashes, checker identity, and final status.

A receipt can say `passed` only when all three phases succeed on unchanged
inputs. Otherwise it remains `failed`, `blocked`, or `incomplete`.
The final shard summary explicitly records that aggregate 61-leaf acceptance has
not been performed. No proof budget or return-growth theorem becomes unconditional
merely because one shard passes.

Artifact names include run ID, run attempt, shard, and module slot. Preparation
artifacts preserve the upstream manifest and official report; the per-leaf
dependency snapshot identifies the exact inputs used. No existing source,
checker, or verification policy is weakened to obtain a pass.

## Launch and reproduction

The new workflow is [research-x07-finite-shards.yml](../../.github/workflows/research-x07-finite-shards.yml).
It is isolated to the dedicated push branch
`research/x07-finite-certificates-5c8c105226cc` and also defines
`workflow_dispatch`. This preparation commit itself updates no branch or ref.

For a checkout of the exact preparation tree, the standalone command interface is:

```bash
python3 -B calculation/x07_finite_validation/driver.py prepare --shard 0 --out /tmp/x07-finite --artifact /tmp/x07-accepted84
python3 -B calculation/x07_finite_validation/driver.py common --shard 0 --slot 0 --out /tmp/x07-finite
python3 -B calculation/x07_finite_validation/driver.py common --shard 0 --slot 1 --out /tmp/x07-finite
python3 -B calculation/x07_finite_validation/driver.py leaf --shard 0 --slot 0 --out /tmp/x07-finite
python3 -B calculation/x07_finite_validation/driver.py finish --shard 0 --out /tmp/x07-finite
```

The workflow supplies all assigned leaf slots in order and checkpoints each one.
The commands above describe the interface, not a completed Lean verification.
