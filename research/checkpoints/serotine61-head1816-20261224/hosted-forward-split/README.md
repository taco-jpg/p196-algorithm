# Isolated forward continuation after the recorded memory failure

This package checks exactly 158 new modules and 199 public theorem endpoints.
It reuses 78 accepted source/object pairs without recompiling or replaying them:
the original 74-pair foundation and Refresh, Data, Transfer, and Certificate0
from hosted run 51652642245. That original run remains a partial failure;
Certificate1 failed with an out-of-memory panic and produced no accepted object.

The new modules partition the already saved checks into at most 16 literal
prefixes per independent chunk. They include the corrected symbolic append
helper, 131 chunks, 20 phase compositions, five compatibility import wrappers,
and the unchanged Opening module. The source manifest and independent reviews
are pinned. No transition search or established proof is repeated during intake.

Each new module must pass a strict Lean 4.19 compile, official lean4checker
replay of the exact resulting object, and an imported axiom audit for every
public theorem. The runner records actual commands, timestamps, exit codes,
logs, and source/object/tool hashes. It stops at the first failure and uploads
all available evidence. A single stage runs at a time with one CPU, at most
8 GiB aggregate memory, and at most 1200 seconds per stage. The controller runs
outside the memory cgroup so it can preserve a failed stage receipt.

The original dependency archive and the shared accepted-prefixes archive are
already published. This package references them; it does not upload copies or
include a Lean toolchain. Official runtime and checker sources remain pinned.
The workflow has dedicated path filters and a separate concurrency group from
the earlier forward, inverse10, and minimal5 jobs.

This package was reconstructed after loss of the local execution environment.
The generic runner is byte-identical to the already published minimal5 runner.
The recovered manifest is newly serialized and is not represented as the lost
unpublished manifest. All 158 mathematical sources and accepted pairs retain
their exact published identities. No local native verification was run.

A successful scoped gate does not establish a canonical repository-wide pass
or resolve P196. Its endpoint claims are exactly those in the frozen sources.
