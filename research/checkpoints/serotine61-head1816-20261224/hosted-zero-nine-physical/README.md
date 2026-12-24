# One-module physical closing-witness gate

The sole target is `P196.N228ClosingPair1816.ZeroNineSuffix.PhysicalWitness`.
Its seven public theorem endpoints describe concrete complete finite words
satisfying the four actual closing-frame relations and returning a word with
prefix `[18,16,0,9,0]`. If the gate passes, this certifies an obstruction to
excluding that prefix using only those four frames. It does not produce a
First228 trajectory, a P196 solution, or a canonical repository-wide pass.

The module imports only the accepted `P196.N228ClosingPair1814.Core`.
The same 77 accepted source/object pairs used by the inverse continuation are
reused unchanged, with zero accepted recompilations and zero accepted replays.
Both dependency archives already exist in the checkpoint and are referenced
without copying them into this package. Model and ModelTrace are excluded.

The runner adds the exact variant `(77 accepted, 1 new module, 7 public,
0 private)` and enforces the single module name. Existing policy checks,
strict compilation, official same-object replay, imported endpoint audits,
resource limits, first-failure behavior, and partial evidence preservation
remain intact. The source stays as checkpoint `.lean.txt` input until it is
materialized inside the isolated hosted import root.

The new workflow has its own package path, exact source-file filter, output
directory, cgroup, and concurrency group. Changes to the separate Model or
ModelTrace drafts do not trigger a duplicate run of this witness gate.

Preparation performs static checks only. The original once-only search and
the accepted mathematical stages are not reexecuted. Actual compilation and
verification results will be recorded by the hosted job.
