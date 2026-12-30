# Uniform head guards: reviewed readiness repair

The beta-repaired Lean source remains uncompiled. The first proof failed in its opening-head bridge; the second run stopped in a synthetic readiness test before its proof step. Both outcomes remain immutable history.

The explicit infrastructure baseline changes only tools/test_archive_attempt_processes.py over the original canonical baseline. The child writes and closes its PID in a sibling temporary file, then replaces the readiness filename. The reader, timeout, PID-reuse assertion and every other test byte remain unchanged. Full unittest discovery still runs.

This input has two parents: the failed metadata input and the infrastructure-only baseline. Canonical changed-source selection uses the latter, with the original Lean/registry/verifier/parser context and no new target module. Controller8456 and its additions-only guard remain unchanged. The patched test is a new baseline pin with exact old/new provenance; it is not labeled unchanged original-baseline content.

Only HeadGuards is a new proof result. Its99 imports, five endpoint inventories, one fresh official replay, zero accepted-unchanged replays, permitted axioms and exact exported replay key remain required. The whole verifier invocation keeps one CPU,8GiB address space,1200CPU seconds,1200wall seconds and the original headroom guard.

Checkout depth4 retains both parents and the original baseline. The ancestry check, historical-fetch block, metadata commands and hidden-file retention remain unchanged. No verifier/parser/Lake/axiom policy or proof criterion changes are included.

Activation requires exact input review and existing lifecycle checks. This preparation invokes no test, compiler, checker or solver and creates no ref.
