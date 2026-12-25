# Bounded declaration diagnostic

This is an inactive diagnostic proposal for the unaccepted Fourth classifier at source051997372e4669e5eeb0d57a1669ccb0127ab0ed, SHA42c4d31cab2e4c941e5df5eeb53bf6867f07185c76a4a6ba3ddf7922ff167287. The actual original run51781628547 stopped before producing any target object; its empty compiler log gives no measured declaration hotspot.

## Preserved source

The instrumented source inserts one IO-only helper 和337 boundary calls. Removing the exact insertions reproduces all111080 original bytes, including334 declarations, candidate program, theorem statement, imports, options 和 the axiom query. The original639-byte imported audit is retained unchanged. The instrumented file is a diagnostic input only; it is not a repaired mathematical source or an accepted module.

DECLARATION_MAP_AND_INSERTIONS.json gives every original line, declaration name, insertion offset 和 exact text. The runtime verifier reconstructs both directions before a diagnostic can start.

## Observation channel

Lean4.19 wraps #eval 和 run_cmd in withIsolatedStreams, so IO.getStderr alone does not guarantee an immediate external event. The helper instead opens the dedicated progress file explicitly through IO.FS.Handle.mk, writes a boundary record, 和 flushes that handle. It also opens /dev/stderr on the fixed Linux runner. The original proof declarations do not access this instrumentation.

Each declaration boundary records the previous command returned from 和 the next command entered. Timestamps measure boundary-to-boundary elapsed time including instrumentation overhead. The result separately reports last-started, last-returned, currently-open declaration, 和 completed interval costs. Reaching a later boundary after an elaboration error is not proof acceptance. A missing boundary alone does not establish an internal cause.

Official profiler=true 和 profiler.threshold=10 add completed-component timing output. That raw output is preserved; no unvalidated profiler parser is used.

## Bounded run

A15-second IO-only calibration must first return both flushed marker records. Then one fresh classifier invocation has a300-second wall ceiling, one CPU,8GiB address-space cap, unchanged strict flags 和 original proof options. The combined wrapper has a360-second ceiling for calibration, diagnostics 和 evidence capture. There is no -o output argument, official replay, imported audit, accepted-module record, ledger entry, or old-proof execution.

The invocation intentionally omits -o. It therefore does not measure the original .olean serialization or export cost. Even if all334 original declarations return within300 seconds, that observation neither resolves the original20-minute failure nor identifies its cause. A complete instrumented source pass is not proof acceptance; any later export investigation requires a separate bounded scope.

The seven accepted original inputs are restored using the actual original controller's unchanged restoration functions from a separately pinned checkout. Foundation 和 SixSupport are the minimal project closure; the other five inputs remain unchanged unused context. RESTORATION_CONTRACT.json distinguishes historical restoration from this new diagnostic event. Original runtime/provider hashes are retained. No original payload was fetched during this preparation.

## Current validation

The insertion forward/inverse construction 和 original declaration inventory were checked in V8. Official Lean4.19 API sources were read directly. A local Python syntax/instrumentation check could not run because no execution environment is selected for this turn. That check is therefore pending, and the inactive workflow requires py_compile plus the exact insertion verifier before any provider or Lean invocation. Native marker calibration 和 profiling remain unattempted.

REQUEST.json stays UNFROZEN with genuine null activation-base 和 root-review bindings. Root alone owns review, freeze 和 activation. No workflow is installed by this packet. Canonical111 source 和 its independent root review are preserved separately.
