# Narrow, exact admission from immutable original receipts

## Concrete result of this review

OddFourFourNine V2 has one original source compile, one replay of that same object, 和 one successful full-two-endpoint audit. Its failed V1 compile remains separate. The actual V2 source requires `selected < E`; this admission cannot be reused as a statement with only `selected < L`.

AfterFirstFour has an original successful source compile 和 object replay, followed by a failed original audit. The corrected audit succeeded against the identical existing object. The correction qualified two namespace opens, adding 48 bytes without changing either complete type example. The first audit-wrapper attempt failed before process launch because its dependency-reuse receipt was missing. The second wrapper added that receipt 和 ran only the audit. No source compile or object replay was repeated.

## Changes that remove observed repetition without weakening admission

### 1. Admit immutable stage triples, without requiring a rewritten aggregate result

Use a compact completion record with these exact fields:

- Current source bytes/SHA256/Git blob 和 its already-completed independent source review.
- Exact target object bytes/SHA256/Git blob.
- Original compile receipt 和 log.
- Original same-object replay receipt 和 log.
- Successful full-type audit source, receipt, log, full endpoint table 和 parsed axiom sets.
- Activation, runtime authority 和 copied dependency receipt identities for each stage.
- All previous failure identities, retained as history.

The combination is valid only when all three successful stages bind the same source 和 object, the audit contains the complete intended types, the runtime is the accepted runtime, 和 every copied input remains exact. This permits the actual AfterFirstFour recovery while leaving its original `FAILED` module result unchanged. A new completion record cannot silently turn the failed original audit into a successful stage.

### 2. Preflight audit names 和 helper prerequisites before launching a process

The preserved ThreeFourNine failure was caused by short expected endpoint names passed to a pure parser after all three native stages had succeeded. The AfterFirstFour wrapper failure was caused by a missing receipt before `Popen`. Both are concrete data-contract failures.

Before a future launch, verify that the expected endpoint names equal the metadata's fully qualified names; validate all full audit examples 和 namespace imports against exact reviewed source metadata; create the required dependency-reuse receipt; validate its membership 和 hashes; validate the activation 和 runtime. This moves only data validation before execution. It cannot establish Lean elaboration or replace the actual full audit.

### 3. Reuse a reviewed controller by exact identities, then review only its changed spans

Keep a controller authority record containing its payload tree, control hash, native block hash, `run_stage` hash, complete runtime authority, scope 和 independent verdict. If these fields remain exact, an original admission review needs the actual output receipts 和 a direct binding to that authority. It need not reconstruct the entire historical controller proposal again.

For a wrapper change, record exact forward/inverse text spans, authenticate unchanged function bodies, inspect the one altered behavior 和 bind the actual new receipt. The AfterFirstFour wrapper required one receipt/snapshot span change; both versions retained the same sole audit call. Its original compile/replay controller already had a 2,108-check independent review, which this review reused by exact control 和 driver hashes.

### 4. Keep one content-addressed input inventory per actual workspace

Store one table of actual source/object/trace identities 和 their accepted suppliers. Each stage should bind that table's exact hash, with before/after immutability checks. The admission record can reference the complete immutable table while showing the semantic import closure separately.

This avoids repeatedly embedding the same 133 accepted copied files in multiple controller reconstructions. It does not remove the actual copy/hash check on a new filesystem or permit a descriptor to stand in for unread bytes. The audit-only work snapshot here contains 147 files, including later uncompiled sources; it must not be mislabeled as 147 accepted dependencies.

### 5. Separate literal audit identity from independent rendering style

The source review's expanded type can contain additional parentheses while remaining equivalent to the actual literal audit. Bind the exact literal audit bytes used by the compiler 和 the exact public source header; retain the independently checked expansion as a separate field. Do not require unrelated renderers to be byte-identical unless they claim the same serialization contract.

This prevents the reviewer-only comparison error preserved in this review. It does not permit type weakening: the complete actual literal audit remains checked 和 compiled, 和 the full public source contract remains pinned.

### 6. Make failure categories explicit in the original receipt schema

Preserve distinct statuses for prelaunch failure/native0, source compile failure, same-object replay failure, audit elaboration failure, 和 post-native metadata/parser failure. Record successful stage identities even when a later stage or parser fails. Never infer a successful module merely from a successful process exit, 和 never infer a native attempt from a wrapper exception before `Popen`.

These categories would have made the AfterFirstFour prelaunch failure, its earlier audit failure, 和 the ThreeFourNine endpoint-name interpretation immediately distinguishable without any proof rerun.

## Checks that remain mandatory

Actual source compilation, same-object kernel replay 和 full intended type/axiom audit remain required. Exact source/object/runtime/dependency identities, original raw logs, resource limits, successful stage receipts, prior failures 和 Root's distinct final admission remain required. These proposed changes affect packaging 和 ordering of data checks only. No runtime/controller implementation was changed by this review, 和 no measured time saving is claimed.
