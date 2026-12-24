# D2 next32 sources 和 grouped range assembler

**Status: `UNCOMPILED_PENDING_NATIVE6_CALIBRATION`.** 这 checkpoint preserves 32 generated D2 proof sources 和 a separately reviewed grouped range assembler. No new mathematical endpoint is accepted by 这 publication.

Parent commit: `eb084e9d2867fa461635aca2602f88f665ec5a23`. Parent tree: `47a74df94df9d1168e984649d509b4aa376f4e9f`. Every native6 workflow, control, asset 和 source remains unchanged. New Lean files stay outside the active registry in `research/checkpoints/`.

## Exact scope

| Material | Recorded outcome | Remaining gate |
|---|---|---|
| 32 D2 source leaves | One successful source-generation invocation; 24,812 source bytes; exact source 和 interval reviews | Actual strict build, official same-object replay 和 endpoint audit for each leaf |
| Prior 78 manifest records | Original JSON record text preserved | Status follows the original accepted or pending evidence |
| Grouped assembler `87ff37c8…` | AST 和 exact inverse-diff checks; independent source/API/control review | Renderer never invoked; no summary generated or accepted |
| Native6 calibration | Two reserved 256-index intervals tracked separately | Both require actual strict/replay/audit PASS before staging the next gate |

The new sources cover 7,872 pending indices. Existing accepted source coverage remains 704 indices, 和 512 indices are reserved for native6. Remaining unassigned coverage is 210,400 indices: `704 + 512 + 7,872 + 210,400 = 219,488`.

The source-generation record does not evaluate `sourceCheck`, compile Lean, replay an object, invoke an intake, or query a graph. The complete retained inverse, full source coverage 和 `HeadRigid 7` remain separate proof obligations.

## File map

| Path | Contents |
|---|---|
| `next32/sources/P196/NeutralNineCap/DepthTwoProduction/` | Exact 32 generated Lean sources |
| `next32/manifest.json`, `next32/STATUS.json` | Original generator output 和 explicit pending status |
| `next32/generation/` | Selection plan, prior78 manifest, invocation start/terminal receipt, logs, root review 和 handoff |
| `next32/tooling/` | Exact `a703e3a9…` generator 和 selection wrapper; no publication rerun |
| `next32/reviews/` | Independent `519329c5…` exact-source/coverage review |
| `grouped_assembler/` | Frozen `87ff37c8…` source, contract, three replacement blocks, unified diff 和 reconciliation |
| `grouped_assembler/history/` | Original `29f90bb3…` assembler 和 initial `47d7f7ba…` source |
| `grouped_assembler/reviews/` | Independent `af13f053…` source/API/control review |
| `CHECKPOINT.json` | Scope, status, counts 和 dependency pins |
| `FILES.json` | Exact original path, bytes, SHA256 和 Git blob ID for every other member |

## D2 intervals

Each interval uses the unchanged D2 production predicate. Start is inclusive; end is exclusive. Partial blocks avoid accepted or reserved ranges.

| Source module suffix | Start | Count | End |
|---|---:|---:|---:|
| `Source000064Count000256` | 64 | 256 | 320 |
| `Source000320Count000256` | 320 | 256 | 576 |
| `Source000576Count000256` | 576 | 256 | 832 |
| `Source000832Count000256` | 832 | 256 | 1088 |
| `Source001152Count000256` | 1152 | 256 | 1408 |
| `Source001408Count000256` | 1408 | 256 | 1664 |
| `Source001664Count000256` | 1664 | 256 | 1920 |
| `Source001920Count000256` | 1920 | 256 | 2176 |
| `Source002176Count000256` | 2176 | 256 | 2432 |
| `Source002432Count000064` | 2432 | 64 | 2496 |
| `Source002752Count000256` | 2752 | 256 | 3008 |
| `Source003008Count000256` | 3008 | 256 | 3264 |
| `Source003264Count000256` | 3264 | 256 | 3520 |
| `Source003520Count000256` | 3520 | 256 | 3776 |
| `Source003776Count000256` | 3776 | 256 | 4032 |
| `Source004032Count000256` | 4032 | 256 | 4288 |
| `Source004288Count000256` | 4288 | 256 | 4544 |
| `Source004544Count000256` | 4544 | 256 | 4800 |
| `Source004800Count000256` | 4800 | 256 | 5056 |
| `Source005056Count000256` | 5056 | 256 | 5312 |
| `Source005312Count000128` | 5312 | 128 | 5440 |
| `Source005504Count000256` | 5504 | 256 | 5760 |
| `Source005760Count000256` | 5760 | 256 | 6016 |
| `Source006016Count000256` | 6016 | 256 | 6272 |
| `Source006272Count000256` | 6272 | 256 | 6528 |
| `Source006528Count000256` | 6528 | 256 | 6784 |
| `Source006784Count000256` | 6784 | 256 | 7040 |
| `Source007040Count000256` | 7040 | 256 | 7296 |
| `Source007296Count000256` | 7296 | 256 | 7552 |
| `Source007552Count000256` | 7552 | 256 | 7808 |
| `Source007808Count000256` | 7808 | 256 | 8064 |
| `Source008064Count000256` | 8064 | 256 | 8320 |

Data source: `0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74`. Production: `556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4`. Generator manifest: `3e2b998d032afd08e2735e74534b8d49d9a7075ad38ed6964986ea33cc502a35`.

## Grouped assembly contract

The separate renderer preserves every original accepted-receipt, source/object, runtime, axiom, context, dependency 和 contiguous-range check from `29f90bb3…`. Each generated module imports at most 16 interval certificates. Balanced `ValidRange.join` applications give local join depth at most 4. Two explicit support imports make the maximum total 18 imports per module.

Higher-depth summaries carry the same explicit `hI : D2Inverse` through every imported theorem 和 join. Final `full_range` 和 `full_fin` statement templates remain byte-identical. Intermediate summaries receive pending source metadata without an object hash. Each requires its ordinary proof gate before a dependent summary can be accepted.

No renderer invocation occurred. No summaries were generated. The initial textual-template diagnostic remains in history; the final spelling correction restores the original Python escape while preserving emitted Lean.

## Publication validation

Catalog generation/checking, repository-maintenance tests 和 canonical changed-only validation are publication checks. Actual logs 和 receipts remain outside the candidate tree. These checks do not promote pending sources or summaries to mathematical acceptance.
