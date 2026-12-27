# Phase53 Data / Partition / InitialContexts synchronized split

Status: **CLOSED_SOURCE_IMPORT_REVIEW_NATIVE_PENDING**. All **373** independent static checks pass. No source or API correction is required.

## Exact sources

| Physical module suffix | Current source | Role |
|---|---|---|
| Terminal22Selected16Phase53FourGuardData | b9cec3d32cbc90df810739f1ba371b8db809aa49 | Two unchanged public literal definitions; imports Std only |
| Terminal22Selected16Phase53FourGuardPartition | d4bb07983789426ced744acb5cba62e7328b9a7d | Imports Data; retains all ten theorem bodies 和 ten print requests |
| Terminal22Selected16Phase53InitialContexts | e71c5db6ecedb37366df41e0a2b0a880074e74bb | Imports Data 和 unchanged CarryGuards; retains all eight declarations 和 six print requests |

Author HANDOFF: `39198b6d6991e6132864855ad7d4f4b6da05b52a`.
Author INDEX: `6a720392194ce2069c50cb9e42538c5b321fe2c6`.
Current API: `36095d63314f1ac5ea25abc8d6a9f1819313dfba`.
Exact delta: `509f62f2409457a1225260c116142884fd96ec65`.

## Whole-byte preservation

The exact 1,962-byte definition block moves once from original Partition `696e623845cd48e605097f8059f4318c9270434a` into Data. The public namespace remains `W20ScalarT240.Terminal22Selected16Phase53FourGuard`; the global names `rejected53` 和 `retained53`, their full types, bodies, comments, literal order 和 options remain exact. Both definitions use only Std List/Nat syntax.

The complete revised Partition is the original source with that block removed 和 the one Data import inserted. The complete revised InitialContexts is original `a383dd840a7dec2c13a1642e3ef8909ea43cde60` with only its first import replaced. Both transformations pass full forward/reverse checks. The new Data source is reconstructed exactly from the original namespace/options block 和 moved text.

All 20 own declaration records retain exact full/type/separator/body bytes, logical names 和 privacy. Every UTF-8 source interval 和 pin is checked. The two moved definitions are the only physical-module changes. The ten called API records retain the same declarations; the retained53 caller record is correctly rebound to the new Data source. The other nine complete caller records are unchanged. All 16 historical print requests remain in their original theorem modules; Data adds none.

The previous FourGuard 和 InitialContexts mathematical reviews are reused. In particular, the closed InitialContexts review `eccde860f80294da58fa453873fdcdfba1855882` remains applicable to its byte-identical proof bodies. No guard, literal decision, carry calculation, trajectory, or Lean theorem was reevaluated.

## Import closure 和 synchronized adoption

InitialContexts directly imports Data 和 CarryGuards `54a0d2fcde031876937696a7524349d4eb8a1d3b`. Its complete dependency projection, derived from the retained guard2 import metadata `ac6d8ecee1474539f679e17f623dbbf972241cc2`, contains three current source modules 和 the same 25 accepted foundation records: 28 modules. Neither FourGuardPartition nor Forced24HeadsPhase53Partition is in that closure.

Adding the independent FourGuard target gives the proposed four-source / 25-original / 29-module union. This is an unfrozen metadata projection, not a change to guard2 or another native cohort. Existing original records, qualifications 和 raw gates remain untouched.

**Data 和 revised Partition must be selected together wherever Partition is present.** Combining new Data with old Partition would redeclare the same two global constants. The archived originals remain history; no compatibility import of old Partition is part of the new source map. Existing downstream theorem consumers need no statement/body edit because all public names remain identical.

## Execution boundary

No numerical evaluator, physical predicate, original query, Python/Lean compiler, fixture, native source, original endpoint or raw object was invoked. No activation or native scope was changed. All three source variants remain native pending.
