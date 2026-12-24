# Finite physical triple projection — isolated new-target gate

Status: both source reviews 和 preparation binding controls are complete. Root controller review passed. Actual new-target compilation, official replay, 和 imported endpoint audits remain pending. The existing StationaryTripleCycle pair is already accepted. This package copies it without recompiling or replaying it.

## New mathematical target

`P196.UniformSixRelaxationProbe.FinitePhysicalTripleProjection`, source SHA256 `d43b11fd2fe4a82df664d7bb5b192128bf2e57f204f238db6374d97733c46483`, has four endpoints: `fields_valid`, `fields_step`, `fields_finite_projection`, 和 `first228_finite_projection`.

The finite endpoint uses actual fields on one fixed coordinate window. It requires `s+n+1≤T`, `K+5<M`, the stated origin margin through row `s+n+1`, two actual uniform columns `K+3` 和 `K+4` through row `s+n`, 和 column `K+3` at the extra final row. It supplies the accepted stationary `Step` relation for each of the `n` actual transitions. The predecessor column 和 inlet are shared actual fields.

The result does not establish saved-SCC membership, enumerated-graph completeness, graph-to-physical realization, a periodic hidden trajectory, an all-time fixed-column margin, or P196.

## Exact accepted dependencies

The parent is the actual Eight/SevenPorts receipt commit `1008d5f93a3d4f77b172f6e3acfcd10d0c2c48c5`. All 134 selected accepted module records 和 all 448 existing input-file bindings from that gate remain unchanged. The two old target source files remain harmless historical inputs; their objects are not added to this target's import context.

The only added accepted pair is `P196.UniformSixRelaxationProbe.StationaryTripleCycle`: source `cef26be5d5ddd9430bff5b48c74fa9695f33dceb5589ea63e0f2cadc769a8240` (6,411 bytes), object `d3f77a72816dbfafbf3dc425d39dc3213a2a7b863300aae8dfa1512c517940ba`. Its original run `51592930800` completed strict compilation, identical-object official replay, 和 five imported audits. Its full imports are four installed Init modules; its project import closure is empty. The original 128-pair context is an exact subset of the selected accepted context.

Artifact `17770263845` is pinned to 20,331,363 bytes 和 SHA256 `502f249cb395e422b47fe8fb6a6f1306976629d305f28de46d402fdf41cbf3a2`. The helper compares ten archived raw evidence files to preserved hash-bound public bytes, then copies only the old source/object. The historical object size was not recorded: it stays null until actual transport, with a 32 MiB bound 和 mandatory exact SHA256. No receipt is rewritten or assigned to a new object.

The new complete context has 135 accepted pairs 和 451 files; the target reaches 118 project imports. Both original process roots 和 relocated copy paths remain explicit. `MATERIAL_FILES.json` binds every added public evidence file.

## Verification contract

The controller is an exact eight-replacement successor of the accepted Eight controller. Nine verification/transport functions are byte-identical. The wrapper performs exact accepted-object restoration before the unchanged new-target strict build, official replay of that actual emitted object, 和 four imported endpoint audits. Lean 4.19.0, the pinned official checker, one thread/CPU, 8 GiB, 和 the existing per-process time limits remain unchanged. The GitHub token is removed from Lean/checker environments.

Every actual outcome is retained. The unchanged copy-only publisher exports an individually accepted new target with exact source, object encoding, raw actions, logs, 和 audit source. No success is inferred from prepared metadata.

## Isolation

Proposed branch: `research/d13-finite-physical-triple-ci`. Main is untouched. This prepared package has not been activated, has not downloaded the artifact, 和 has run no compiler, checker, graph query, or census. Root owns review 和 activation.
