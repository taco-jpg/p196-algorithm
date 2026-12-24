# MixedPredecessorPrefix repaired verification packet

Status: INACTIVE RETRY CANDIDATE. The first actual strict compilation failed; no endpoint from that run is accepted. This immutable child prepares the reviewed proof repair and the full imported type audit. Root91 owns review and sole-branch activation.

## Actual failure and exact proof repair

The unchanged owner10/25 source at `03f63643660af9cf5872b03cc3c5c2f3c10186d1` is preserved as `sources/MixedPredecessorPrefix.original.lean.txt`: 9,000 bytes, SHA256 `00067a389ce984b8df1042246cbba456c014ce6b79c96d079b62b6274d4c95d8`.

Run `51661652488`, job `159692110664`, failed strict compilation at the original line 64. Its immutable evidence is in `5008963f86237b109b86d0bbbd403f0d5f18162f`, under `reports/research/Serotine91MixedPredecessorPrefix/51661652488_1/`. The 1,544-byte compiler log has SHA256 `fa78714c113a27795a4cea7669ab0045062fb4ba2ae12223766c4875a8584c02`. The run executed one native stage and accepted zero endpoints; replay and imported audit did not run.

Root91's source repair is frozen at `3aef5629f4fc1a8adddfaa5b0106a5068c257aff`: 9,474 bytes, SHA256 `6c0c3328c3b1872e660689b530045b4133e5b4fb187e3f393e024039bddf593a`. The unchanged `repair1.json` records its one replacement of the failed proof line by explicit remainder, quotient, and reflected-carry reasoning. All six statements and imports remain unchanged. The repair is a candidate until the actual three-stage verification passes.

Preparation pins and retrieves the original source, repaired source, root's proof-diff record, and actual failed compiler log. It reconstructs the repaired bytes by applying exactly the recorded single proof-block replacement to the original source. The original source is never overwritten or treated as the repaired source.

## Full imported type and axiom audit

The previous 684-byte imported audit contained only six `#print axioms` commands. This retry's `ImportedAudit.lean.txt` contains six explicit `example : ∀ ... := named_theorem` declarations spelling out every original parameter, hypothesis, and conclusion, followed by the same six axiom prints.

The entire audit is frozen by its exact byte count and SHA256 in `input.json` and `payload_manifest.json`. The proof controller checks that binding, the exact target import, the canonical Lean source policy, six explicit examples, and all six permitted-axiom results. No synthetic axiom-only audit reconstruction remains.

## Exact accepted imports

Both original source/object/trace triples remain unchanged. Researcher92's carrier `37e939127d4b814595dfe62a9826050ade0133ec` provides the three PrefixObstruction members from the pinned 5,577,941-byte `actual-evidence.tar.gz`, SHA256 `2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8`.

The original recovery receipt reports `freshly-checked-regeneration`; its key is exactly the original full92af accepted key `f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9`. The copy-only transport is unchanged: exactly three unique regular, bounded, hash-checked members are selected without extracting archive paths. Foundation is copied from the original73 packet. Preparation recomputes both canonical keys and requires the unchanged full92af accepted report. There are no dependency compilations or replays.

## Three native stages and actual evidence

The isolated branch remains `research/serotine91-mixed-prefix-verify-20261224`. The unchanged original73 runtime hydrator, stage helper, and source-policy helper retain their accepted bytes. The strict command, official checker, runtime identity, resource limits, source/object snapshots, and stage order remain unchanged:

1. Strict Lean 4.19 compilation of only the repaired MixedPredecessorPrefix module.
2. Official kernel replay of that exact generated object.
3. Strict imported checking of the six full types and six axiom outputs.

There is no supplemental job or fourth native stage. The publisher still requires exactly three successful native stages before accepting any endpoint. It additionally binds the accepted full-type audit and preserves both original/repaired source provenance in the actual publication. Failures remain failures.

Actual logs, receipts, source, and object are committed only to the assigned branch under `reports/research/Serotine91MixedPredecessorPrefix/<run>_<attempt>/`; the Actions artifact supplies an additional full checkpoint. Publication never changes main or force-pushes. The target retains its original pending-status docstring; acceptance is recorded only by separate actual evidence. This packet makes no claim to resolve P196.
