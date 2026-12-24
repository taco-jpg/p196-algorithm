# Exact local implications for saved native22 actions 19720–19847

**Snapshot: 15 actions accepted through individual objects; 0 additional actions accepted through grouped local objects; 113 local actions pending.**

Separately, 0 selected original-core consequences are accepted through the grouped core gate; 128 remain unverified. The trace-binding gate has 0 accepted module(s) covering 0 endpoints; 1 trace module(s) remain pending.

An accepted local target proves that its exact original ordered saved hint clauses entail its original learned clause. Acceptance binds strict Lean 4.19 compilation, official replay of the SAME compiled object, and an imported audit of both `saved_local_unsat` and `saved_clause_entailment`. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Local gate acceptance alone supplies no original-core consequence. A separate accepted grouped core gate is required for those selected consequences. Neither category establishes a compactCore refutation, a P196 verdict, or canonical integration. The acceptance sets were frozen before packaging; later completions enter a later snapshot.

## Preserved material

- `sources/` holds all 128 CURRENT target files byte-for-byte, with `.lean.txt` names. Remove only the final `.txt` when restoring an isolated Lean source tree.
- `history/direct_sources.json.gz.b64` is the unchanged ORIGINAL direct-source archive. Decode base64, gzip, then JSON. Original direct-generation and source-review hashes are historical evidence; do not silently transfer their review credit to a different current relabel-transport source.
- `data/` retains saved exact inputs, original generation metadata, current shape metadata, and all step traces. `steps_snapshot.json` embeds each original UTF-8 step file with its byte count and hash.
- `programs/` retains the generators, gate runner, and packaging script. The original absolute paths remain exact provenance; adapt runtime/input locations explicitly when restoring elsewhere.
- `reviews/` contains independent review material observed at snapshot time, including historical direct-source review.
- `grouped/` preserves 3 current native targets, exact body correspondence, accepted-prefix and upstream pins, source variants, reviews, history, and independent local/core gate statuses. Actual accepted grouped objects require exact compile/replay/audit and dependency-manifest bindings.
- `trace_binding/` preserves 1 owned trace-binding source snapshot, both generators, original action mapping, all accepted-accessor import evidence, original-384 history, available reviews, and actual gate status. A trace object is included only after the complete canonical packet binds exact compilation/replay/audit to the current trace source, manifests, and accepted grouped/import dependencies. Incomplete promotion remains pending. No Part000 or CoreData object copies are included.
- `core_binding/` separately preserves 130 UNCOMPILED core-binding drafts, their generator, metadata, exact dependency pins, reviews, and superseded source history. These drafts have zero acceptance credit in this checkpoint. Their sources use `.lean.txt`; binary history archives use base64 of unchanged original archive bytes. Dependency object copies are excluded. Original dependency observations retain their dated scope and are not upgraded by packaging.
- `dependency/` retains the exact `RupComposition` source and inherited actual official replay receipt/log. Its accepted object hash and original publication remain referenced; this packaging operation performs no dependency build or replay.
- `logs/<saved_id>.json` is a byte-preserving per-module bundle. Each entry gives an original relative path, exact UTF-8 content, byte count, and SHA256. Re-encode `content_utf8` as UTF-8 to recover every actual receipt/log and audit input exactly. `RUNNING` logs are explicitly partial and never acceptance evidence.
- `objects/` contains ACCEPTED target objects only, in bounded JSON parts. Group by `saved_id`, sort by `part`, concatenate `payload`, base64-decode, then gzip-decompress. Verify compressed and object hashes and byte counts before reuse. Packaging checked each exact object against all three same-object gate receipts and verified the compression roundtrip.

Individually accepted saved IDs: 19720, 19721, 19722, 19723, 19724, 19725, 19726, 19727, 19728, 19729, 19730, 19731, 19732, 19733, 19734.

Additional grouped-local accepted saved IDs: (none).

Pending saved IDs: 19735, 19736, 19737, 19738, 19739, 19740, 19741, 19742, 19743, 19744, 19745, 19746, 19747, 19748, 19749, 19750, 19751, 19752, 19753, 19754, 19755, 19756, 19757, 19758, 19759, 19760, 19761, 19762, 19763, 19764, 19765, 19766, 19767, 19768, 19769, 19770, 19771, 19772, 19773, 19774, 19775, 19776, 19777, 19778, 19779, 19780, 19781, 19782, 19783, 19784, 19785, 19786, 19787, 19788, 19789, 19790, 19791, 19792, 19793, 19794, 19795, 19796, 19797, 19798, 19799, 19800, 19801, 19802, 19803, 19804, 19805, 19806, 19807, 19808, 19809, 19810, 19811, 19812, 19813, 19814, 19815, 19816, 19817, 19818, 19819, 19820, 19821, 19822, 19823, 19824, 19825, 19826, 19827, 19828, 19829, 19830, 19831, 19832, 19833, 19834, 19835, 19836, 19837, 19838, 19839, 19840, 19841, 19842, 19843, 19844, 19845, 19846, 19847.

## Reproduce or update this snapshot

Run `python3 package_checkpoint.py` in the original task root. Default disposable destinations are `/tmp/p196-root23-publication_v2` and `/tmp/p196-root23-transfer_manifest_v2.json`. Explicit destinations must also remain in `/tmp`. Durable proof sources and receipts remain in `/workspace`; the original publication and transfer manifest are never overwritten. This script never edits proofs or invokes Lean or a solver. Rerun after further gates finish; already accepted proofs and objects are not rerun. `runner_progress_observation.json` is a raw producer observation; `MANIFEST.json` is authoritative for this snapshot's verified acceptance boundary.
