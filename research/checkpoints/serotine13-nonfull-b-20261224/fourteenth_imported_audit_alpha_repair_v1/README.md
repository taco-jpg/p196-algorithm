# Exact imported-audit binder repair

The genuine run51691883935 at commit
`1268a53b5c781a4727255ad7fc3e87cf37d551cd` compiled
`BDeltaOneFourteenthProfiles` and replayed its exact object successfully.
Its complete-type imported audit exited1 because strict unused-variable
linting rejected the three names `ha`, `hL`, and `hp` in an explicit Pi type.
The raw aggregate remains FAILED. No module is newly declared fully accepted.

This packet changes only six binder labels in two audit files:

| Audit | Exact change | Status |
| --- | --- | --- |
| `BDeltaOneFourteenthProfiles` | `ha/hL/hp` become `_ha/_hL/_hp` | Repair of observed diagnostic |
| `BDeltaOneFourteenthClock` | `ht/hcan/hp` become `_ht/_hcan/_hp` | Preventive correction of the identical unrun pattern |

These names occur only at their binder declarations. Their proposition
domains, quantifier order, conclusions, theorem constants, proof terms and
`#print axioms` commands remain unchanged. Reversing the six renames restores
each original audit byte for byte. Alpha-renaming unused bound variables
preserves the complete theorem type; no premise is removed or weakened.
Strict linting is retained. No linter is disabled.

The source-only scan covered all21 frozen audits and their43 full examples.
Only the two audit files above contain this concrete warning pattern.
All21 original audit files and all21 proof source files remain byte-identical
to the preserved failed run. Nine newer source-pending audit files, containing
41 full examples, were also inspected read-only; no matching pattern was
found there. This bounded inspection is not a native linter run and does not
claim that every possible later diagnostic is excluded.

The original compile/replay exits0/0 and object SHA256
`8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053`
remain attributable only to the unchanged Profiles source. Its missing stage
is the corrected imported audit. The controller owner preserves the raw
artifact and reuses these two genuine completed stages; this packet neither
runs nor activates any verification stage.

Original audits, exact diffs, the genuine failed log and full raw receipt,
unchanged proof sources, the text-only reproducer and the complete scan/hash
receipt are preserved. The frozen scope remains21 modules and43 endpoints.
New native processes, proof-source edits, ref changes, workflow changes and
mathematical queries are all zero.
