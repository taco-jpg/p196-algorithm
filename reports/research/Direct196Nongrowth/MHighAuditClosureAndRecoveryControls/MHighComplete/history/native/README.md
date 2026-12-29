# M2244-high recovery: audit incomplete

Selected source `261ebc710e7e1675bb8c986f31ca555fe9632e5f` compiled 和 passed the default checker on the same object. The unchanged full5/full12 imported audit `90ddfcfef904b8fa8aea6ee15615b51c170dc5f3` timed out. This capsule does not claim THREEPASS.

| Recorded stage | Active seconds | Status |
|---|---:|---|
| Original source `82a4595c` compilation | 110.86914077799884 | FAIL: four private affine-context proofs |
| Selected compilation | 40.968405266990885 | PASS |
| Selected default same-object checker | 19.920951756008435 | PASS |
| Selected imported audit | 128.27788559200417 | TIMEOUT |
| Historical family active charge | 300.03638339300235 | Fully retained |

Historical cleanup: 0.01575002699973993 seconds. The selected audit's actual stage allowance was 128.24150219900184 seconds after the successful compile/checker stages. Its empty stdout/stderr do not identify a declaration boundary.

## Static audit finding

Both full5/full12 types, all direct audit operands, 和 the complete public declaration bodies match exactly. The audit contains two direct theorem applications 和 two axiom queries, with no omega, decide, finite table computation, or other proof reconstruction. The new 35-check static inspection found no concrete source defect or localized elaboration bottleneck. It verified the exact inverse of Root's four private affine repairs without executing the repair builder or any Lean proof.

The original failed stdout remains preserved, including its diagnostic sorryAx output. The selected compile stdout lists only propext, Classical.choice, 和 Quot.sound. That compile output does not replace the incomplete imported audit.

## Binary recovery qualification

All available source/audit/input/plan/result/log text is remotely saved 和 whole-read by 387. The environment went offline before object-byte acquisition. The following local output identities remain pending binary recovery:

- Original failed-compilation diagnostic ilean d631c9aa4dfc4bfb766b9aa23059bfc6f6b3d3f8; no original olean exists in the recorded outputs.
- Selected compiled/default-checked olean `e737e377d6c600f03c9d5a59880725c3c8c017b0`, 1561840 bytes, SHA256 `4d530e582ed917da220c812b5167a1f3c19425b9447b5975a8923efc6c9f8fa9`.
- Selected ilean `651ffb4f67e4e78ea38a0febb3068d445af28034`.

No raw binary blob or encoded part is claimed present remotely. The frozen encoder/input can recover exactly these three objects with part sizes at most 196608 bytes once the filesystem is available. It performs no Lean execution.

## Disabled audit-only continuation

Exactly one unchanged imported audit is prepared on the same previously checked object. The proposed additional allowance is 240 seconds, with an audit-stage ceiling 240 seconds 和 prospective family cap 540.03638339300235 seconds. All historical charges remain fixed.

The plan has no allocation or activation. Its controller has never been invoked. A separate genuine Root/365 allocation, bound to the exact plan/controller 和 a currently active Root370 claim, is required. Final source/audit/object/controller/dependency/compiler readback is mandatory before the only possible native subprocess. Post-exit stage 和 family limits remain enforced. No source compilation, default checker, or accepted-provider execution is included.

The controller's first unexecuted version had a tautological allocation readback check. The selected unexecuted successor binds the initial allocation hash correctly; the exact inverse 和 both code versions are preserved. No allocation, native process, or source change resulted from that correction.

Recovery actor 387 is distinct from native actor 370. No Root whole-read custody, queue mutation, runtime liveness, or successful audit is inferred from this capsule.
