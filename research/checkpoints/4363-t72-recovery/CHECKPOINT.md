# Exact retained T72 query recovery and central-unit audit

Status: computational read-only encoding audit; no new Lean theorem, SAT/UNSAT verdict, candidate, or process-liveness claim.

The existing Lean basis is `P196.V3FiniteReturnBridge.ProtectedFrames` / `V3FiniteReturnBridge.central_protected` and the existing `core_steps` certificate. The ordinary-numerical iff literal-raw return bridge is already verified and published on main at 2444c69616bf22aed70d623b2cbc2ec0b98e368b; this checkpoint does not reprove it.

## Actual recovered work

- `RECOVERY_AUDIT.json` binds original source, exact builder flags, input files, original formula bytes, and Library version10.
- `audit_core_forward_units.py` is the actual executed script, SHA256 f21048a418758a1fa1c540860a189e8baeda6d350a3349950ed58783a00b7d1e.
- `CORE_FORWARD_UNITS_AUDIT.json` is the corrected receipt, SHA256 21409da4448a0fe76b15481ec920f19f295728fa57d09b752018a808f887fc30. Its note corrects the descriptive theorem-name typo in the unchanged executed script.

One forward unit-consequence scan of the original 5,543,352 clauses derived all 5,137 protected central raw-coefficient literals for times0..72. It matched all11,697 allocated coefficient groups and recorded59,595 assignments, zero conflicting clauses, and zero missing central literals. It did not regenerate the CNF, rescan clauses, invoke a solver, search, control a process, or modify old locks. Python parsing and allocation correspondence are not formally verified; this is explicitly computational evidence.

The proposed enhancement of simply adding these central units is therefore redundant under this audit. Structural circuit elimination might change resource costs, but no benefit or equivalent optimized encoding is claimed. The archived CaDiCaL log independently reports reduction from474,919 to253,570 variables before the first recorded conflict.

## Exact recovery cursor

Library file `P196_T72_RetainedSearch_2026-12-22.zip`, id `libfile_64d4396451b88191804a4981df5850c0`, version10, 19,492,685bytes, SHA256 ff8a4e0c029f391d77e3e28566bbbb73005eea97b035b6468e8eeac8d0cac221. The original113,005,194-byte CNF is the ZIP member `constructive/t72_v3/t72_rec0_q8_v3_r32_j24.cnf`, SHA256 fe4f36b56bb0c6053ad1c309fe56f03e0de532e1b0f0532546377f8df57521f4. It remains in that archive; this checkpoint does not duplicate it.

The frozen builder is at commit d6468b6871c41af419d9a2405004e787e6c200dd, path `calculation/decimal_frontier/round12/k1_sat/tsat.py`, SHA256269a9abfd125b6f12ed32ca4d99ccafcc60ac6e3ab1c562107861c9df892e312. Reproduction requires that commit's supporting source layout under `audit_sources/` and the exact Library ZIP alongside the script. The script only instantiates existing row geometry; it never calls `Inst.build`.

The original acceptance validators and Lean files remain in Library version10: `nested72_validation/T72Acceptance.lean`, `T72OmittedTarget.lean`, `constructive/t72_v3/T72Target.lean`, `T72TraceAcceptance.lean`, and the candidate exporter. The143 forced-prefix/141 omitted-target guard was already formally checked by its original owner and is not new work here.

## Liveness and coordination

Authoritative retained status: `SESSION_ACCESS_LOST_LIVENESS_UNCONFIRMED`. Original corrected invocation started2026-12-23 00:00:52.168055UTC in owner session97771; no saved model, verdict, learned-state snapshot, or owner-bound final termination receipt was recovered. A fresh exec's process namespace cannot establish that another session's solver is dead: during the audit an active Python session was invisible to a separate exec.

Original ownership and receipt: issue476 comments7971453759 and7972721013. Issue476 reached its2,500-comment limit; active coordination continues in issue481. Request the original owner's final wait/termination receipt and any newer candidate before a same-predicate restart. No restart was performed by this audit.
