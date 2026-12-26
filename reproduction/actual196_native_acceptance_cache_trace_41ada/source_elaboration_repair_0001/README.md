# CacheTrace elaboration repair 1 — source only

The original run 51999622099 / job 160776532621 failed with two ordinary Lean elaboration errors. Its immutable failure audit is preserved at bc174e9356948182a87cbe72431c0360f09fefec. The original intake is closed at one log, one decoder invocation and zero artifact reads. No object or compiled report exists for that attempt; all four error-generated `sorryAx` reports are rejected as proof evidence.

This proposal makes exactly two substitutions in the 19,414-byte source. The 19,540-byte successor first reduces `returnedId` under the existing cache-membership proof, then uses the already-derived lookup fact. It also proves the local marked-cache projection by `rfl` and rewrites that equality explicitly. No public premise, data definition, import, pool, witness, or assignment is changed.

All four public statements, all ten theorem statements, all 21 data declarations, and 29 complete declaration blocks remain exact. All 34 accepted dependency rows and the 35-module closure are preserved. The source-only resource contract retains 60 seconds, 8 GiB, one Lean thread, stack 262144 KiB and fatal warnings. The new source has not been parsed or compiled. Its independent source/API gate is pending; no execution or activation is authorized by this packet.

The exact rejected failure-readback commit attempts and their successful immutable object lookups are preserved in `history/`. The eight already-created readback bodies are included under `reference/failure_audit_readback/` and must receive exact commit-path readback with this source publication. This does not claim the rejected commit existed.

The same conditional Python trace, allocator, final pool, RequestAgreement, old assignment and full-encoder obligations remain explicit. P196 remains unresolved.
