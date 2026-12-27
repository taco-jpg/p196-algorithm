# Eight17 staged-row source repair

Status: SOURCE_ONLY_UNCOMPILED. This packet replaces one private proof body after the genuine original compile abort. It does not localize that abort or claim a performance result.

The original run 51869784267 failed its first compile with return code -6 after 11.697065072 seconds. Its only compile message was `Stack overflow detected. Aborting.`. No object, replay, imported audit or accepted endpoint followed. Complete original custody remains in parent `2d56d68c1b9d91f91f51bacc04904a3c2743a5be`; the exact original source, audit, run receipt, compile log and outcome are retained here.

## Bounded change

The old `seventeen_one_model` proof reduces a three-stage ten-column `qModel` directly in each of four `decide` leaves. The new proof states seven one-step row equalities by reflexivity, composes them through `congrArg` and equality transitivity, then rewrites the final row before deciding the small literal conjunction. Each reflexivity claim has a single `ngTen` transition with a concrete input row. The two bit-cover proofs stay before those row equalities, so their `omega` contexts are unchanged.

The four final rows have Q6 = 10 and Q9 = 1, 2, 3, 4. In particular Q9 = 3 remains allowed. The fixed seven arithmetic calculations were checked during source construction; no Lean proof, original finite computation, native stage or checker was executed.

## Exact preservation

`EXACT_SOURCE_DELTA.json` contains the complete 151-byte old body and 1,655-byte replacement, with forward and inverse hashes. All other source bytes are exact, including all 20 theorem headers, the 4,514-byte public suffix, all definitions, imports, options, actual predecessor witnesses and carry links. The full 17-binder/14-premise literal audit is unchanged.

Only the accepted EightContinuation import is used. The existing 42-input authority and 43-node/79-project-edge/5-Std-edge closure remain exact. Historical unknown fields, null trace/key states and modes are preserved. No input admission or restoration is inferred from source identity.

`ORIGIN_READBACKS.json` records the twelve exact original body reads from the immutable failed parent. `AUTHOR_STATIC_CHECKS.json` records 92 static checks. Independent source review, compilation, resource fit and any later native control review remain pending. The author of this repair previously reviewed the earlier four-token repair; this packet does not self-approve the new proof change.
