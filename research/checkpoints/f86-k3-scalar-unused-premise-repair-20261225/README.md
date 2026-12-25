# Scalar retained-premise repair

The original Scalar compile failed on the unused `hv0` hypothesis after 9.691426926 seconds, with no accepted object, replay or imported audit. The exact 3075-byte original compiler log is pinned in SOURCE_DELTA.json.

This source inserts only `have _ := hv0` at the start of the existing scalar_head_cases proof. The public binder remains named hv0 with its original formula; all fifteen hypotheses, the 25-case conclusion, all private helpers, every existing proof step and the complete literal full-type audit remain unchanged. The anonymous local fact records use of the existing hypothesis without disabling or weakening warning-as-error or any linter.

This is source-only until a separate original compile, official same-object replay and exact imported full-type/axiom audit succeed. The failed source and all earlier Head failures remain preserved. No compiler invocation or branch activation was performed in preparing this repair.
