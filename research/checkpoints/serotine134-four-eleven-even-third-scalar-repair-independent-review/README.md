# FourEven scalar repair: independent incremental review

SOURCE_API_PASS_NATIVE_PENDING. Candidate 35f51dda271bb2ffc265c6923d092ae7b5137aaa, author documents e84099961c12eaf0a49fa55287f8cd1a95a9bcb2, author final 327cdb7ca64714f1d178cb2449f91ab475c5b4ad.

Fresh110 source/API checks,36 report-contract checks and12 findings pass without candidate correction. The284-byte repair adds v/t bit cases and numeral simp only in private growing_four_even_third. All17 types,16 other complete declarations, public proof,13 callers and full standalone audit remain unchanged. All three b0 alternatives and the b1 affine branch retain the x9/t1 wrap.

The actual prior4732/44fad review is reused for unchanged source; its209 source checks are not rerun. Returned author59 static checks are separately attributed. Saved3c1aa failure remains accepted0/four unattempted with rejected sorryAx. Current native compile/replay/audit is pending.

CHECKER_CORRECTION preserves the initial109/1 reviewer-only error: author API origins are top-level source_commit/audit_commit, not nested fields. No source change occurred. Complete returned-input reproduction is available through reproduce.mjs; it runs only static text/hash checks. No scalar census, accepted proof, Lean, original, binary, intake, native or ref operation was performed. P196 UNDECIDED.
