# Actual196 U18 width-five rank restriction

## Checked mathematical result

The unchanged module `P196.Direct196Nongrowth.Earlier100U18RankRestriction` now has a successful strict Lean 4.19 compilation, default official same-object kernel replay, and full literal nine-input imported audit.

The sole public theorem is `actual196_u18_fourth_fifth_restriction`. For any supplied canonical decimal row of `orbit 196 t`, with `t >= 8`, width at least five, and paired-column prefix `[11,7,18]`, it proves:

- If the fourth paired coefficient is zero, the fifth belongs to `{0,1,2,3,10,11,12}`.
- If the fourth paired coefficient is nine, the fifth is at most twelve.

Both conclusions concern the SAME supplied actual row. The fourth coefficient is not forced into either antecedent. This necessary restriction does not exclude the whole U18 branch or resolve P196.

## Mathematical argument

Eighteen existing width-five certificate entries are sufficient. Prefixes `[11,7,18,0,y]` have rank three for `y=4..9,13,14`, rank seven for `y=15..18`; prefixes `[11,7,18,9,y]` have rank seven for `y=13..18`. The unchanged accepted `Agent124.PrefixR.actual_iterPairs_rank_R` theorem bounds the age of every ranked actual paired row by its rank. All eighteen cases therefore contradict age at least eight.

The proof first derives an exact full active column map from the canonical representation of the literal196 orbit. Accepted canonical uniqueness transports that map to the caller-supplied decimal row. It then applies the accepted width-five rank theorem and the eighteen closed lookups. The full supplied width, time, canonical row and three prefix equations remain explicit in the audit.

No certificate provider, forward kernel, accepted proof or row certificate was recompiled or replayed. The new consumer reuses99 exact accepted source/object pairs. The source's historical SOURCE_ONLY comment is preserved byte-for-byte; this receipt packet supersedes that earlier status.

## Verification evidence

| Gate | Exit | Wall seconds |
| --- | --- | --- |
| New-leaf strict compilation | 0 | 2.0471476200000325 |
| Default official same-object replay | 0 | 1.115261147000183 |
| Full literal nine-input imported audit | 0 | 1.4347313509999822 |

The object SHA256 is `52154f3616f9b99444733f86928a26b2823bce4ee7b476b9fb2ca157980c95cb`. Only `propext`, `Classical.choice` and `Quot.sound` occur. Source and audit bytes were unchanged throughout. There were zero failed Lean/native calls.

Every original started/result/log record is retained. The first runner captured only the first line of Lean's wrapped axiom report; the complete original log was retained and independently parsed in `attempts/01_compile/FULL_AXIOM_REVIEW.json`. The repaired multiline parser was used for the subsequent replay and full audit. The compilation was not repeated.

`INPUT.json` binds exact runtime binaries and all99 accepted providers. `RESULT.json` binds the source, full audit, unchanged emitted object and all three original receipts. The source-only checkpoint remains historical evidence, with no discarded failures.

## Certificate custody

The original successful export came from Actions run52459136697, artifact18118788073. Existing cache bytes, exact source hashes, imported trace keys and original accepted ledger entries were checked before reuse. No provider build or replay occurred in that export.

The adjacent `cache-export/custody` packet permanently anchors publisher630's44 exact UTF-8 base64 carriers for the unchanged22,444,452-byte original ZIP, SHA256 `e06620dd2bac283ccae5da84c06003248ddea8501e78ade11f8ea7a7d13d0d09`. Both earlier rejected export attempts remain preserved. The temporary export workflow was removed in the preceding commit.

## Independent source review

Researcher639's complete independent source and literal-contract review is PASS, immutable Git blob `2b7ea70f34d9297ff90a34e601328fed1240b544`. It reads the exact accepted PrefixR/PrefixK APIs and F5 closure roots, checks all nine caller inputs and both conditional conclusions, and invokes no compiler or checker. Its original English JSON is preserved unchanged alongside the original native receipts. Native acceptance remains grounded in the three actual recorded gates, not in the source review alone.
