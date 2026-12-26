# Original archive recovery02: 69 remaining accepted pairs

DATA ONLY. One original A6 container supplies transport candidates for 68 still-missing Gate12-authority pairs plus ALatePrefixExclusion. The 62 pairs already recovered by original01 和 six exporter04 pairs are excluded from new member reads.

The original incomplete recovery01 report at 0d4a67650dec043844b38e525e7cc722bd09aafa is the immutable parent. Its source, workflow, reports 和 failures remain present. Gate12's original ZIP contained only direct196-e764-verification.json. Both original ZIP hashes passed in that run.

## Exact authority versus transport

The selected source/object hashes, known sizes, source Git identities 和 historical replay keys are unchanged. Gate12 remains the historical proof authority for its 68 pairs even though their candidate bytes are now selected from the A6 archive. ALate retains its original A6 source/object authority.

The existing A6 inventory lists all 207 selected canonical members, totaling 21,035,489 raw bytes. Every historical known size matches. This inventory does not prove that any selected member's raw SHA256 matches. Runtime must check those identities before portable output is published.

Sixty traces retain required historical SHA256/size bindings. Nine traces have no historical individual hash; they are optional, explicitly qualified original-container observations. Nine historically unknown object sizes remain null in historical_expected; their separately observed central-directory sizes are checked without relabeling that observation as prior acceptance metadata.

## Bounded reader

The reader verifies the full original A6 ZIP SHA256 before opening ZipFile. It then matches the full existing central-directory identity 和 every selected exact member record. No suffix, nested-container, archive, credential or cache fallback is used.

All source/object members require their historical SHA256; every source also requires its original Git blob identity. Required traces retain their original hashes. Each member is streamed once into bounded zlib-slice transport only after validation. Missing or conflicting members remain errors while individually validated partial exports are retained.

The original network controls remain: fixed artifact17788453198, documented API302 only, separate unauthenticated storage request, zero retries, bounded redacted diagnostics 和 no signed URL publication. The 600-second download budget is checked around reads; the 60-second blocking read timeout 和 workflow timeouts are separate limits.

No archived file is executed. No Lean build, proof replay, verifier, accepted-object rebuild, registry mutation or admission occurs.

## Activation boundary

The reader/manifest source-data intake is 1cda246262cd2e5a3b71bc890ba7ef7a24a9cfba. Complete independent source/data review 和 final workflow/pins/tree review must precede Root's sole original activation. This preparation creates no source commit or branch.

The future original job has one download command 和 one recovery command. It accepts push/attempt1 only, checks its exact parent, makes controls readonly, creates a fresh report path, uploads that same path 和 commits only that report. Original report-only pushes do not match source workflow paths.
