# Fifth SOURCE03 FIRST collector independent review

Status: PASS_GENUINE_CONTROL_REVIEW_UNCHANGED. Target source remains UNCOMPILED.

The selected candidate is 531c429cb74f234b6eb36e4cbc6282043979cffd, tree 2512483da7238eaf2d70bf447c5d9be3466a55ba, sole ROOT156 parent 305127fee2bb6e8898adea6613ccf5f642ab27e0. The exact author packet is ef4b1544b471633b4aa08f63d267f489c7a8cb4b.

The review has 2525 independent passing checks: 944 control/dependency, 1250 fresh canonical, 212 full custody, and 119 metadata checks. The author's 413 checks were separately reproduced byte-for-byte. FINDINGS.json contains 20 supported findings.

## Reproduction

INPUTS.json binds 45 complete ordinary text inputs by Git blob, SHA256 and byte count. Supply a dictionary T from role names to those exact full ordinary texts. No artifact, job-log, opaque-body, LOCAL-source or uncreated-object GET is needed or permitted.

The complete pure-JavaScript reproduction function is in reproduce.js. Supply:
- I: parsed INPUTS.json.
- T: the complete ordinary role dictionary described above.
- publication: parsed AUTHOR_PUBLICATION.json.
- fresh: parsed FRESH_CANONICAL.json, containing the 31 freshly retrieved complete tree records and five commit records.
- G: integrity functions textPin and treeHash. git_integrity.js supplies their exact existing implementation; sha256.js supplies RootRecoveryUtilitiesSource.

Call reproduceFifthCollectorReview(I,T,publication,fresh,G). Its component output must equal the independently saved CONTROL_CHECKS.json, CANONICAL_CHECKS.json, CUSTODY_CHECKS.json and METADATA_CHECKS.json, with the exact counts above. All verification is text/hash/canonical metadata computation. Never run publisher Python, workflow jobs, Lean, a kernel checker, or an accepted proof as part of this reproduction.

AUTHOR_REPRODUCTION.json separately binds the complete author verifier/input/output identities. Its output is exactly db03cdda5c4e2dd2b23b55be2d44ef0acdf0d150.

## Scope and custody

Only receipt 18024193834 followed by data 18025835669 is in the fixed collection scope. Those artifacts and all log requests are reserved to root. The peer does not invoke the collector or create any ref.

The mathematical source genuine is reused, not repeated. All 104 accepted records are compared to the exact admitted Carry624 map; no runtime map union is inferred. Actual emitted source commit/tree/bundle/plan/freeze, source admission and native-result fields remain null in the author contract.

The selected candidate and author closure are verified independently of this evidence publication. WHOLE_REVIEW.json and the final manifest/custody describe only additive detached peer evidence on fixed ROOT156. Existing repository storage is canonical for this ongoing project.
