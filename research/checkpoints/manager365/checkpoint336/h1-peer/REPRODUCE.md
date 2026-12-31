# Independent H1/P4 source review reproduction

Status: SOURCE_API_SCOPE_ONLY_UNCOMPILED.

Recover each exact body in INPUTS.json by its immutable Git blob identity. The author complete fdf4b2f18df29499b31ebbfdd9cd2dfe3eae29c7 embeds all sixteen selected author records; the parent source/audit and owner bodies are separately pinned. Verify UTF-8 bytes, SHA256, and Git blob identity before supplying the bodies. Fragment identities in FULL_API.json are fingerprints of exact source spans, not claims of standalone publication.

Recover the exact CHECK_HELPERS.json bundle 1ec2fae739b73decb109f9881a90dce657ecb645 and parse it as helpers. Form I[key]=wholeBody for each INPUTS.json identities entry, plus I.REVIEW_INPUT_MAP equal to the literal INPUTS.json body. Evaluate Function(REVIEW_CHECKER_BODY)()(I, helpers). Serialize JSON.stringify(result,null,2)+'\n' and compare byte-for-byte with REVIEW_REPORT.json. The checker compares exact source/API contracts, full audit statements and ordered applications, all inherited assertions, both full definition bodies, exact source/audit inverse, literal private helper copies, real field/constructor bindings, and custody/history. It performs no Lean or numerical carry enumeration.

AUTHOR_REPRODUCTION.json separately records the unchanged author checker result: 1338/1338 and byte-exact report identity. The author's original 1337/1338 observer report and one exact @-expectation correction remain preserved. MATHEMATICAL_REVIEW.json records the independent symbolic and scope assessment; these source checks are not a substitute for Lean elaboration or official kernel replay.
