# Reproduction

Repository: taco-jpg/p196-algorithm.

Read each exact Git blob in INPUTS.json through its immutable identity. Decode its UTF-8 text without normalization; verify bytes, SHA256 和 Git blob identity. The input map is keyed by the 36 literal names in that manifest.

Read the published checker f447f2cda6e302cd7126e940446bac31a9293fdf. Its hash, declaration parser, full-audit reader 和 top-level conjunction reader are embedded. Evaluate the saved source with JavaScript Function(checkerBody)() to obtain review, then call review(inputBodies).

Serialize the result with JSON.stringify(result, null, 2) + "\n" using an actual LF. It must equal REPORT.json byte for byte: 2,123/2,123 independent comparisons, zero failures. The checker also reexecutes the unchanged original author checker with its original helper bundle 和30 exact inputs, requiring the original1,308/1,308 report byte for byte.

This is a text/DATA check only. No Lean parser, compiler, native replay, provider execution, network acquisition by the checker, enumeration or reference update occurs. The source/manual obligations are separately recorded in MATHEMATICAL_REVIEW.md 和 SOURCE_SCOPE_TOPICS.json. Root's c3ed independent proof review remains separately pending at construction.
