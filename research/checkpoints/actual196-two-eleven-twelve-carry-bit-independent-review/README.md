# Measured carry-bit repair independent review

Current source/API checks pass44/0; native acceptance remains pending. R134 authored the insertion; Root independently reviewed its exact local proof and unchanged complete API, inheriting prior baseline mathematics from v1.

REVIEW_INPUTS.json contains six immutable complete-text references. Index their texts by key and call exported reproduce(input,texts,hashText), where hashText returns UTF-8 bytes, SHA256 and Git blob identity. The returned pure checker must pass44/0. INITIAL_CHECKS.json preserves two reviewer-only qualified-name false failures; no candidate changed.

The proof fixes the reflected carry before constant-divisor arithmetic, rules out carry0 using the strict remainder bound, and obtains the same required predecessor column18. All public statements and the original imported audit are literal.
