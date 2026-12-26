# Method and evidence boundary

This packet accounts for two existing, source-reviewed modules. It does not
repeat their source reviews, run their proofs, compile dependencies, or invoke
any original execution.

The source/API reviews at `4d2cb210c3f135321976e1460ef6292f23617e7f`
(151 prior comparisons) and `b1eae0d254bff66784f0d4774fa75962e27c7ecc`
(552 prior comparisons) are retained as existing evidence.

## New comparisons

The new data work compared each of the 32 historical canonical-key dependency
rows with the accepted 34-row CacheTrace inventory, and each of the 87
descriptor dependency rows with the latest retained Factored inventory.
The compared projection is exactly:

`module, source_sha256, source_bytes, source_git_blob, object_sha256, object_bytes, direct_p196_imports`.

All 119 row comparisons passed. They are row comparisons, not 119 distinct
modules. ClauseSemantics has two changed path aliases; its content identities
are unchanged. These are recorded separately instead of asserting literal
equality of every historical metadata row.

Twenty-two source/API excerpts consumed by the two modules were compared
between their historical and current dependency sources. A definition excerpt
starts at its literal top-level declaration and ends at the next blank line;
a theorem statement starts at its literal name and ends before `:=`.
All selected excerpts are complete for these particular declarations, and
their exact old/current text is retained. This is plain source-text inspection,
not a Lean parser, elaborator or proof checker. All 22 comparisons passed.

The executed comparisons are retained in `new_binding_comparisons.json`.
No earlier author or reviewer validator was invoked. Exact source and metadata
raw bytes are preserved as Git aliases in `reference/`; local hash computation
establishes file identity only.

## Mathematical assessment

The report follows the exact public statements and definitions. Its
non-entailment argument about an arbitrary label is ordinary source-level
mathematical reasoning, not a newly executed Lean proof. No new theorem,
axiom, candidate invariant, actual capture, or satisfying assignment is
claimed.

The publication is an immutable evidence-only child of the original
CanonicalCacheKey preparation. It changes no existing source file and creates
no reference, activation, runtime permission or compiler invocation.
