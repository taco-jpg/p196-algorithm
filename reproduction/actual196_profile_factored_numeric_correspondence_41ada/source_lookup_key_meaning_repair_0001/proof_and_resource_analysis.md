# Local repair of lookup_key_meaning

## Observed boundary

The published original run 51970067249, job 160682694701, attempt 1, processed the exact 22414-byte source with SHA256 8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf. Its 245-byte compiler log emits markers 00 through 03 and then the bad_alloc diagnostic. Marker 04 is absent. The receipt reports TIMEOUT, a null return code, 60.06405660600001 seconds, and 7601236 KiB maximum RSS. All 2,379 protected entries are unchanged; there is no object or compiled report. Root's separate 16-check failure verdict is retained, not replayed.

This establishes a declaration-region boundary, not the exact allocation site or whether elaboration, kernel checking, or another internal step caused the allocation.

## Material source change

The original route branch explicitly changed the goal to a match on the concrete targetApplications table, generalized that concrete application, and eliminated its list constructors inside the public proof. The candidate removes that entire concrete-list elimination from the public proof. A new private theorem, singleton_pair_alias_meaning, proves the three possible list-shape cases using an abstract list, a predicate, a fallback value, a two-argument selection function, and an explicit singleton-equivalence callback. The helper contains no profile table, DFA, Key, Meaning, or imported collector definition. As a theorem it is opaque after checking.

The public route branch instantiates this helper with the unchanged Meaning predicate, the unchanged route key, the unchanged z-key constructor, and the exact targetApplications expression. The callback is the symmetry of the already accepted IncomingProfile.Quotient.Table.route_singleton_eq with exactly the same z, target, letter, sources, out, a, b and equality premise. Its match pattern mirrors the original pair singleton pattern. No new public hypothesis is introduced and no arbitrary alternative witness is chosen.

## Mathematical proof obligations

For an empty list or a list of at least two entries, the generic selector returns the fallback; Iff.rfl proves the result. For a singleton pair, the explicitly supplied callback proves the result at reflexive equality. The public callback is justified by the retained exact accepted theorem type. The existing singleton group case is unchanged. The other five key constructor branches, all definitions, all four endpoint statement texts, and every byte from marker04 onward are unchanged.

## Hypothesis and limits

A plausible cause is expensive reduction or definitional comparison while generalizing and eliminating the concrete table expression. The new helper separates that structural reasoning from concrete instantiation. This is a source-level repair hypothesis. The original log does not prove this cause, and the candidate has not been elaborated or kernel checked. Its remaining concrete instantiation still requires ordinary definitional comparison. No performance improvement or successful compilation is claimed.

The same 60-second, 8-GiB, one-thread and 262144-KiB-stack compiler limits apply; recursion and heartbeat options are unchanged. The 24 original flushed progress calls and their 1,062-byte maximum are byte-identical. The generic helper is before marker00, so completion of marker00 also means the new helper declaration was processed; marker03 remains immediately before lookup_key_meaning.

## Scope

The finite actual key-to-ID interpretation remains required. The final endpoint keeps the same M, rc, z, last, numeric IDs, Boolean assignment, row validity and clause interpretation premises. This packet does not claim full native CNF coverage, allocator authenticity, an invariant witness, or resolution of P196. It authorizes no execution. Root must first obtain an independent source/API review and then separately review any changed-source compile operations.
