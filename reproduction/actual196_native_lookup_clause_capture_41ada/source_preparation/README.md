# NativeLookupClauseCapture

**Source only. No compilation, official verification, checker execution or actual capture is claimed.**

This bounded certificate targets one concrete missing premise: the equality between the signed clauses appended during a complete saved `Learner.prefix` or `Learner.acceptance` call and the existing formal delta for that call. It imports only the FULL-accepted PrefixAcceptanceContinuation module: 31 accepted imports, 32-module target closure, with no Edge, CacheTrace or CanonicalCacheKey proof dependency.

## Recorded evidence and check

The observed tape records every ID getter occurrence, including repeated requests for the same key, and every clause append. The expected tape is the exact prefix/acceptance ordering specification. Each getter return must be positive and agree with the same caller-supplied final pool. A finite ledger keeps those actual returned values. Each appended signed clause is reconstructed from earlier ledger entries and compared as an ordered integer list. Missing, extra or mismatched events fail the check.

A prefix hit permits no events. On a fresh nonempty prefix, the parent runs first; the N child state IDs are read once, then their vector is reused for the total and ordered pair clauses. The q-outer/r-inner transition loop records s(parent,q), d(q,last,r), s(child,r) before each clause. An acceptance miss obtains the acceptance ID once after the prefix, then records separate s/e getter pairs for forward and backward at each state. A word-cache hit emits no events. The original ordinary center/terminal-slot convention is unchanged.

## Three proposed endpoints

- `checked_prefix_capture`: every getter-return equation plus exact signed `prefixDelta` equality.
- `checked_acceptance_capture`: every getter-return equation plus exact signed `acceptanceDelta` equality.
- `checked_acceptance_same_assignment`: the captured equality together with the accepted delta's satisfaction under the original fixed `truthAssignment (Meaning M rc x) ∘ label`.

The last endpoint retains AcceptanceAgreement, the same pool/label and the old CNF satisfaction premise. The ledger allocates no identifiers and chooses no replacement witness.

## Remaining external boundary

Authentic complete Python capture, entry-cache provenance, raw key conversion, the immutable final-pool binding and allocator old-ID preservation remain external. The checker validates the returned-ID equations; it does not prove IDPool's implementation. RequestAgreement and the other original/modern CNF families remain separate. No full signed-formula equivalence, saved-file parser correctness, SAT claim, Native22 enablement or P196 conclusion follows from source preparation.

The packet retains the exact Python source, accepted Prefix source/FULL receipt, bounded non-duplication evidence, standard Lean API references, endpoint statements, the accepted import inventory and a text/metadata validator. All actual target and capture result slots are null.
