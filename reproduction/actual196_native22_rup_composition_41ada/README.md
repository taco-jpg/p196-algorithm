# Saved native22 RUP proof decomposition

Status: **LOCAL_VERIFIED**, with source-bound Lean4.19 compiler receipts. Four modules expose16 printed axiom audits; every audit uses only the existing standard axioms. Fresh official kernel replay 和 canonical acceptance are pending.

## What compiled

- RupComposition: negated-unit semantics, local-unsatisfiability-to-clause-entailment, inherited hint satisfaction, empty-clause composition.
- LiteralRup: literal input to the unchanged DefaultFormula.performRupAdd 和 addEmptyCaseSound; the displayed local control represents saved action19463.
- LiteralClause: a proof-carrying constructor for the unchanged Std clause representation, requiring pairwise distinct variable keys.
- SavedRupControl31111: the exact final saved empty action,26 hint clauses,25 dense variables. Its compiled renaming identity binds the local formula back to the saved compact variable IDs.

The public Std.LRAT.check converter uses a hash table with platform-dependent indexing. The new literal representation bypasses only that input converter. The actual RUP implementation 和 its existing soundness theorem remain unchanged.

## Scope

Each local RUP control certifies its displayed hint formula. A complete refutation still requires composing every earlier learned-clause consequence back to the exact saved initial core. No complete compactCore_unsat, selectedCore_unsat,23-state bound, or P196 conclusion is asserted.

The largest saved action30101 remains **UNKNOWN**. An ENOSPC incident prevented its compiler verdict from being durably written; no object or diagnostic log survived. The exact source snapshot 和 a separate forensic receipt are retained. No OOM attribution or successful check is inferred.

## Evidence

source_index.json binds every source, object hash, receipt, 和 endpoint. independent_review.json records the independent semantic review of the three generic/literal modules. data/ retains the exact saved-control clauses, live-unit census, 和 provenance hashes. history/ preserves unsuccessful converter diagnostics 和 the unrelated storage incident.

Only the pinned saved proof was reformatted. No solver, trajectory probe, prior accepted module build, or prior official replay was performed. Sources are published under this reproduction directory; main Lean source paths 和 verifier policy are unchanged.

## Source regeneration

Run python3 reproduce_sources.py --output /absolute/new/directory to recreate the original relative generator layout 和 check all four source pins. This command formats sources only; it invokes no Lean compiler, proof checker, solver, or trajectory routine. The original generator 和 compilation harness are preserved byte-for-byte as evidence; their recorded workspace paths remain historical provenance.
