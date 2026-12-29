# Mathematical research reports

Reports preserve longer arguments, model definitions, numerical evidence,
corrections, counterexamples, and historical research, with their original
scope and provenance. **P196 remains unresolved.** Finite orbit computations
and conditional constructions do not settle the original conjecture.

For present conclusions, read [CURRENT_STATE](../docs/CURRENT_STATE.md).
The [research guide](../docs/RESEARCH_GUIDE.md) explains the roles of the main
approaches. The [open-problem inventory](../docs/OPEN_PROBLEMS.md) is the
authoritative entry point for remaining mathematical and exact-statement
obligations. The [formalization backlog](../docs/FORMALIZATION_BACKLOG.md) is the
generated document-coverage queue; unmatched documents are not counts of missing
theorems.

## Browse by mathematical subject

Each row links to an actual subject directory and a representative entry point.
The examples illustrate the directory's content; they do not certify every report
in that directory or exhaust its results.

| Subject | Start with | Content and scope |
| --- | --- | --- |
| [Digit and carry arithmetic](digit-carry/) | [Exact decimal-column encoding](digit-carry/column-encoding/decimal-column-encoding.md) | Lean source bridges bounded bit-vector equations to ordinary decimal columns and width induction. Concrete invariants still need separate proofs. |
| [Reverse-and-add dynamics](dynamics/) | [Scalar repunit-quotient renewal](dynamics/repunit-quotients/scalar-repunit-quotient-renewal.md); [guarded arithmetic bridge](dynamics/repunit-quotients/guarded-arithmetic-bridge.md) | Paper recurrence and finite controls, followed by formalized guarded integer semantics. An indefinitely repeatable renewal remains missing. |
| [Actual orbit of 196](orbit196/) | [Million-step parity-witness localization](orbit196/parity-witnesses/million-step-196-parity-witness-localization.md) | Finite computation of witnesses along the actual orbit, with explicit horizon, exceptions, and reproduction commands. No all-time conclusion. |
| [Automata and invariant languages](automata/) | [Twenty-state lower bound](automata/orbit196-minimum-states/evidence/README.md) | A conditional Lean lower bound for full folded DFA invariants accepting the actual seed and satisfying closure and safety. No invariant DFA is supplied. |
| [Finite symbolic run-length dynamics](automata/run-length-dynamics/) | [Run-length methods and scope](automata/run-length-dynamics/README.md); [first-coefficient cap identity](boundaries/cap-compatibility/first-coefficient-terminal-overflow.md) | Five paper or conditional notes on finite guards, nonpalindrome criteria, exact counters, modulo-11 parity and overflow. No new Lean verification or infinite orbit is claimed. |
| [Periodic constructions](periodic/) | [Period-eight insertion and return criterion](periodic/period-eight/universal-insertion-and-return-criterion.md) | Formalized ordinary reverse-and-add insertion and an all-time implication. A returning centre satisfying the stated premises is still required. |
| [Neutral, absorbing, and protected bands](bands/) | [Three-cell source-return contract](bands/three-cell-junctions/source-return-contract.md); [100,000-step nine-band family](bands/nine-reservoirs/decimal-100000-step-uniform-nine-band.md) | Formalized splice acceptance and continuation obstructions alongside a separate computed finite-horizon family. Neither supplies an infinite decimal construction. |
| [Boundary and cap compatibility](boundaries/) | [Scalar period-240 cap acceptance](boundaries/scalar-240/original-cap-acceptance.md); [period-228 closing-prefix constraints](boundaries/seam-period-228/closing-prefix-85-86-87.md) | Lean composition of exact original edge checks into a complete cap predicate. The accepted-row witness remains missing. |
| [Certificate frameworks](certificates/) | [Actual-196 Boolean certificate integration](certificates/orbit196-boolean-dfa/evidence/README.md) | Conditional Lean soundness for the exact seed, safety, and closure checks, with source-bound receipts and failed-candidate evidence. No satisfying certificate is supplied. |
| [Structural obstructions](obstructions/) | [Three-run and parity paper](obstructions/constant-runs/three-run-and-parity-paper.md); [ordinary-orbit formalization](obstructions/constant-runs/three-run-escape-and-orbit-density.md) | Paper statements and formalization coverage for maximal runs of the complete profile. The formalization report records local compilation and leaves the official integration gate separate. |
| [Nondecimal constructions](nondecimal/) | [Base-13 absorbing-band certificate](nondecimal/base13/absorbing-band-certificate.md) | A concrete Lean existence result in base 13. Its theorem is not a decimal or 196 result. |
| [Verification and corrections](verification/) | [Statement coverage inventory](verification/paper-coverage/source-inventory-and-conversion-coverage.md); [omitted-target correction](verification/encoder-corrections/omitted-full-target-columns.md) | Source-to-endpoint comparisons and a concrete encoder defect with negative and positive controls. Coverage counts and receipts retain their stated scope. |
| [Dated project overviews](overview/) | [Decimal existence status](overview/status/decimal-lychrel-status-2026-11-10.md); [December status correction](overview/open-problems-sync-2026-12-23.md) | Historical orientation and subsequent corrections. Consult CURRENT_STATE and [OPEN_PROBLEMS](../docs/OPEN_PROBLEMS.md) for current conclusions rather than treating an old open-word list as current. |

## Read the status at the statement level

One report may contain a formalized theorem, a finite computation, and a
conjectural extension. Keep these components separate when citing or reusing it.

| Status | What it establishes |
| --- | --- |
| Lean-verified endpoint | The exact theorem and source identity covered by successful compilation, official kernel replay, and the applicable axiom audit. |
| Partially formalized | Only identified statements or supporting lemmas have formal counterparts; consult the precise endpoint correspondence. |
| Paper proof | A written argument with its stated assumptions; a nearby Lean package does not automatically formalize every claim. |
| Computational result | Evidence within the recorded search bounds or orbit horizon, using the stated implementation and checks. Unverified computations remain unverified. |
| Conditional result | An implication whose construction, closure, return, or other hypotheses still need to be supplied. Its implication may itself be fully formalized. |
| Conjectural or undecided | An open assertion or unresolved search region, not an established positive or negative result. |
| Refuted or unsuccessful | The recorded claim, candidate, or approach failed within the identified scope; retain the counterexample or failure evidence. |

A project name is a candidate correspondence until its assumptions, mathematical
model, and conclusion have been compared with the endpoint. Local compilation
alone is not the full verification gate. Historical receipts remain evidence for
the source identities they record; renamed Lean modules need current verification
bound to their new identities. See [verification policy and evidence](../docs/VERIFICATION.md).

## Follow a report to its evidence

The cap-acceptance report provides a compact example: its theorem table links
exact source declarations and registry endpoints, while its
[source-bound receipt](boundaries/scalar-240/original-cap-acceptance/evidence/verification.json)
and [earlier receipt](boundaries/scalar-240/original-cap-acceptance/evidence/original-6cca3861-verification.json)
retain distinct source identities. Acceptance of a checker is separate from
providing rows that pass it.

The Boolean-certificate packet similarly separates soundness, the saved
candidate's closure failure, and historical repair receipts. The million-step
orbit report supplies a reproduction command and a finite horizon. These are
different kinds of evidence; neither an earlier receipt nor a solver status
string replaces the missing mathematical premises of a conditional theorem.

## Locate open obligations and retained failures

The examples above expose concrete obligations: a period-eight returning centre,
a scalar period-240 accepted cap, and a satisfying actual-196 invariant
certificate. They are entry points into separate approaches, not a claim that
these are the only open problems. Record their exact assumptions and remaining
proof requirements in the authoritative [obligation table](../docs/OPEN_PROBLEMS.md#authoritative-obligation-table).
The generated backlog records document coverage separately.

Failed candidates and corrections remain beside the mathematics they inform.
For example, the decimal-column report records a rejected solver interpretation,
and the omitted-target report explains why a satisfiable old formula could fail
the requested complete target. Preserve the original artifact and its correction;
do not reuse the invalid interpretation as a certificate.

## Statement coverage and provenance

The [source inventory](verification/paper-coverage/source-inventory-and-conversion-coverage.md),
[legacy audit](verification/paper-coverage/legacy-statement-audit.md),
[recent audit](verification/paper-coverage/recent-statement-audit.md), and
[automaton audit](verification/paper-coverage/automaton-family-statement-audit.md)
are statement-level comparison records. Their baseline counts are historical;
file counts are not counts of distinct proved theorems.

Original titles, authorship, historical identifiers, and correction banners remain
in the reports and evidence even when canonical paths use mathematical names.
A superseded draft, a different proof, a stronger theorem, and an exact duplicate
are different cases. Historical arguments remain available so their scope and
failures can be understood without promoting them to current accepted results.
